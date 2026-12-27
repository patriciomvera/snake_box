import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 1286173) (lf 8264961079325340647440) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545776) (lf 6051171642093026263048) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6241755165) (lf 129754721550392) (lf 6241755165) (lf 6241755165))) (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940896786378440740) (lf 7895918118056491204636) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 119311039013063) (lf 8560226073697495678984) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241445) (lf 8781695123058330501190) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 878307490923020316) (lf 96217938911371) (lf 96217938911371)) (node (lf 11363446580124630417428) (lf 864791188308672552) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12322920488879407054862) (lf 108861718052886) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16577896691)) (node (node (lf 47830836387863) (lf 1008911876090257472) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543145) (lf 96767426232328) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151126) (lf 135253084520516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293449))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855771350710796430) (lf 7526974227183351070744) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681079912863791333380) (lf 114358336749576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 129757942775912) (lf 1843423) (lf 1843423))) (node (node (lf 110511187435657) (lf 89619861667856) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 7379517370382741323804) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 135249326424076) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 9076897090125446414440) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225023080250851336) (lf 810734798842003486) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9002857885867424759956) (lf 7379517380278345973806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448785) (lf 1062977065475440662) (lf 5436448785) (lf 5436448785)) (lf 16577650871)) (node (node (lf 100615985488019) (lf 5829855753602429288464) (lf 100615985488019) (lf 100615985488019)) (node (lf 417835) (lf 1044920335634071572) (lf 417835) (lf 417835)) (node (lf 9076798002144061571270) (lf 15839461464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3473755) (lf 10000375941) (lf 10000375941)) (node (lf 3557072901) (lf 900803493189976088) (lf 3557072901) (lf 3557072901)) (node (lf 127008023044231) (lf 7674593206973476683784) (lf 127008023044231) (lf 127008023044231)) (node (lf 141302345474257) (lf 1062968271663988792) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1155085) (lf 702645109250031640) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 963857187447570462) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249052440094493458444) (lf 118756785979406) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 15638249700)) (node (node (lf 936845489248239752) (lf 109964249595944) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135802505339063) (lf 8264961099116549947444) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728659) (lf 118758396592166) (lf 1728659) (lf 1728659)) (lf 1693417238545760312)) (node (node (lf 31337759301641) (lf 7895909104260166680592) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565801316508) (lf 1933467) (lf 105565801316508) (lf 105565801316508)) (node (lf 14564384921) (lf 6789149506826970382372) (lf 14564384921) (lf 14564384921)) (lf 3260711))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 127005875364007) (lf 8264961083723387158552) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 1062950676256456712) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892547) (lf 7969930296323065118788) (lf 1892547) (lf 1892547))) (node (node (lf 918820095354028164) (lf 963853888912908312) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3691421747) (lf 8264961087021922041886) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1062977064938569742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906717900)) (node (node (lf 10537312403) (lf 963869282075697204) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 7896107283534492270646) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443285653) (lf 107764488110136) (lf 16443285653) (lf 16443285653)) (lf 17248813248)) (node (node (lf 101715094446217) (lf 6715398548333900709904) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564847) (lf 972878684984377400) (lf 1564847) (lf 1564847)) (node (lf 1827037) (lf 828759099599945766) (lf 1827037) (lf 1827037)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 846763051944411276) (lf 8265006115321614434320) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620096901296) (lf 82472499068936) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101304989) (lf 891820490170613828) (lf 15101304989) (lf 15101304989))) (node (node (lf 79790579942186610048679940) (lf 3473789) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 385067) (lf 900805692213231644) (lf 385067) (lf 385067)) (node (lf 119310502125705) (lf 1153040260990173192) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547845) (lf 1099008065410072656) (lf 16443547845) (lf 16443547845))) (node (node (lf 783705509597364358) (lf 918823944650850332) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740181) (lf 900825483422728232) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223437) (lf 15838920726) (lf 6510223437) (lf 6510223437)) (lf 958579)) (node (node (lf 47832446984199) (lf 963880277192015939) (lf 47832446984199) (lf 47832446984199)) (node (lf 101717107974297) (lf 1044920334828765192) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441748167) (lf 127556637229126) (lf 119311441748167) (lf 119311441748167)) (lf 3457297))) (node (node (node (lf 2483101701) (lf 3457359) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 6420178589958019465240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 135249057988616) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826975) (lf 17181802672) (lf 1826975) (lf 1826975))) (node (node (lf 900803497552822404) (lf 819744752043212816) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11142328842320922066958) (lf 7527136358968959959068) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560262142083443769480) (lf 1062950676524892172) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040911047)) (node (node (lf 114908697059469) (lf 864777994370547742) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499191) (lf 7379562416274619760686) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 108862657576996) (lf 123709085556937) (lf 123709085556937)) (lf 7986913369)) (node (node (lf 118209782210711) (lf 7084234350616960499728) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 11007123492) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061472918) (lf 15839592552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 125356406513826) (lf 7527055291976643887128) (lf 125356406513826) (lf 125356406513826)) (node (lf 8486466154191170060422) (lf 9076545756577952743432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564942040) (lf 9003056044246666379320) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 5167521805) (lf 878288798956634136) (lf 5167521805) (lf 5167521805)) (node (lf 8781505959783715651750) (lf 7084333437505344225310) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082829) (lf 135249460641806) (lf 114912724082829) (lf 114912724082829)) (lf 15638233288)) (node (node (lf 12013723795) (lf 918829986596020270) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 8265006135112823734324) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443449555) (lf 17181229094) (lf 16443449555) (lf 16443449555)) (lf 3113052)) (node (node (lf 48932092846101) (lf 7084261372214724771856) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592287) (lf 16510050422) (lf 4362592287) (lf 4362592287)) (node (lf 15101272217) (lf 1153012775078117412) (lf 15101272217) (lf 15101272217)) (lf 3457321))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981061849222) (lf 8265006119719660945432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745221) (lf 7969876220142187741192) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925283) (lf 1062968272469295172) (lf 1925283) (lf 1925283))) (node (node (lf 2080514063) (lf 1008913529116033048) (lf 2080514063) (lf 2080514063)) (node (lf 16308936883) (lf 7527172388865490616350) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 101165002326036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 909415)) (node (node (lf 10537345173) (lf 864791188510081078) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558569) (lf 8265105215404137693238) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098997070428668052) (lf 127555697705016) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3260675)) (node (node (lf 828746454143238280) (lf 7895990169053459496976) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926223028280) (lf 972885282054144068) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827027) (lf 8560118003799113007142) (lf 1827027) (lf 1827027)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 8117414155484147122316) (lf 7896125277042280857616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 7969669054559328321544) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 972886382975057990) (lf 1826911) (lf 1826911))) (node (node (lf 79791760605869320014209030) (lf 107212852977692) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15772016811) (lf 7379481341585722294300) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 1153049057083326472) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274567) (lf 8781695132953935151192) (lf 7047274567) (lf 7047274567))) (node (node (lf 1187857) (lf 963856087936163868) (lf 1187857) (lf 1187857)) (node (lf 134702859493557) (lf 918844280247222312) (lf 134702859493557) (lf 134702859493557)) (node (lf 663625) (lf 8560027923010472411158) (lf 663625) (lf 663625)) (lf 16443547829)) (node (node (lf 100615582834835) (lf 1008916280780783688) (lf 100615582834835) (lf 100615582834835)) (node (lf 105565532897460) (lf 828747552983023628) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441649815) (lf 17181491270) (lf 119311441649815) (lf 119311441649815)) (lf 3162391))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 7379409281792660979736) (lf 352291) (lf 352291)) (node (lf 13758931077) (lf 6789140484234552836104) (lf 13758931077) (lf 13758931077)) (node (lf 1585320401457348688) (lf 8560172056890246201400) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1006739467) (lf 900827137522073616) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 7896107269240841109532) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772262603) (lf 82472901722126) (lf 15772262603) (lf 15772262603)) (lf 15503777959)) (node (node (lf 97316510998665) (lf 918821190502998046) (lf 97316510998665) (lf 97316510998665)) (node (lf 93694038668630720082395158) (lf 7527172397661583638574) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159329734856) (lf 15839035428) (lf 123159329734856) (lf 123159329734856)) (lf 7986683961)) (node (node (lf 7896026205551489900690) (lf 8264825971336519286800) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564843) (lf 13153894427) (lf 1564843) (lf 1564843)) (node (lf 5973401673) (lf 16376496244) (lf 5973401673) (lf 5973401673)) (lf 3490079))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 7084360455804573614104) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 891809492369981448) (lf 48933166964805) (lf 48933166964805)) (node (lf 106994141370981130044981282) (lf 1099008063799459896) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112710479093899) (lf 819744752580083736) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 7084360459103108497438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 8560036925811680657422) (lf 121510062301381) (lf 121510062301381)) (lf 15906726059)) (node (node (lf 15944596496403) (lf 819754099167117364) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968320663) (lf 7896125296833490157620) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443400341) (lf 13960085584) (lf 16443400341) (lf 16443400341)) (lf 17248936159)) (node (node (lf 10330573028832560988168) (lf 8264852992934283558928) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575607) (lf 1044925283906158628) (lf 12953575607) (lf 12953575607)) (node (lf 778333) (lf 8560118002699601379364) (lf 778333) (lf 778333)) (lf 3522861))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241189) (lf 8265105198911463276568) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852041) (lf 1153029265873731592) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047258181) (lf 7969930297422576746566) (lf 7047258181) (lf 7047258181))) (node (node (lf 2080497671) (lf 89620666974236) (lf 2080497671) (lf 2080497671)) (node (lf 31339638579237) (lf 8265060166213724373022) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436399631) (lf 127553281785876) (lf 5436399631) (lf 5436399631)) (lf 131407344877742)) (node (node (lf 99516339626117) (lf 1008906383028650038) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655833) (lf 7896125303430559924288) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254343) (lf 135252279214136) (lf 65426915254343) (lf 65426915254343)) (lf 3416479)) (node (node (lf 972878684850651272) (lf 7379508356586416799760) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 21475369016) (lf 1044953871208480856) (lf 21475369016) (lf 21475369016)) (node (lf 1728667) (lf 1062963872409452582) (lf 1728667) (lf 1728667)) (lf 3375425)))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399830) (lf 702645107438092312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 11812274184) (lf 1663171) (lf 1663171)) (node (lf 778327) (lf 1044953872617767000) (lf 778327) (lf 778327))) (node (node (lf 110511187370119) (lf 734172510832263184) (lf 110511187370119) (lf 110511187370119)) (node (lf 164929563033612) (lf 7527082315773431414812) (lf 164929563033612) (lf 164929563033612)) (node (lf 128107668971721) (lf 101164465455116) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798663) (lf 1099008065946943576) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361882121) (lf 1008913529384468508) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859460757) (lf 1008923970718318632) (lf 134702859460757) (lf 134702859460757)) (node (lf 663569) (lf 7231952421693516349462) (lf 663569) (lf 663569)) (lf 16577880279)) (node (node (lf 118208171548823) (lf 1008918479804039244) (lf 118208171548823) (lf 118208171548823)) (node (lf 105565532881048) (lf 828747553117241358) (lf 105565532881048) (lf 105565532881048)) (node (lf 135804116164759) (lf 130855843250256) (lf 135804116164759) (lf 135804116164759)) (lf 3424537))) (node (node (node (lf 9463472261) (lf 3211609) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 783709901133512728) (lf 1400995) (lf 1400995)) (node (lf 6912925767) (lf 9076536749378697986056) (lf 6912925767) (lf 6912925767)) (node (lf 141302345490649) (lf 1153030368606601272) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 11476787339) (lf 1008895936393117712) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 8265105201110486532124) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 101164599672846) (lf 1679437) (lf 1679437)) (lf 860233)) (node (node (lf 792713258540826760) (lf 1008893184392585246) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 101717107957911) (lf 8265060175009817395246) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728595) (lf 11812519974) (lf 1728595) (lf 1728595)) (lf 7047159865)) (node (node (lf 1253401) (lf 6715317483540607893520) (lf 1253401) (lf 1253401)) (node (lf 855787295240175770) (lf 14496235547) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 5973286937) (lf 17181818990) (lf 5973286937) (lf 5973286937)) (lf 3309861))) (node (node (node (lf 1543626759) (lf 3309923) (lf 1543626759) (lf 1543626759)) (node (lf 88859811084653856798556166) (lf 8264952076524132401176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 140749300629512) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876163) (lf 7969885260326791331908) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093893) (lf 900809545872900120) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995960976) (lf 8264952079822667284510) (lf 105564995960976) (lf 105564995960976)) (node (lf 130306155323533) (lf 7674737325460087685134) (lf 130306155323533) (lf 130306155323533)) (lf 1071986469458493610)) (node (node (lf 86321931657363) (lf 900818892459933748) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076626847213796245654) (lf 7527136373262611120182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564237461) (lf 15973351534) (lf 14564237461) (lf 14564237461)) (lf 140753998954686)) (node (node (lf 119307280507029) (lf 900799095143464976) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292335) (lf 118759068229720) (lf 12819292335) (lf 12819292335)) (node (lf 778323) (lf 1062977066414964772) (lf 778323) (lf 778323)) (lf 3506479))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 6715326497336932417564) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614661) (lf 1062958372837965832) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 1062968272603512902) (lf 6778560549) (lf 6778560549))) (node (node (lf 96216999387275) (lf 810733699330375708) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638464533) (lf 1008901980485435432) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449665551) (lf 140753327259668) (lf 7449665551) (lf 7449665551)) (lf 24696963152)) (node (node (lf 6641530511650192507012) (lf 900825483422752832) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638497305) (lf 8265105225299742343240) (lf 31339638497305) (lf 31339638497305)) (node (lf 47834326425623) (lf 118760409858116) (lf 47834326425623) (lf 47834326425623)) (lf 3547567)) (node (node (lf 1286299) (lf 7084369458605781860368) (lf 1286299) (lf 1286299)) (node (lf 141300197728441) (lf 140753058881640) (lf 141300197728441) (lf 141300197728441)) (node (lf 6510321741) (lf 1153049059096592422) (lf 6510321741) (lf 6510321741)) (lf 3506497))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279072873654468628) (lf 7379562399781945344016) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1153027620231151800) (lf 6124958618387998687240) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 761885) (lf 1098979475960266808) (lf 761885) (lf 761885))) (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (node (lf 10920940896786378440712) (lf 8264852999531353325596) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128107132035271) (lf 1062963870396186632) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 1099008064738984006) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938911367) (lf 900809546141335580) (lf 96217938911367) (lf 96217938911367)) (node (lf 11363716797751741530148) (lf 900819985864507432) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12322920488879407022094) (lf 114359276273686) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 16577880243)) (node (node (lf 47832447000599) (lf 1008913531800387648) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543129) (lf 828747552714588168) (lf 4362543129) (lf 4362543129)) (node (lf 103367511405016791359471638) (lf 17181474884) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326217))) (node (node (node (lf 1089541) (lf 3359055) (lf 1089541) (lf 1089541)) (node (lf 999886538786652302) (lf 7895909108658213191704) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940559313576148996) (lf 118756383326216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101321375) (lf 1108013063494090856) (lf 15101321375) (lf 15101321375))) (node (node (lf 684626317392527492) (lf 783715955024183312) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 61026049777679) (lf 7896026204447548293148) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 17181016076) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 140753462198382) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023080250834952) (lf 819744752982736926) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9002839869819446395028) (lf 7527091332868290822190) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223433) (lf 91270471270436) (lf 6510223433) (lf 6510223433)) (lf 135805189939383)) (node (node (lf 118208171532435) (lf 6420151563962208682000) (lf 118208171532435) (lf 118208171532435)) (node (lf 417819) (lf 10403102742) (lf 417819) (lf 417819)) (node (lf 8191327264458147414166) (lf 134154915053656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473693))) (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414891845003001860) (lf 963853888912687128) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575462789314) (lf 7969741112153366380552) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 141302345441489) (lf 9002983986652628320312) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1946263563) (lf 878287699444989976) (lf 1946263563) (lf 1946263563)) (node (lf 131403384971407) (lf 1008893184392364062) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249052438445024641036) (lf 127552879132686) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 128108541542600)) (node (node (lf 1543675923) (lf 123156241842216) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 7379562419573154644020) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 127554489745446) (lf 16309215443) (lf 16309215443)) (lf 25502318684)) (node (node (lf 48929945346057) (lf 8264843985735028801552) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 15973179502) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 7969741127546529169444) (lf 123709622509769) (lf 123709622509769)) (lf 3309863))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (node (lf 819750800901554310) (lf 7379562404179991855128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852101) (lf 1153022668803866632) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892515) (lf 8560226106682844512324) (lf 1892515) (lf 1892515))) (node (node (lf 918820095555379332) (lf 963877532842246168) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3557187603) (lf 7379562407478526738462) (lf 3557187603) (lf 3557187603)) (node (lf 8117504253868195217548) (lf 8781695092272004923406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906668748)) (node (node (lf 12147925139) (lf 1008905279020490804) (lf 12147925139) (lf 12147925139)) (node (lf 31339772813353) (lf 8265042165009354391606) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269854691524) (lf 108863999754296) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 3162371)) (node (node (lf 119307280490633) (lf 7084333429808762830864) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564831) (lf 1044936279022436408) (lf 1564831) (lf 1564831)) (node (lf 1810643) (lf 1044931881714122790) (lf 1810643) (lf 1810643)) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 990878240020267148) (lf 7527172381168909221904) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 6051207670890045292552) (lf 1597507) (lf 1597507)) (node (lf 1810637) (lf 972885283463430212) (lf 1810637) (lf 1810637))) (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 352267) (lf 918820090991149084) (lf 352267) (lf 352267)) (node (lf 128106595147913) (lf 1062977064535916552) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 140753327751248) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206245908618) (lf 918820090991370268) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702591025331) (lf 918839882200645672) (lf 134702591025331) (lf 134702591025331)) (node (lf 663629) (lf 135249997512726) (lf 663629) (lf 663629)) (lf 958565)) (node (node (lf 84023517438318590189256710) (lf 963880284506996808) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288719513) (lf 1071941932593037320) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804250415315) (lf 15839313990) (lf 135804250415315) (lf 135804250415315)) (lf 3522833))) (node (node (node (lf 4630585349) (lf 3490127) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 6641539518842936737816) (lf 1335331) (lf 1335331)) (node (lf 15369576645) (lf 17180983304) (lf 15369576645) (lf 15369576645)) (node (lf 1843297) (lf 140753461706862) (lf 1843297) (lf 1843297))) (node (node (lf 900803498022609030) (lf 864780748316999696) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11142328850567594852366) (lf 7896071240443822080028) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262142083443753096) (lf 1062963870664622092) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040911015)) (node (node (lf 97316511015049) (lf 900806791725080606) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339772698647) (lf 7527136368864564609070) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912724066449) (lf 114360215797796) (lf 114912724066449) (lf 114912724066449)) (lf 7986913337)) (node (node (lf 118209782145159) (lf 7379382255796850196496) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 11141341222) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 134155988795496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408159))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 125355399856260) (lf 7895990173451506008088) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035945575395639430) (lf 1153012773199069192) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153045214564942032) (lf 9076843020541638803512) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5167620109) (lf 783715955561054232) (lf 5167620109) (lf 5167620109)) (node (lf 8781442908838841073806) (lf 7379481342685233922078) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886871749) (lf 17181032462) (lf 130305886871749) (lf 130305886871749)) (lf 1630363545428901930)) (node (node (lf 14161207443) (lf 963865988708352046) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 7527172400960118521908) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564352149) (lf 12349472824) (lf 14564352149) (lf 14564352149)) (lf 25502318684)) (node (node (lf 48932092846089) (lf 7379409277394614468624) (lf 48932092846089) (lf 48932092846089)) (node (lf 4228309039) (lf 2097307) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 828759099465728036) (lf 14564270233) (lf 14564270233)) (lf 3375405))) (node (node (node (lf 10134610055) (lf 3506545) (lf 10134610055) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 7896107267041817853976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 8560172030501967134728) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990851) (lf 1153040265016705092) (lf 1990851) (lf 1990851))) (node (node (lf 3154255887) (lf 734173611149213724) (lf 3154255887) (lf 3154255887)) (node (lf 12282388627) (lf 7896107270340352737310) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 107762072190996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 909359)) (node (node (lf 99516071190661) (lf 900819991971561526) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 7527172407557188288576) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269451923604) (lf 15839199288) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3293443)) (node (node (lf 972861642219094152) (lf 8264925050528321617936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 175926223028280) (lf 1044942876092203076) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827019) (lf 1062950678269722662) (lf 1827019) (lf 1827019)) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3375433) (lf 1335431) (lf 1335431)) (node (lf 1302559) (lf 8265060158517142978576) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 8559964864919107715080) (lf 680003) (lf 680003)) (node (lf 6510338135) (lf 1044943977013116998) (lf 6510338135) (lf 6510338135))) (node (node (lf 79791760605869320014209028) (lf 89620667195420) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15771984011) (lf 7895990175650529263644) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906181) (lf 140753327161352) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 9003056061838852423768) (lf 7047274535) (lf 7047274535))) (node (node (lf 9346855575561) (lf 963877533110681628) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 963880277192015912) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436416017) (lf 8560036930209727168534) (lf 5436416017) (lf 5436416017)) (lf 134706416615604)) (node (node (lf 118207768879251) (lf 963882476215304259) (lf 118207768879251) (lf 118207768879251)) (node (lf 864792845495992472) (lf 1044920335097200652) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415255) (lf 118761215164496) (lf 135804250415255) (lf 135804250415255)) (lf 3211543))) (node (node (node (lf 2483200005) (lf 3473751) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 7526983234382605828120) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 7969732104954111623176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457315920) (lf 1153029269094957112) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9597722763) (lf 918813493921603600) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221931) (lf 8265042150715703230492) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980235) (lf 90169483231246) (lf 13758980235) (lf 13758980235)) (lf 1908841)) (node (node (lf 114908697043081) (lf 963857187447791646) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855654) (lf 7896107279136445759534) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912656949392) (lf 130852890460196) (lf 114912656949392) (lf 114912656949392)) (lf 7852597337)) (node (node (lf 7896026202252887867526) (lf 5829873768000938803216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564827) (lf 13154607172) (lf 1564827) (lf 1564827)) (node (lf 48934106505241) (lf 16510713974) (lf 48934106505241) (lf 48934106505241)) (lf 3522847))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (node (lf 30239724216359) (lf 7379508360984463310872) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 972874285662797832) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 140753327554616) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720901) (lf 819738699561877528) (lf 86321394720901) (lf 86321394720901)) (node (lf 106114751783057) (lf 7379508364282998194206) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306155323589) (lf 936845489046421518) (lf 130306155323589) (lf 130306155323589)) (lf 16040943819)) (node (node (lf 29139004497941) (lf 819754092724666420) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 8265060178308352278580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443482329) (lf 14496956504) (lf 16443482329) (lf 16443482329)) (lf 17248936127)) (node (node (lf 10330573028832560971784) (lf 783705503087001616) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575599) (lf 1071946881670430756) (lf 12953575599) (lf 12953575599)) (node (lf 761939) (lf 1062950678135504932) (lf 761939) (lf 761939)) (lf 3359023))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174537) (lf 711654505716105244) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 7674737322161552801800) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 8560226107782356140102) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154239495) (lf 85766403588124) (lf 3154239495) (lf 3154239495)) (node (lf 64325255864371) (lf 8265105202209998159902) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449747471) (lf 15838904340) (lf 7449747471) (lf 7449747471)) (lf 7449944145)) (node (node (lf 10537312389) (lf 1008906378532118582) (lf 10537312389) (lf 10537312389)) (node (lf 35737953542185) (lf 8265060184905422045248) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106488855) (lf 17181376568) (lf 48934106488855) (lf 48934106488855)) (lf 3449251)) (node (node (lf 1269787) (lf 7527082309176361648144) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 1071984265065775208) (lf 106115691389105) (lf 106115691389105)) (node (lf 1663131) (lf 8560262118987189125158) (lf 1663131) (lf 1663131)) (lf 3408193)))) (node (node (node (node (lf 1597579) (lf 3539273) (lf 1597579) (lf 1597579)) (node (lf 10551960982613777399822) (lf 6420169582758764707864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1728707) (lf 101164197019656) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 129756869034072) (lf 6376054815) (lf 6376054815))) (node (node (lf 84122371432581) (lf 702640711203520528) (lf 84122371432581) (lf 84122371432581)) (node (lf 20133003300) (lf 7896017197248293535772) (lf 20133003300) (lf 20133003300)) (node (lf 119311039013001) (lf 118756651761676) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798631) (lf 9076897081329353392216) (lf 7986798631) (lf 7986798631))) (node (node (lf 1224988445433233416) (lf 89620801191966) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702322458773) (lf 7084360467899201519662) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436448841) (lf 7969930271034297679894) (lf 5436448841) (lf 5436448841)) (lf 16577880247)) (node (node (lf 100615582834823) (lf 1008923975214694486) (lf 100615582834823) (lf 100615582834823)) (node (lf 516147) (lf 1044920335231418382) (lf 516147) (lf 516147)) (node (lf 135804653068487) (lf 135253889826896) (lf 135804653068487) (lf 135804653068487)) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 810731499300388888) (lf 1466531) (lf 1466531)) (node (lf 5839052807) (lf 1153011673687425032) (lf 5839052807) (lf 5839052807)) (node (lf 141302345490641) (lf 8560226100085774745656) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13624270987) (lf 1008885487811190800) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 783713199668396062) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388872717) (lf 107761669537806) (lf 44535388872717) (lf 44535388872717)) (lf 860201)) (node (node (lf 936828446616682632) (lf 95668450738216) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135802102669491) (lf 8265105211006091182126) (lf 135802102669491) (lf 135802102669491)) (node (lf 7718232147) (lf 101166210285606) (lf 7718232147) (lf 7718232147)) (lf 1693418338862825528)) (node (node (lf 13745439023113) (lf 7084252365015470014480) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 14496784472) (lf 12953559221) (lf 12953559221)) (node (lf 12691792317210438467608) (lf 135256305746036) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326245))) (node (node (node (lf 2617368583) (lf 3342691) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 7084369463003828371480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 7231952413996934955016) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876131) (lf 8560181070686570725444) (lf 1876131) (lf 1876131))) (node (node (lf 702640716170477700) (lf 900803493190197272) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 105564995960976) (lf 7084369466302363254814) (lf 105564995960976) (lf 105564995960976)) (node (lf 130306960629957) (lf 7969885230639977381902) (lf 130306960629957) (lf 130306960629957)) (lf 130307833233612)) (node (node (lf 99516071190675) (lf 900818886352986164) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 7896071254737473241142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443449493) (lf 16376004724) (lf 16443449493) (lf 16443449493)) (lf 140753462083774)) (node (node (lf 101715094462601) (lf 918813493921382416) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292319) (lf 127555161251944) (lf 12819292319) (lf 12819292319)) (node (lf 778315) (lf 9076843009546522525732) (lf 778315) (lf 778315)) (lf 3375413))) (node (node (node (lf 13745036271623) (lf 3539321) (lf 13745036271623) (lf 13745036271623)) (node (lf 57728185999397) (lf 7084261378811794538524) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502125765) (lf 8781541966586139164680) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906709733) (lf 9076770970644182138950) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365063) (lf 819744752848519196) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 864790088797028392) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407054918) (lf 91269531746326) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 202317522337872)) (node (node (lf 1237015) (lf 900827140743299136) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 10402988040) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 127556503011396) (lf 65426780905495) (lf 65426780905495)) (lf 3383707)) (node (node (lf 1302683) (lf 7379517363785671557136) (lf 1302683) (lf 1302683)) (node (lf 141300197728433) (lf 7969624018563054534664) (lf 141300197728433) (lf 141300197728433)) (node (lf 794717) (lf 140753327407142) (lf 794717) (lf 794717)) (lf 3522881))))) (node (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 1279072873654468620) (lf 7527136352371890192400) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1153027620231151792) (lf 8559928836122088685576) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843421) (lf 1107986675215024184) (lf 1843421) (lf 1843421))) (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940896786378424328) (lf 819740897712603164) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 114912455614601) (lf 8560262102494514708488) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 8560262142076933308496) (lf 15906676933) (lf 15906676933))) (node (node (lf 6420178585566483398790) (lf 900805692213452828) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11363716797751741530132) (lf 918834384642424872) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12322920488879004368910) (lf 118757322850326) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 1108019665060905138)) (node (node (lf 47832446984211) (lf 918844280247222339) (lf 47832446984211) (lf 47832446984211)) (node (lf 3825541145) (lf 936833943771676680) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 114362497499206) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3375377))) (node (node (node (lf 872488965) (lf 3408207) (lf 872488965) (lf 872488965)) (node (lf 999903581552459926) (lf 8264843990133075312664) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953940561512599404548) (lf 127552476479496) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1827031) (lf 140753059053672) (lf 1827031) (lf 1827031))) (node (node (lf 7379382255801213173892) (lf 810737552788455440) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142112669538808283150) (lf 8264961085922410414108) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560226109437932765320) (lf 1062939681408450572) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 140753864851572) (lf 15638257831) (lf 15638257831))) (node (node (lf 79724190736521) (lf 819741998096760862) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 7896026214343152943150) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436416017) (lf 11812503588) (lf 5436416017) (lf 5436416017)) (lf 1112522164304265398)) (node (node (lf 100615985488007) (lf 6641512492847125954576) (lf 100615985488007) (lf 100615985488007)) (node (lf 1414164371210584090) (lf 738675561106538518) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 9076798002144061571222) (lf 135254426697816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490077))) (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 1008889885857480728) (lf 125906229436549) (lf 125906229436549)) (node (lf 963880284776317062) (lf 8560036922513145774088) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9445746397716005191888) (lf 9076770962947600744504) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1946296333) (lf 734173610880778264) (lf 1946296333) (lf 1946296333)) (node (lf 131403384938639) (lf 6641611579735509680158) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 15838855182) (lf 114912724082885) (lf 114912724082885)) (lf 128108541542600)) (node (node (lf 10134659219) (lf 123158389325864) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 7527136372163099492404) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 15839051814) (lf 14430134419) (lf 14430134419)) (lf 3113076)) (node (node (lf 31337759285257) (lf 6420178585559972954128) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592311) (lf 16375832692) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509721) (lf 8560036937906308562980) (lf 123709622509721) (lf 123709622509721)) (lf 3326247))) (node (node (node (lf 10134560903) (lf 3441009) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981531652258) (lf 7527136356769936703512) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874309) (lf 7305793433487435923464) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 1062963874422718532) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 1008895936929988632) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 7527136360068471586846) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 140753327210510) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1957999)) (node (node (lf 86321931657349) (lf 1008913530995081268) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813337) (lf 7896125297933001785398) (lf 31339772813337) (lf 31339772813337)) (node (lf 990910679371776148) (lf 114361557975096) (lf 990910679371776148) (lf 990910679371776148)) (lf 3195139)) (node (node (lf 119309428007061) (lf 7379481334988652527632) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581121) (lf 1071957876786708536) (lf 1581121) (lf 1581121)) (node (lf 1810635) (lf 129754184597542) (lf 1810635) (lf 1810635)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 1597573) (lf 1597573)) (node (lf 990895282651873428) (lf 7896107262643771342864) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 6124994647185017716744) (lf 565315) (lf 565315)) (node (lf 1810589) (lf 1044942877501489220) (lf 1810589) (lf 1810589))) (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 876587) (lf 1008892084880736284) (lf 876587) (lf 876587)) (node (lf 119311039013061) (lf 8781695088973470040072) (lf 119311039013061) (lf 119311039013061)) (node (lf 15369543845) (lf 1153055658985029712) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206245908614) (lf 918841536836894748) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 103916265447589) (lf 963875879145439272) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448785) (lf 17181098006) (lf 5436448785) (lf 5436448785)) (lf 958517)) (node (node (lf 84023517546404981246148614) (lf 1008916274136809507) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288703129) (lf 1098963530357309448) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610110881991) (lf 134153707094086) (lf 122610110881991) (lf 122610110881991)) (lf 3195157))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 6715326495137909162008) (lf 303139) (lf 303139)) (node (lf 13490495621) (lf 6125057697579801018376) (lf 13490495621) (lf 13490495621)) (node (lf 12986944728738600517712) (lf 140753998577782) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803498022609028) (lf 864770297789153296) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11142328850567594819598) (lf 8265006121918684200988) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1663051) (lf 140753327194124) (lf 1663051) (lf 1663051)) (lf 16577781959)) (node (node (lf 114908697059465) (lf 900827138461597726) (lf 114908697059465) (lf 114908697059465)) (node (lf 30239992635415) (lf 7896071250339426730030) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085556881) (lf 118758262374436) (lf 123709085556881) (lf 123709085556881)) (lf 7986815065)) (node (node (lf 6715326495144419672198) (lf 7526956208386795044880) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548443) (lf 1441947) (lf 1548443) (lf 1548443)) (node (lf 1777753) (lf 135255500439656) (lf 1777753) (lf 1777753)) (lf 3440927))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026919682161262724) (lf 8264925054926368129048) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1646665) (lf 828759097586679816) (lf 1646665) (lf 1646665)) (node (lf 1153045214564909264) (lf 1153049060304551992) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 86321394720907) (lf 810737553325326360) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959783715651726) (lf 7895990176750040891422) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 112713566560397) (lf 6125057700878335901710) (lf 112713566560397) (lf 112713566560397)) (lf 16040960235)) (node (node (lf 7748434236364146507923) (lf 1008901984982138926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 7896107282434980642868) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443400389) (lf 13154779204) (lf 16443400389) (lf 16443400389)) (lf 17249001711)) (node (node (lf 10330428896601853558792) (lf 7526983229984559317008) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228309023) (lf 747687708499165220) (lf 4228309023) (lf 4228309023)) (node (lf 123709622395033) (lf 1044931881579905060) (lf 123709622395033) (lf 123709622395033)) (lf 3391789))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174565) (lf 8265042148516679974936) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 1062957273326321672) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 1062977068562448452) (lf 1990819) (lf 1990819))) (node (node (lf 2080497675) (lf 711654507528044572) (lf 2080497675) (lf 2080497675)) (node (lf 8929043885775664726162) (lf 8265042151815214858270) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747531) (lf 114359142055956) (lf 7449747531) (lf 7449747531)) (lf 16040943791)) (node (node (lf 10268876933) (lf 900827140072210486) (lf 10268876933) (lf 10268876933)) (node (lf 4362543159) (lf 7896107289032050409536) (lf 4362543159) (lf 4362543159)) (node (lf 1098999269854576788) (lf 130854232637496) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 3326211)) (node (node (lf 972878684850667668) (lf 6715425569931664982032) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 21475369022) (lf 1044943975603830854) (lf 21475369022) (lf 21475369022)) (node (lf 1826971) (lf 1153022670817132582) (lf 1826971) (lf 1826971)) (lf 3522875)))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 1597575) (lf 1597575)) (node (lf 10551816850382935736334) (lf 8265105194513416765456) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1614019) (lf 90169080578056) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 140750777352262) (lf 794719) (lf 794719))) (node (node (lf 84122371432583) (lf 734170311808974864) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053937981793255562) (lf 8264925057125391384604) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119310502109321) (lf 90169349013516) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 9076843038133824847960) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898509) (lf 1008895937198424092) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 1008916274136809512) (lf 134702591025317) (lf 134702591025317)) (node (lf 794705) (lf 129754184466454) (lf 794705) (lf 794705)) (lf 2023543)) (node (node (lf 87421443301511) (lf 1008918477656555596) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717040857240) (lf 10403037198) (lf 101717040857240) (lf 101717040857240)) (node (lf 135804116164807) (lf 127557308317776) (lf 135804116164807) (lf 135804116164807)) (lf 3277079))) (node (node (node (lf 4630683653) (lf 3490135) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 7895918115857467949080) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 8560027915313891016712) (lf 1630279) (lf 1630279)) (node (lf 1585320401323098192) (lf 8560181064089500958776) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11476770955) (lf 963849490866397200) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155303) (lf 7896125283639350624284) (lf 105015240155303) (lf 105015240155303)) (node (lf 15772246155) (lf 91268994875406) (lf 15772246155) (lf 15772246155)) (lf 860263)) (node (node (lf 114910844559501) (lf 963877533244899358) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855638) (lf 8265042160611307880494) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329734800) (lf 135250937036836) (lf 123159329734800) (lf 123159329734800)) (lf 7852597305)) (node (node (lf 7896026205551489900678) (lf 702640709391581200) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466539) (lf 13288824902) (lf 1466539) (lf 1466539)) (node (lf 5973401625) (lf 2097388) (lf 5973401625) (lf 5973401625)) (lf 3178789))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 88858040197222780681601030) (lf 7527082313574408159256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 1044931879700856840) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 9076897063737167347768) (lf 1925349) (lf 1925349))) (node (node (lf 112709673787525) (lf 864780748853870616) (lf 112709673787525) (lf 112709673787525)) (node (lf 12886352046) (lf 7527082316872943042590) (lf 12886352046) (lf 12886352046)) (node (lf 114912724033677) (lf 129754184400910) (lf 114912724033677) (lf 114912724033677)) (lf 16040943787)) (node (node (lf 83417800140907063963435012) (lf 864790095440904244) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651925158) (lf 8265105214304626065460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832836757) (lf 15570698344) (lf 14832836757) (lf 14832836757)) (lf 140753999085790)) (node (node (lf 84122774184073) (lf 819734300642836496) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575583) (lf 828753601303609382) (lf 12953575583) (lf 12953575583)) (node (lf 761931) (lf 1062957275205369892) (lf 761931) (lf 761931)) (lf 3408175))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 6420178592157042720796) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745161) (lf 7969885227341442498568) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564549) (lf 1062963874556936262) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154370575) (lf 783715955829489692) (lf 3154370575) (lf 3154370575)) (node (lf 29140480991253) (lf 864786790262095912) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449698375) (lf 135249863294996) (lf 7449698375) (lf 7449698375)) (lf 202317522337872)) (node (node (lf 12147990677) (lf 900825483422728227) (lf 12147990677) (lf 12147990677)) (node (lf 35737953542169) (lf 7896125307828606435400) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254295) (lf 108864805060676) (lf 65426915254295) (lf 65426915254295)) (lf 3482023)) (node (node (lf 237595) (lf 7896017190651223769104) (lf 237595) (lf 237595)) (node (lf 141300197744817) (lf 1099005862830047336) (lf 141300197744817) (lf 141300197744817)) (node (lf 999920077649821850) (lf 1062977066549182502) (lf 999920077649821850) (lf 999920077649821850)) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3375437) (lf 1335443) (lf 1335443)) (node (lf 86441664369572064459407374) (lf 7084252369413516525592) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 107761266884616) (lf 1613893) (lf 1613893)) (node (lf 778271) (lf 1071975470382039128) (lf 778271) (lf 778271))) (node (node (lf 110510650499205) (lf 734173610343907344) (lf 110510650499205) (lf 110510650499205)) (node (lf 20133003276) (lf 8264952078723155656732) (lf 20133003276) (lf 20133003276)) (node (lf 128107132035209) (lf 127552744914956) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 1099008067020685416) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035389073414974177288) (lf 86865915215902) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 6936804533563976614036) (lf 7379508373079091216430) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223437) (lf 1062963871335710742) (lf 6510223437) (lf 6510223437)) (lf 16577781975)) (node (node (lf 118207768879239) (lf 1008923970718318659) (lf 118207768879239) (lf 118207768879239)) (node (lf 516139) (lf 9932333076) (lf 516139) (lf 516139)) (node (lf 122609976533143) (lf 17181573200) (lf 122609976533143) (lf 122609976533143)) (lf 3375389))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 819738698689347608) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 792724803009429512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 1062963873617412152) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624500363) (lf 1008913528579162128) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221903) (lf 810734797835272222) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249052440094493458500) (lf 108861181181966) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 7047028777)) (node (node (lf 936845489248256140) (lf 105564055535656) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015777091751) (lf 7084369478396991160372) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761491) (lf 108862791794726) (lf 1761491) (lf 1761491)) (lf 1693418338862694456)) (node (node (lf 31337759301653) (lf 7379400270195359711248) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559197) (lf 15570526312) (lf 12953559197) (lf 12953559197)) (node (lf 15101272279) (lf 17181884534) (lf 15101272279) (lf 15101272279)) (lf 3162407))) (node (node (node (lf 2617434119) (lf 3359083) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120685952352403462) (lf 7379517368183718068248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745223) (lf 7674674271766769500168) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925351) (lf 1062958376864497732) (lf 1925351) (lf 1925351))) (node (node (lf 918813498284261508) (lf 900827138058944536) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12886352016) (lf 7379517371482252951582) (lf 12886352016) (lf 12886352016)) (node (lf 121509793800333) (lf 1153035863346249742) (lf 121509793800333) (lf 121509793800333)) (lf 15906717924)) (node (node (lf 10268876947) (lf 918833285130903604) (lf 10268876947) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 8265006136212335362102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443482309) (lf 16510222454) (lf 16443482309) (lf 16443482309)) (lf 135255903944894)) (node (node (lf 119307280507017) (lf 1008885487810969616) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564855) (lf 882806692436803640) (lf 1564855) (lf 1564855)) (node (lf 680011) (lf 1153049058962374692) (lf 680011) (lf 680011)) (lf 3391797))) (node (node (node (lf 22541129293831) (lf 3187075) (lf 22541129293831) (lf 22541129293831)) (node (lf 57727112224777) (lf 7379409283991684235292) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 1153030365385375752) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 1153040265150922822) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387271) (lf 819740898585133084) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864341) (lf 900818886352863272) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322848423588385046542) (lf 11812388886) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 24696914000)) (node (node (lf 17044108140551) (lf 918839882200670272) (lf 17044108140551) (lf 17044108140551)) (node (lf 3825639449) (lf 738675560167014408) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151174) (lf 15839297604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178761)) (node (node (lf 1269907) (lf 7527091316375616405520) (lf 1269907) (lf 1269907)) (node (lf 141300197695665) (lf 8559919828922833928200) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321693) (lf 972878686393663544) (lf 6510321693) (lf 6510321693)) (lf 3547567))))) (node (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 10478164980977407000588) (lf 7896071233846752313360) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1153027620231119024) (lf 81372987424776) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305037) (lf 140749837828152) (lf 15101305037) (lf 15101305037))) (node (node (lf 40134926082057) (lf 3441021) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 864776894657396764) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 1062968268442763272) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676901) (lf 1062977069367754832) (lf 15906676901) (lf 15906676901))) (node (node (lf 711647915559436422) (lf 900827138327379996) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716973740197) (lf 1008906378532012072) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 127553416003606) (lf 1712209) (lf 1712209)) (lf 2007157)) (node (node (lf 47832447049751) (lf 918844288233209928) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 972862740790706184) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038389123694614) (lf 118760544075846) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3408145))) (node (node (node (lf 1409359877) (lf 3440975) (lf 1409359877) (lf 1409359877)) (node (lf 999903581552459918) (lf 711652306692849688) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13758963909) (lf 15838806024) (lf 13758963909) (lf 13758963909)) (node (lf 14967038111) (lf 134156257722484) (lf 14967038111) (lf 14967038111))) (node (node (lf 900799099506311300) (lf 810727102260609040) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11142328850567594852390) (lf 7379562406379015110684) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262138234951729288) (lf 129754184384524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16577847527)) (node (node (lf 97316511015053) (lf 864777994168983582) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857885867424645268) (lf 8264961095818015064110) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223377) (lf 101166076067876) (lf 6510223377) (lf 6510223377)) (lf 7986913385)) (node (node (lf 118208171532423) (lf 6715299469142098378768) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 1044920335768289302) (lf 1564861) (lf 1564861)) (node (lf 9076770979996205891734) (lf 17181638744) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 98967120789636) (lf 7379481339386699038744) (lf 98967120789636) (lf 98967120789636)) (node (lf 1035937878814244998) (lf 1062940780651659272) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1013431976714764496) (lf 1062977067757142072) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42333143965709) (lf 711652308504789016) (lf 42333143965709) (lf 42333143965709)) (node (lf 7010555477762724118670) (lf 6715398556030482104350) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323595) (lf 130851414065166) (lf 130306155323595) (lf 130306155323595)) (lf 15638249672)) (node (node (lf 14161191059) (lf 819750800632234030) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 7896071253637961613364) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564352197) (lf 135251071254566) (lf 14564352197) (lf 14564352197)) (lf 25502318684)) (node (node (lf 48929945329673) (lf 6641539514444890226704) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592303) (lf 16509747227) (lf 4362592303) (lf 4362592303)) (node (lf 15101272265) (lf 1062940782530707492) (lf 15101272265) (lf 15101272265)) (lf 3424553))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (node (lf 1035923583015338118) (lf 7896071238244798824472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 7674728314962298044424) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 8560262135479863541828) (lf 1925315) (lf 1925315))) (node (node (lf 25840603766799) (lf 1008889885857701912) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148170899) (lf 7896071241543333707806) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 82473304375316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 909419)) (node (node (lf 99516339658901) (lf 864791194952532022) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655861) (lf 8265060179407863906358) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854691476) (lf 118759604551736) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 3219847)) (node (node (lf 119309428007049) (lf 7527055287578597376016) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926223028280) (lf 1098979474550980664) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810587) (lf 140749300875302) (lf 1810587) (lf 1810587)) (lf 3522871)))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 990895282651873420) (lf 8265042144118633463824) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 7231799291609604079624) (lf 581699) (lf 581699)) (node (lf 14832738461) (lf 140750643134532) (lf 14832738461) (lf 14832738461))) (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745452171) (lf 7084333436405832597532) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 9076842994153359736840) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 1062977069904625752) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206178758790) (lf 963859940924637212) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447573) (lf 1008911876090232872) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223433) (lf 6125057705276382412822) (lf 6510223433) (lf 6510223433)) (lf 16443662517)) (node (node (lf 87421443301523) (lf 1008916274136809539) (lf 87421443301523) (lf 87421443301523)) (node (lf 864792845495992472) (lf 10403020812) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415303) (lf 135253218738246) (lf 135804250415303) (lf 135804250415303)) (lf 3277077))) (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 7084261376612771282968) (lf 319523) (lf 319523)) (node (lf 15369609413) (lf 792723703497785352) (lf 15369609413) (lf 15369609413)) (node (lf 1585320401457348696) (lf 7674728341350577111096) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1138699) (lf 878307490117713936) (lf 1138699) (lf 1138699)) (node (lf 97318524510375) (lf 7527172387765978988572) (lf 97318524510375) (lf 97318524510375)) (node (lf 630859) (lf 81373390077966) (lf 630859) (lf 630859)) (lf 16577781927)) (node (node (lf 114910844559503) (lf 918823944785068062) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424633159703) (lf 8265006131814288850990) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085524113) (lf 127554355527716) (lf 123709085524113) (lf 123709085524113)) (lf 7986815033)) (node (node (lf 7895918115861830975622) (lf 7895891089861657165840) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 12349300792) (lf 1564851) (lf 1564851)) (node (lf 6510288983) (lf 17181769832) (lf 6510288983) (lf 6510288983)) (lf 3473695))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (node (lf 1026919682161262724) (lf 6715425574329711493144) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 882802293115224072) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214430691536) (lf 1071986466035187768) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 112709673787531) (lf 810731500307120152) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959783715618958) (lf 8264925058224903012382) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871693) (lf 8560027918612425900046) (lf 130305886871693) (lf 130305886871693)) (lf 15906726091)) (node (node (lf 1220629) (lf 1008901980485607470) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 8265042163909842763828) (lf 105015642742935) (lf 105015642742935)) (node (lf 14161584277) (lf 13288996934) (lf 14161584277) (lf 14161584277)) (lf 17249001695)) (node (node (lf 10330573028832560988180) (lf 7895918111459421437968) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228243487) (lf 828752501791981604) (lf 4228243487) (lf 4228243487)) (node (lf 1008925627905540248) (lf 129754184581156) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3457325))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 22542605918217) (lf 8265060162915189489688) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333810761) (lf 9076680864566774104072) (lf 57730333810761) (lf 57730333810761)) (node (lf 8929278100447367282850) (lf 1153049061109858372) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3154239499) (lf 878288799225069596) (lf 3154239499) (lf 3154239499)) (node (lf 1482805) (lf 7896125284738862252062) (lf 1482805) (lf 1482805)) (node (lf 7449747527) (lf 118757188632596) (lf 7449747527) (lf 7449747527)) (lf 16040911023)) (node (node (lf 12147957909) (lf 918834384642531382) (lf 12147957909) (lf 12147957909)) (node (lf 3825655849) (lf 8265042170506912530496) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 134152767569976) (lf 1761367) (lf 1761367)) (lf 3350935)) (node (node (lf 972878684850667656) (lf 7084360451406527102992) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 175926223028280) (lf 1044949473161969744) (lf 175926223028280) (lf 175926223028280)) (node (lf 1728715) (lf 8560226090190170095654) (lf 1728715) (lf 1728715)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 1204363) (lf 1204363)) (node (lf 10551960965571011592206) (lf 5829873772398985314328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 91268592222216) (lf 1630403) (lf 1630403)) (node (lf 6510338079) (lf 129756332163152) (lf 6510338079) (lf 6510338079))) (node (node (lf 110510650499207) (lf 684626312694005776) (lf 110510650499207) (lf 110510650499207)) (node (lf 2885984269) (lf 7379508363183486566428) (lf 2885984269) (lf 2885984269)) (node (lf 128106595131529) (lf 11812306956) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 1153049062452035672) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898505) (lf 1008892084880957468) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025301) (lf 1008918473160097832) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223377) (lf 1107982275423682582) (lf 6510223377) (lf 6510223377)) (lf 7986667575)) (node (node (lf 100615985504407) (lf 1008918473160097859) (lf 100615985504407) (lf 100615985504407)) (node (lf 105565532897432) (lf 738675560569667598) (lf 105565532897432) (lf 105565532897432)) (node (lf 118211661586583) (lf 15839395920) (lf 118211661586583) (lf 118211661586583)) (lf 3293463))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 8264852997332330070040) (lf 1368227) (lf 1368227)) (node (lf 5839069255) (lf 1062939681140015112) (lf 5839069255) (lf 5839069255)) (node (lf 123710025179345) (lf 1062958376059191352) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13624254603) (lf 963877532305375248) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 8265060165114212745244) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053954476615417994) (lf 11812323342) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 860261)) (node (node (lf 114910844559497) (lf 1008895937332641822) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107957927) (lf 7896125293534955274286) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159329702032) (lf 17181212708) (lf 123159329702032) (lf 123159329702032)) (lf 7852466233)) (node (node (lf 7896026205551422750854) (lf 6420169578360718196752) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1400987) (lf 13959913552) (lf 1400987) (lf 1400987)) (node (lf 6510288921) (lf 135255903092846) (lf 6510288921) (lf 6510288921)) (lf 3195173))) (node (node (node (lf 4764803079) (lf 3162467) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120685952419553314) (lf 7896017195049270280216) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933703852103) (lf 129754184351752) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990885) (lf 7674737355146901635140) (lf 1990885) (lf 1990885))) (node (node (lf 112710479126669) (lf 864774695835664408) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879694480) (lf 7896017198347805163550) (lf 11879694480) (lf 11879694480)) (node (lf 130306960662733) (lf 140749300678670) (lf 130306960662733) (lf 130306960662733)) (lf 15772246187)) (node (node (lf 10182836929063844724740) (lf 864790088998453300) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651925142) (lf 7379562420672666271798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443449541) (lf 1933488) (lf 16443449541) (lf 16443449541)) (lf 140753999085758)) (node (node (lf 101715094462613) (lf 864770297587630096) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581247) (lf 1044926383417786406) (lf 1581247) (lf 1581247)) (node (lf 761883) (lf 8560262117887677497380) (lf 761883) (lf 761883)) (lf 3457327))) (node (node (node (lf 7305658333200028598407) (lf 3473785) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 6641539521041959993372) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 8560181037701221892104) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564517) (lf 8560262136579375169606) (lf 7852564517) (lf 7852564517))) (node (node (lf 87420906365067) (lf 810737553593761820) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412517) (lf 918829986595848232) (lf 64324987412517) (lf 64324987412517)) (node (lf 5033746447) (lf 1062977065341222932) (lf 5033746447) (lf 5033746447)) (lf 24696963176)) (node (node (lf 12147925125) (lf 900825489529700416) (lf 12147925125) (lf 12147925125)) (node (lf 4362543157) (lf 8265060189303468556360) (lf 4362543157) (lf 4362543157)) (node (lf 65426781003847) (lf 114362363281476) (lf 65426781003847) (lf 65426781003847)) (lf 3514795)) (node (node (lf 253979) (lf 8264952072126085890064) (lf 253979) (lf 253979)) (node (lf 106115557171377) (lf 1108013062084804712) (lf 106115557171377) (lf 106115557171377)) (node (lf 1810525) (lf 9076843010646034153510) (lf 1810525) (lf 1810525)) (lf 3473729)))) (node (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 122606218043535) (lf 7379400274593406222360) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953832472922519257092) (lf 108860778528776) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101321431) (lf 1108004267401068632) (lf 15101321431) (lf 15101321431))) (node (node (lf 110511187370117) (lf 711647910458277904) (lf 110511187370117) (lf 110511187370117)) (node (lf 20132954124) (lf 7084369465202851627036) (lf 20132954124) (lf 20132954124)) (node (lf 128107668906121) (lf 15838838796) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 140753327947880) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225023080250851340) (lf 810737553727979550) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9002857885867424759972) (lf 8264952088618760306734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395921) (lf 1153040261929697302) (lf 53331750395921) (lf 53331750395921)) (lf 16577781943)) (node (node (lf 118209782161559) (lf 5756068777307456864272) (lf 118209782161559) (lf 118209782161559)) (node (lf 516123) (lf 828747553519894548) (lf 516123) (lf 516123)) (node (lf 135804116066455) (lf 127557845188696) (lf 135804116066455) (lf 135804116066455)) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3440987) (lf 13221568645) (lf 13221568645)) (node (lf 3557105701) (lf 864774695634141208) (lf 3557105701) (lf 3557105701)) (node (lf 118210990497927) (lf 6789149491433807593480) (lf 118210990497927) (lf 118210990497927)) (node (lf 141302345474265) (lf 8560262128882793775160) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7453250302387237781643) (lf 734172511369134104) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 900806791724859422) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 114358739402766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 128108541542600)) (node (node (lf 936845489248256136) (lf 109955995164712) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015777091735) (lf 7379517383576880857140) (lf 105015777091735) (lf 105015777091735)) (node (lf 1990867) (lf 114360350015526) (lf 1990867) (lf 1990867)) (lf 1693418338057388088)) (node (node (lf 48929945346069) (lf 7526974222785304559632) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 1933339) (lf 12685058205) (lf 12685058205)) (node (lf 14564384969) (lf 792724804888477732) (lf 14564384969) (lf 14564384969)) (lf 3211559))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 100617059360903) (lf 7527091320773662916632) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964745) (lf 8560117987306438590472) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990887) (lf 1153030369411907652) (lf 1990887) (lf 1990887))) (node (node (lf 918820095555379338) (lf 918817891968114712) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1466419) (lf 7896026205547059920926) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 1153040261392826382) (lf 130305886822541) (lf 130305886822541)) (lf 130307833233612)) (node (node (lf 99516339626131) (lf 963869287243235380) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 7527172402059630149686) (lf 1515577) (lf 1515577)) (node (lf 14832672917) (lf 2097328) (lf 14832672917) (lf 14832672917)) (lf 17248821441)) (node (node (lf 119309428007063) (lf 6641611572038928285712) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819226783) (lf 936849887965347896) (lf 12819226783) (lf 12819226783)) (node (lf 12765570287955020955674) (lf 140753327390756) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3424565))) (node (node (node (lf 40133315338247) (lf 3219847) (lf 40133315338247) (lf 40133315338247)) (node (lf 57728185999369) (lf 7526983236581629083676) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 7969930263337716285448) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241477) (lf 1062977068696666182) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938927759) (lf 864776894858919964) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987297813) (lf 1008905279020367912) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920481182422974478) (lf 101165136543766) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 7852679251)) (node (node (lf 30238650343447) (lf 963875879145463872) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953443865) (lf 747682759421771784) (lf 35737953443865) (lf 35737953443865)) (node (lf 103366625961301253300994070) (lf 134153572876356) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3211529)) (node (node (lf 1269899) (lf 7896026197850478526480) (lf 1269899) (lf 1269899)) (node (lf 869299194305118384) (lf 78074452492296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 761933) (lf 1044936280431722552) (lf 761933) (lf 761933)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p29545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x367a790c2711a693c7603180a7000e041a78cc06b020d3c361e28ef29e130ddc1f887f30ee31dc44418f078c063be638687469def180c78b4ef58eea1e2408f4eef8fe61e7e442879e9dbb1ddc4fd8c9b8c062a261e287a586da3c5a3bbc1f50c061d2444587770f4a3b7246cc77b03e6141c46c8aa1078a0db41f487f712f71dd443386fd0d762a224b5c71512b31b943ae48d992d60e0c0fc89770a0e326c46c8225044e0394080810312f60fc43fb87750f12256477c811e92b305140b9895892f727ec4bd89f0993707e428383bf041e3ab406084d919353ade081822699370e0c1f887f30fee1dc43ba87cd1106219c14e87450dfa0a1c39983b9061239024b5c96b14ba0f147808f1d14a525ae0fc89771936082c75684c901b20efc2fa88d912d6052e0a58224993707e40ac816702ca25aa3eec8850fb925ae46c8225044e06540808959804225ac4ac897b878a3c024bbc419083617d246ccf0906ee3c0479083c513f51dee0f98a030ef603940748ecd15c51dee5ab897b12ee141c3bd8ae303f60894113806b020223640a280211d6e05cc55348d991b21d1444187710f0e047c06080c504162a9a46cc97b12ee1c1c2b3856d0a8210c4010477b83ee18741e6821b0f521dec44088d91e3e2d0a46cc7851dea2eec08f80c1018a2a9c1df820e83e7141c0f98a0311b22b8c0fb861d01d2326c7778b431e1a05ec10b87a90ef63bd643088811e0d3bbe77a8a0315c603a430e870d1dde2a9c3a288830ee21e1c08f80c11dee083a786cebd0dca1d743908b6d0b6a298c1c48ed29deb280c57180e903fe17c45ca81071e4a01bc0358b6d176a15cc5d14eef8c0607dc38687471102220c445877b0ee21ddc3d487870f4a085c101817b029e054c53181eb00f2048264dc2dd1aa523660fd82251dca06a45318b6d0b6a368426c8c9b018a3bd455341f38a0e236478c81f31dde3ccc7868da109b2083c1df8f0906ee3c047908f2c9e67180c3a48da1110613643b88c9b0fe603141f68f2d8792272a784cf0913e13bbe78c850711b23cb439b873906ee3bbc78686031e631d1c794cec70df93bbe1008eef07923ca41f64f2f8eea219c37e4f2d8a0e3ca41f84f2b87720304143829c9e531fdc3ba88670fe61dc44418f078e8a1ccc37e4edd818a08120f9c1f303f217c45dd8f0d1dba2ebc78383891e5228c276ec7310e721cdc5e48bbd1dba2f12794c3c907da1fcc3b886030f3e220c1018f278e8e053c38385669e33141c46c8f189e4b1c842d0875d0b4a105c3548073088d3c661c18f191e42272c4f88f2387923c02790c3f10fe61dc44418f091e3f1c343a24f1987063c6478ec3bf1e3705d47564f199e263c3278bc3eb1e2b3bec3a44f1387e21fcc788c77111063c3e30187489e1b26f476a8a7c9e0f3c1c1f887f30ee2220c784870d0e8e17443018a7d1e1703a47614f099daa2b4a783c9bd139627c43018f0587921c34779c3eb1df61d1a46cc8d91e0a07ec11380e51dca3bcc50f8eb78c063ada779c1fb044e039411281a907060fc43f987f70ee21dd43cf878902423bcc0e385b515623c0e0fa860304053bce0fd82271de6089246cc1fb044e04040728225034201ac77288d91e093bce6a98d67057a3c0a46cc17b1e0e237446c8ef29e0f0e0c1f887f30fea1fdc3b887730eea220c3cc878910ce1d1408f86fd01821ccc105814f039d3c160fd822701ca08940d48ee51356283475e83830b6a1b946b38f03868e1d72780c3771dff1c341f48efd8e8a3bee76287f29df303041054ef7877e2d0c386874511061dc44318ee39dc61bf277ac1f912f625dc112822700d606840808ef3804203640b9820a9d7b1be443088630ef61dc441188830e92174475e4ef187060ddc5294eef94fa28c45698eed877e059c7564eeb878e0f145904ee984a634e2773c2e106693b7e30187469da305bc0f844f59dbe3b4437286eb0eba2ca438a8ed903f60894113817b00d6042405d80b90bea14e42cc8b330c323b9c59083c506da0fb43f8877b0fc220b441d83350b0e0b7c1d182e109ea0ee458e85df077e180c5484ee783f608941a38ee5148e0e0c2da8d669db33b545654ed19da22ca476c83ed07e20f241e2838315962c845238ee583f6065c1124edd8e3e3b82768cedf01d63b7476883cb079e2d5c57181fb044a065c0d48a6316da16d416d8d529dc71aec5844ee18cfa1afa76ec3c71db91ef643e87bc9dbf280c4f283c70dd63b761f68ed98fee331e3ba88670df11fee29685290ff60f8c1f087531396042c4f280f5198d1fee3fd83e31db13b6e060811e9db30f843a9810b1daa2b2c0758cc78dd6331a76bc0e705b632da76ac0e90c3a3b0a3fdc75f07c60f843a98ae3165203a43758cc70217042c007810c8ef31de43fd47d790d21f5a769c16f03d93b4637582890df20aac43087d3911e1f4a767c14500413b360fd82269d9714f42b34ec98df21d24763c8631d8b22144414ec383ee0f241f6821b1d831fc475fc88f0f511ec642987b09d7b17542804ebb87760ffa42bc87d10ad3ae63bb87a49d6f07d40628205023e3ad63cf88850f0d3ace28a8eb18c2a18c2106c1f902d20832757c6650cba07ec1128199032e1c92756c1f904193aae0fb861707920862754c6eb0df518d625884e08c6718d42e886329d4f0dac1f7c3c507dd) (ReplayFast.packedGroup 6 0x40be117869b065e096a816c6a50d8140ae117869d04b53e663528f98a05308dc134502787c618a43ac4699881e1a642b8843ca04b079c055502387c640863148224a03f3d3c405501d8e4a1a9c65e501b908e1f0a80cc5eb09c116a620686750845169e2d385e90b513dc603a8f70a02f170480ac53d0b49404e38086890cdd404634c857b0879403e0478781908e1e02806c1dd00ca02a21adc6ad00d211221acc359075e0d6a805c039024a3f6a7d3c22d1f4d40261eb8f2ca00f1644224485f800a06ba221c41708851e5642f8794864f01bc2234323864e0ea419150058c0a187c323482d80ea20b2801c1990c4e1692800c1690c1a159a2c7c58f08853ffe29486e29ffb123c7fdc67f0d7d33a61ee8758836b06d467481c71acd06d60e281cb19dd06c60da801103613fe611a8043048d3fde1c2838114a13fd60a281788dc718142e386468dc31b8c32a86e09fe714a430384ea9fe317fc06487d10e913fbe44487cf90d21f3a3e8c88d053a1ff43e84fed85120aaa127c68d049d3fae2a785f49107146475e47d58556220c44287d49fd302cc06d4fe78e021c4a1d6c7010d121c4a113c3ad074e188c1134fe58c0a3f8a1a0c34106770cec1dc4cab819232aa7f1c6210c8d3f861ec83529fbf05140d74fdd81922ada7edc0b301b93ef61d28fbd1101052e0fd814b0be93f660b08fd684d71abc135464f8ebe193632785e10c991fb61d287fd0fd91f9643a87e49faf1834756420f83f2083a7eac6230c8d11160598106821b04342224e9b87a60ffa72ac6ab0de1391672a87350e66391272ace550e723a6a7e9c40f00c210f27e8c2e507713f3e39587291c7d3f363de877c8f6f1edc7e5c87f0efd3f262a385f49013202443e877c9f8f004400b81069f8b124c35f4fc38d3e1b027e0c6830db93efe1b8838316ad1d8e00187b510fa1d8a7dec88f0fd13eee2e387609f730f1c1f54fb7910e21ce39e87738ee621ca7dac5fb0e85108620684209f6721f44044fb19a4a35541388d389f5f019405245498a9217d27d6c69f0d7d3eae18b85649f532f245dd872d17793e9e17c86730066090a7d2c3e30449038e31483e30eb5037e06f800701c53b961ed8ee49a8335043174fa38c16109c2714f8f8c4a1c843ac4e2383ee0f340bf82189c3f07dc1e780f5043538161e383ec9bfb18c46a0c3ed1a7b214442987f8844b07ec1124cbd8c4232f267dc5ff1d9132f63af8cb187ae1d6a3b3c61b03ee060410b858108133d243d64407846a00f43458315049902b620483a7080d02ae056800501551d9600187670ec91eee36984b6889701cc225479990ea1e62225c4170b3e1ab422544459c3237fc3988e22821b04346fe872f1c3d043639c872d1c0901fe1f0875c80fb1a04361407b80a6015402b8051009e01ec65e8d011a9e34f415b82371f3e362403e86af1b1e1cbc6b1834304c501f67cf8d89046e3e641358d6306a21cbc6c7407b8222014c02a8051009e105c03d8ba3196233ec67e82b70d6204342258f550c4e0f6c112407b82320154028804f00f6354465f8d3f056e1ac47cf8f551f3236541a88d650e5e366a03dc07d00f601fc088805500a2013c7c784450d621eec7cc8d411f4a3e7c7d18cc29a831ac47cc87bb056e35047d1ccc10e7232e27ccc2371f451eee20b87ba9f1f105c69c86b11f1d350611b86b1056e330c2418d411f313e967aa86b1082e04340d4844a9f470d0c1344d419a8209a27d0c3dd0ead157624186c68a9b15342ae85f49f3f08dc35282669f3b19f43604f9b8c16139a7ccc41709061a8c2244f9785ca0d527cac017035d3e4e0a281b29a83067c5204445809e11147c98d40888b105c2224f93809e3e146a184171f2a112c3568f929f2b013c7c28d430b3e3e4e3968d469f2311e47bf4f8f9f0a3dfc2258d550902167c6a9872d1ab93e3629e85f49f0711f47c14f8b89a614ca3c6c87f0f193e26346804b0865201642388049f0f21fc3db44458b2212042224f8589063e0e3518f7e8f77164424084488edf1dbc3dd40bf83fe02fa15ac2b5055e0ee27a5c0bb020d1ea67a587a89f03105c2224f7f882e111a7bec6a91ef71ac41644f71882e3dc27bcc017036d3d967b287a89eef13f47bac7750f5d3dce13586ab0d5e1d727b8c6b1088d3dbe35782689edb08dc1354f6b829206b27b4c14503593d9e29486469ecb223c4244f6382e605840104f6182ba05b40104f5f8cca1c4a106c60d04193d7630585649eb7105c2254f599e9a18c27abc4170d62112a7a3c1f91e8d3d5611b86b104d53d4e303852909c53d160fc8f449047223c411480382ae200c3c7c85f0f1d3d4630384e29e9f21fc400482d8d6209a2414c88f10591dd63ba88288f9b22143e64f4d9d8a212a7a5c88f110120d642988349e931dcc4184f478c1e3d161de820e9073200443f883890af194442b87fe9e8707ec0ff81069e831b3436e4f3f8fbe21d44434f3d8d421afa79dc67d0e26197c35f46c98d921ccc39a8d668d9335a439b8d9e8d8f1b1c32986c89e7335bc6d187391b553cde1bd823f1a4d3cd675c888a9e67020460c4cc79e1e331c44448678eea219a796c38d1d753b761ae88d9876a0b423fdc0d9041d1dee11c823b077113d625985f483e71fec29685290c8618ec30385070ebe13d40f9877b1dba2362792c7290e4e)) (q (ReplayFast.packedGroup 6 0x42462079091107d442601e8246a20f019c051510580d2122c053506380d2418a881c4b90a6544060b383bf0c1e3ab287fc2bd021143f615e9042a1f700dc84650d78d2609dc12c47e38efe1df47c387bd0486096412d82f505120f2c1d287e3066913ae02a8277210d139627285e509d541363de904d2056005c86b50f9806a107a826c69d00c21ef482682589edb0b143558f6c8f1f0b143c7507f8aaa41fa41fc05f107d43de1c583fe88030f4420050f58c5e1da442550f385ca0c72878c6af04cd43be2b0831ea1db0a4433750138cba1b6a69bc3d5080934ce34f903a9a5319ec7e14cb39a5232ca696c60f219534a669584f1202634b42458d289a5b34b42788d2a9a5b404c69684891a5134b66968d2b1a5e1cb469a8d370e9a1bcc69950eb87ba0ee2874c3fd05b9439e1d5820ea1cb0ce40d950e3862e158a870c6a91eb5437e3028564a1bb0f8c86dc6291d99436630384e0a1af0ca40d950d582c60532869d0d315d605fc5b050d38306060456e50d1874e0d72867c03f0cfe10ca866c0670151432e1de8eaca1930f5411050c785ce053275bc2eb0299372e75b8dcaa18b183c105501fa03e10f2861c565218317bc27150bf8c52088a85ec5eb0c8d42ee033888ea02732cc85b9012a173188c1115013a02634aa85bc0691f0142d625980be9dbb0f6476e50ad8976108264accb3022a3252851c7f107d5427e75f8218a1331aa422450678cf61afa809c4f11a51404634284329f9f03340104f738c463b3279cc60904153ade6e682751b7d223e15c878f8d56099a001c78f00052216358844890eb1b347e04869846e3dca364c6c91e71217620a90ac90b700e4851485980c6427a429c415202521462079010908f018483348458e4e3f3a101c1f5040508560fb8214843707dc10d47fb8c1e1fea121c22d048508160fa8204840f07d4103441f881a107a212c40d084908760fb821c843307dc10c421783ee085a12ec22f04b909561178254887b103c21e4259845e096212bc22f04ad210e1ef8eb68ffb11a484c47e78ffa1f9a3d9c7fd0f651e9e3fe87a68f171ff43c547eb90a61faa415c85310a12086429882a8fdf214c410479b90a61e6a3b6c7ef0ed91e0e3f787828ed7211c3b5480f908e203a3cbc8470f2d207e434881e903321a440c47c990d21f223c4c8690f11205e43a88168fbf21d43ef47c790ea1f1a3b4c8850ed10e9644283a48d97223c365483b911e20ea3f0c88f0fc11b2e42e86ca8ca3216c328484190b219422efc8450bbd20f642085de907720ec2ef47eb9086177a3b4c83d0bbd0e963f583a480071da4001476b8ed6000a3b6c76d000542ce33286dca0bb07e482e50b18d52110a857c6091fa940162de9004a0570184815435b882e0d6a34cc45f0d310c9e20b8326849f08d412747bb88321eea70fc61d1c3d3e9e13d8fa6829b07f40a6429584720a52133c23704cd099611b8264896f106425b420983f20822105c1f9041508460fc8210849b08d41264249846a0922125c2350495098e11b82628893105c22442ed84760bb2123c235048d088e0fd8222845307ec114422183f60882219c41508653dbe0388f6e8b3f1ab42cf4f9980e23e62824c23920913e7e0368f9e9f1f0f747c74f5580ea3d527c4c4151f1142b626a8432a1570ed41d88354a15300843308266a14f14f42d050a5831e0082851c1310145428623f8f7ea13f04ac051509d80d23d6a847c469211d426e0959024a13300d4847509780d242563548f7e89bf1a1426f47c58fde1f1243fc3fd07310cde19b83b8900300fc24a900c884700d420787bf10fe20042115093800e04227b7c23706a23dba848c76510150d1611b83450d5e0992134c23704d2099c19b82b4a07f08dc81f458f8d5a163a847c40d0ce2108a1f3ceef07cd20fe207883e9fd701d47ab455f8abe3faa846c40d0845096e117825aa0931b44824508b86860e5a844c113011909ae038823706a209aa416c2371059421e01381c7011d20fe2b9843c9063177c4188875107d20b61a1882ca10b02dc2fa508380de3d6a81fc6af207d41d636785f4831b050c0df818ca097078483a459b8b36412a840c7c50ca21fbc42d500780e6401a83fc54b0be9167e20b80730b3e112283ec60b0acd41ee3518447882e01a4223505783be415a83cc017021d41de0f19075807602a2839c6210c9541c622686c68fd3223c3f483a49f8b19fc7e2506f87fa0b6a820c6a1208141b624f86c6a0d719ec04850698cca1bc2833c32b205541960f1803b0149418e20b86a30916111a830c237105915b60ea80a88ad315a42f1856ca0bf19f47e1505d8c1a082a82dc6c120b319543785041a0821c927cec2a105ad21f63508f9c8f2321f43c844df882a011426f50578b260d1c0d8505585620ee2829c30f06120ee2828c1430319401e3518417090e401a7cfc2b71f3d413e3308663004141361508108a037406c40744df89be10ca26ec4dd099a17d2825c5950be9412615880b90529411e0cf81ee8d33015c34c4ffb8d4611f47fd50459f96022a249c4930d8d410e05981270211410632b86c0812719ec36040918d9a1b7a000c0910002024a81fc34504d140f6206802b084540ee36686f09f27075c7c950398d421b0281bc67b205940d63cf87aaa0670a441dc4fcb9f962002818c02b0b51) (ReplayFast.packedGroup 6 0x4bc7a1424d8d160932956c7ff05424ab2957c77f1e9e4232956c7bd04b14aae15e810aa54b0adc95252a984de0232953c0710686098a952c1ff03f601b408752a384e234aa950cec107d52fa6236847517d12f0e5da84ef1785449603a9124a53f0a6c3e787f697a72f4c13e8bf28007000c0ab4809838615cc404529d8cb2196c01052878d0a00fc2489286a4ff49fc5d9529b893a1b1a94cc1fd03fe105401f8020a52f17b41d9903f0eb94a56350875c9ebf3d7c36e52939e22212a948c6cd1ef71a1c36e44d3876e0ecc0ff81fb021e3dec19340918d0a134c048528f80ae10f2946c415082e129a871c56503fa07e42f385f121c605e2945c7bf04b54a26342928789a610ca827c2730396023a3b7c1fd03fe413a328c76f0ca14a162409094a507014c0dd8088a50300fc01d8564a4ff2ed42298bbca4fb179c2f88564a4f715bc194905180a606ec82850a9846e42a293cc3c907d549de0c08216a4eb0c54124527381960812938c6850d06158a3f2c7e50fe949be36985f4a4db183405d85f4a4d7068c0d38020a4d314f42df8564a4cf0a3c16641238102048a932c3db0c4e06a411252638956128c3518f5aa4c30f6c0cb8220a4bf189c0cc8222a4bb13f492dc7751065496631381990449495e1ed81a50441495606c8210a4a717bc2f585a49ecb3d9431752518b82490a927c0c5040949367318c8108aa39ca925c6cf096d475e2ff917723ad0b3e61b8dd904ee371a165c2cf07620b2a924c16920b9487e1df921ea35f17e48d78748a48f07cc29952238e1a1d1444388890fbe1f3c9118b08a3db47b43a452298e4248a2922c37706da2cfa921c1690ac949063048eeca41b1c343a2888711121f7c3e7920ca47f03040a78f38a47b035c10551e181d2478291dc61f0b8a191a919c3d70ebe48ca91cc6af04c948de1448ff0a46b1f4c3e541e58c120ef475683d70ebe18840f28402a4670eec1c68402a46301b4131522f8512032c14e522d851203d4155522b8b3e22141aa5229833e0d5a8c4c5c92311489e3108648a44b1aec712522386f64832797c8890d763cba658c625196148861e982d307fd487e0b38208a43b1a1c12551c1829e4702901c3d3240545561449154a4370eec20152199f6e3b7a90bc6e5197941ce3af9072a42b1fa43e5829aa4271ec4155521180e2098a3ecc68704911ec63d887d89e7f094c15243039e7e0c0a8c3c605230d483e1de8fd6a41b08fc14d83a10605482e164874d06a9482617083670605481e13886f6a40b035c7a3520385a63cb2900c289053947fe2ff8748a3fb0fa41cd8304a3f712bc26051f98c421d728fbc7170669097e12f8fe0a1ef0f4487b51f580ca029a8f9c52d0c0e191a8f8c37307d147be3ba8500a3db1fac44551eb8e9247a63f784bca3cf12bc25e51e58d761cfa0f2c1e50c91478e17091c6a3c30f3430d81870e2e087419a91df8fca1eb28eec6890865476e3558264a31318848c451d98e1a475e2ff8746a3ab18842968646a3a715040a651d184de378a8e7c25f01fa0b1a8e6c77910f5472e7628746a393187407a821ca38f0c143ef88870e8d471635d86fca38714f42d151c18e0e0c828dfc253066546f630f85c50c9146ee2578500a37342f427351b782de0c828dac6bb0e7546ce0368020a36314cc32651af911620ac31651ad9eea14028d5c6231dc946a678791a79fde0a6a8c6c3df231946963568442a347054c10151a19e7e0c128cfc3d70ebe10128cec41d029e15928cdccbd0c0a461c1eb86210eb241a680e86a720d146661eb8402a32f0f4c2024e7b8b6239ea8cac3d30599464e21b8584a323060c19a518f85c21fa28c3c61f230d463607f8f72a31717248c4c6050c91461e2de8648a30b03fc16651838d4a09928c0c773110d45fe35684468fdf1fbc445517d8d1609228bdc70d22f3221c3b98740a2ef222440f84c0a2eb012480851738d061c4c33286da9d770f441c38ebaa2e3011c123516f8a5e1b1a8b6c77509f945ae3408248a2d318247a251678492091c329800504cd4596304820ea2c701cc7c0516187a20e2c201515f8f121eba404c05508be1a7404788090879268e4d180f51341457601e824a9d9f01ac76750798d3a09627b6c06d1ed901ee0359079036d0006047807b0001456e3108758a2b301bc84a51578d3e01f2847c027210e3f2c847478f80da1e3a8aac7e90f960a728a9c65f20d14546013846b2119453e021824aa277011c89d514d8cf243ea8a5c6271d994526346804b0495451e417857ca28b0f4479651438daa0a528a0c02b011d44c615b9130a11300940289088849b0c54126458d8b1a16242fa513f856e410a89ec67f091e2176022885ca2771a04189824ca26f0bec89b51398cf21082241c6a309053f3634b802502263f3289bc677048542b633c90aca26b1a04360513385ca0d5a898c12f05ad44be34b8258a25b0d641958b02a2571a5c02a81171f9b0a8c0468fcd04b144a609a82dca24f1264363448389060c9a88dc12f021109a6891911b04d144963588266a2470c341234faf83ba3eba890c03d014d00d601a82f90485447e02e832b04b544762f085a4a237194c12551198326053288bc06503b602a288ac5e90c8d444e01b8679211a0be4888c8070ede090a887c6810495443601f8491014d442e03281db0145))) (q (q (ReplayFast.packedGroup 6 0xc7c190804704951e6e3cd87f8a5a70b9c010521381d22b0a87fc60b084e43fc2b1432d9c3e0f3c9094215854a0cb410a52d19d7e086a92ec71f24b94b3e16492cf0599443e14782d0a1db1dec87683b88087010c88752c381ca436c96152cb878e4b2a967c06d20514b361078ead00823f6a965c3c5164d4b2617483b8a58f195c3298724a58b042c65b92c381d603a456752c1a542388a95fc2251d9a01ac08452bd81461292951d2a31be14aee00b81b2a56b018c85f52b18c1e083c26c8d50a55f30649528d38a13b12ac84e84a0a54b019c13152998ec24a5e16e8d5ea51302e414a528381d2187410d5277a04e4acc0715275860e0ee2939c62907c61d72108c175042149b6377866ea4bb1c6c3374bef8c1a2fba928c38115fd1436064850d23f5490e3bc83eaa453053c3838568a41b172c92151c18a321be216dc2db1abd46ce37280e29fe347fc7f8888d073a457e3bc83eca27f0f6c1dc4f1b877e3c6a89cc1872263186c10c51118a423ca48ff50ff8bde1382872c6bb1b5d438e301924ea1af0dfc1f84bab877e3ab25ccc45317550bfe01982fe971f1a745cc44d3971e134a847c1f924d9413e02a904e9f9b11a48474b9780b63f3233bc677172d433e1ee9228a15b14f4928508d8c3649da83dc027250541e61bd920c8003009400044eb88ea13aa822c12f21fd40fe01790aca03f0524872501b80da44fa01bc0372271403e03090789eb311ac8184f1b8c1a3c6a722c0432245163e20b858e90a3017c4284e4387aa3dca393ce450e4e1cbc3968e428ff707e43fd484383f6210a7abc3bd04193d0e24b90ce910b01d4442424f8096093a76bc3d524b133a6300927297ef188c5f9c5c90c912fbe756820f01663d8a5f5c6030f3e3b1410191c11dbd2fa63108ce8978b18045e24be581ae49225f1c76101c52f861c183f097bf086c8af812097bb0efc1064003816200b40014bd58c36060410c4bd3832e0f6c1a94bd185920b3405991b2840b180c1024bcf87ae0f8c57183e11652042c76b8a02979b183c1074bc5818e081226dc4cb09b617d25d5c02b0ce22eac957808e97571a4401586710b6a407c8464ba98c3a3ddc10b4ba7a4ba15fa17fc2ff02ad2e9602a90d697433d3c8a64b9f892e41ea5cdc065028a07540d94b99907e406c88f4b958b7216dc2da8b78971f01bc9584113971e044c5ca4b9785fe090a5c9c06b021d2e465d98bbb08a22ed25c6c679006e16a417f9110970f01bc7a14b85891e4a2201ac035038a403c3dc40358cf200d2210c67108412e0e39085aa8edf11e494446999eb21d22045c08b17590ece021921c81172f041d9808a8be7011c90e43b38cf640e42f683b321c50416025921c81172f042f9876f1706022c3439275020a1a645c48b870e662e3234ccbbd04ee2eaa082cbc101162e0c90e8005252d022e3b78b7b0ede2f5c5c2808b00ea2fb40368b9709f22e9c5e9408b8be62e0c3b78bd717222e945c28bd100522fc40e180530bda17c481f8bf70b4a041434c877d0116113422f888517d91a667d986991eae2fb2082c76f17ae2e140fc8111020a2e5c089811717262fbc26c80de972307f42f685f103f601c47b78343105a16840db4b8584fa2ea25c1c76f170a2e0c94c92bc97072e0c95a8b88970b1dbc5bf85f3243a011c021802300962e148988b7b173201445c88bf117c62e4c5f58ba108d6072c089808b0f06201c87c84b90dc12e460288be904fe2e7c5c88bdd17c2071c3fe811320892e165bf8005111e4a945c24b7f97aa2e245bf827517052e165c28bc517362f7c13f8bee978b2f9413f8bf2973713cc5cccb9b04fe2e625becbcd16fa2dfc1368b828be72f143b785ed076617cc95c8bcea1c734a43ae45f38be6179c90e80430096438a95cc67b1a522e2e81c875c970b2e145c486f317154a5e447929697af2f5c95c8b88a56f1c841ae4bcfa57e2dea5e2d2bb256e2f3c3439127177a09dc13f8bab175e40fc93a8bc90e4e2f125e7cbcf256d4aee95b8005243a2f3a5cbcb9b04fa2e5a5d3c6ab057240ea5d2cba704fa2e9295bc76f16f52f5695b92ba979f449c95f4bcd979e09e41398bcc979f2f541378bcea57f2ea413e8bbca57b2f8c13e8bcea53309fc94c4bd7a57a2f5c1378bd0a57b09dc13e8bcca5772f8c13b8bd4a5732dfc1388b7ca56f09fc1398bd6a56b09ec13f8b7ca5332e2413c8bd09787067c0f6410583fe07ec15b810490b70754051476f90b61dbc81b8baa8edf1dbc5d7826d17852e8e5d1827b04ea2f325d1cbcf04e22f5242dc76f175e2ef413d8bc28edf216c0f38ba30ede40fc81b8fa88edf2e8c42d92990d8e027c3b780929747216c04c806717464a6695a8bc3a4fa2ea25d1c67b1a523cf41d985ed0eb9216e93e885b03fa07ec5d18065035e06b41a3834317522f0c95a527d807a48725e1c6c70bda17c4245849f0b41216e42d85f3007e179c01c803b175a2f0c871c4e30dc12f0e09b80ab093649f242dc17b0be6179c871921d175a21645e180a910b64ae494c84e30dbe4a760fe81ff25394a662f685f1092e125494c847f0b4608dc95b52b983fa07fc333866900412f0e8718067243a4ae46948bb700d22f0a95cd2b517514ade65992b5975609c45de52b38d4e1bc2871d0e3026e2eb2871d2870bce17c4055849b21c5421e7e59086a563) (ReplayFast.packedGroup 6 0x4c7c58391010d7644445b353a39e364e1c1b78fdd8d7635a460b8d6a9933044406f8fdd19314e8632f86c0a73f1b846da539d8eee2452625c27518953f067e08298a723174c2c0525587be0efc1589255077142d614780d121694e1e3bb8a8ca7031ddc5125311830605fc57952d18cca197439252c58b7e14f4961c4271eb94956173823b097249549c892dc848b0914191529980e20b2a7f7c239046e0b227f4c29d1e673fbc3a24ef58c4a1d726dfd377160e0dc45224c97863a1a2c1254c3f8a7a16fc30584270ac521a607485191dea21a260bc67b0d822b8632e86dc834b06940d0802090d30f3494142db8d5640a208dd3870222046c1c392988237044408d82da8613182c7c6411b9e360f5c088938705ae046c64b838d10d24c7c18490dd01ca2b8477492d086134b0c1844bff984a305c1388c1495c32a549c08c3e861304446df810b15c232d41e582532621046e088811b05b20444962862907c64bea132c0050211046e9c3838d07ae09941fe8f1b02224b0c0609399061243745ff8dbf02362b8404083cb26210c267f4904284cb0f5c9c3838d077604445d6877b273a4e343fd860f01a23ab40af830907720a54333865d004209947998629257d4e769c3838d02224e6460c877727354e069c08a4c817302e48a1539b944a02045465399a6de00e400780da9fbb03147ee5397a56a029292ac60f077e49528c8c71723214e563d693938f32073a4cac995133200829c8c1f912ee183c4cc538f8d16453c18e52c582224b12345c31d0d160c829c6c6e11aad4b561ed8354a27f0a747f7874a865b0b9489f42ab85120cb2152c31f077208f4143829a85330c7c34392d4823728dc5228289079e0aac70f87850f961ebc08d82990fae0a929c3d38726514e2e1f29328a71301ac0d6537d851203149be538782220f5c1dd82d707fd4e1630c8823105214042ee85809fd300147f453839df63b7a152c26f05494e060408af8a6ff03ac28c86eb1d79184630584e083a30e140e8432d8dd60cb2155c3cf1d7e1f4c10d82ab0c224d72867c2e5219d4df687187a38f461f3c14e5365a606438a9a5c3d51e593ad613d8de2988b1e9c9a54c3f818a3ad2616cc3f185a09ec6225311951a2b0c144936521c54c0695790f106ad36fe5938acf1b7e4c42968c0c515192b869808ae10f3a0f3c30e92d0a6f71e8c3e7829ea6cb08543ce5295a6ca306c69d82771ad147461c188e8a06b18a44bb4dcd8d3e4a526dfc3cd206930be6178dcd23a23152617cc2f04ee09f46df4bdf879a2f7a977d2ef26ee2c3a9bcc2711a75097e0cd825ea5d34ba4587838514d130be617827118794dde1b7838514c14dc61e692830f5e1e24970c0e925c14cb62298c72a55f0b941a9486984a20e341c392a504c648c4038886926ee4abc65b932d01ce020451b52b580ca4ad2260c52109814c5e3019316a6bf03049af534b911a1d2a799d37126963ccc0318cb7265a039c7748ae0a6e301940359370a6972c9c526934b159d4dde57c8b27149a2b3c040817f18113cce7998a45160e4d2c5615371a6e23ccc9968cb69e673ba47998a60a6eb08940358ecca6e7028c9b7803b0411356669c8cb7054635629b8caf91e6629329b7c03901452e2e7e18b8aa6db00e40524c3b9876312a9b5c6c11f861a843ab53698d8e330a75ac2051d6a046a9b3d36704f209cc6915367982e09b460a5365a6ca09d41398c24a6cb350c13f8c16a69f094c9a7536385ce0ee29b0c27b1a454d7e75c8204a6bb1b943ad535b80ca06ca9acc1210df61e2e3c5886ca6af476c91c8756a6ab00240d9535380ce43c29a8c06720514d3e1b78d3a84231834108534d85be0c727aad2391eaa098c03885a6987730ec1388c90a69705fc67e4331854a0e8419853498ec2357a9a3c08118354d163b08d72a68702ac61553418e421d7297ac2e507b60ee431492f4a67f1bbc03f533d8a324a0c0748ef4a6771ae43a053399dde2f1286dc61b1d851abe1ee838905ca065c5e983570d5e436a81ad03525054cde35d8d54a66b0f8c434c62910d1047e28c811ea667039c76153318dca1c54939532f808a1592996caf901ce2b0a995c1df04494ca60889298a64f0f2494153258eee2a0a991c7f11d7e4a0a990c6b90df94c7e3bb8aa4a63b178c2f784e8a6370e041f853198a32354298bc7491e6a081210ac1f71d7e1f4c10a87e8a14b0654852531580c6029a989c28905353bd677a87aea623438c54a530f831e474a8dfc7e10fa6094c1b491bea3eb07c48fa81eca003170429e9000a61b0b7c3f4530b9d8a1d22984c6032606080a96ec10325b94c1e3b090268a1b47fc3f7850ca4ab05c492a50db97a6065c86d8266a60b094c69d53039e6a3b7a980d0e3154946fe8df83a105494bfe3838746a5fb109c93452fb9d9a02cc95f52f980e2099a97bc6291dc94bd676680b9257d4bce0af817100414bc630e8e22a5df0e0c1b68a609ddf3bbc1f652ed87920e0c9508bd4a5d73b0410d52e987020e0c522450d8bfe1432973d26b04490b6e3b082daa5cb12cc95f50db80da42fa434c86900da436a82cc65320b14b8e1da83ab076e43b2970c51902414b7e5388187146d4b760808020808f196c32c83b507560a3c190831f008e4b6e0ad8020a5b308940a581b296d329845b4818115c14b5e1748704a5ab)) (q (ReplayFast.packedGroup 6 0x2e62269d15909a54c3e1e69310a09b05749874bf78c0a2fda33bc0330ced1f8e01987e29fdf01ac8264bd19fde2f42848c05f21211a662fd8698a45701cc91544498b221122634cc6908ca32129f5c00f000a03827b2c15b1ec91c161e48bd485d30ba43878704889301cc22453e9801e001406d4def9ede168236cc27d04de37ba149c2930db14bae96d8c6925d632127c4c5ef0bca3e242b553e78bde17942b353e58c664f8e69e83f0802f005c00480dc9d370eec74d42e780120b9c0b18c9684230efc1084fdd8a823f729f0cc191aaa09dc69c4e6188da3982196c1fb06594f7e9798eaca5b74b6c73384551ced4bae2298c74a5b711842368e589ecb15147b252758cfa1a0418f51198c1e1382875c5650ace1c442194f899f120c8a06ac0d500414356172835387ba0d4a7eec2e721a93d9617391189be70f241f64d279fba349a2a4c5530a91167e93983e30b3e08926f1c04125b5375e3cf8ce89ba339c4742846118fd37161ee875c9b8701a48904dbf996e36fc6a84dc18c2e3d9410c4c4d8192031453f4c4387924baa61ac30d24e930c617290ea947b28f41b68a3e985b30d46218c3104e209f46164c43986a09fc13a8c2c986330c413b8dc0986b30d4621826d04f230b2621cde904de317a61acdd11b8a09cc61a4c33989a30cc138827d188530ce61982771b8531366eb8c8504de37ca61ecc4d1bc2378c13f8c3c989b4f7c62a827518994f7e13b82731bfd4f76173815b02994f6e18a8568a5a70efc0fc877b25a60ee29e5cefb07e12f3606b8bcca72720ac319539186da269a9c0c6130af94c861b889f8a577003c95d53118c36061c10e52df8a364c82777ceef19d14a5e1e78bd4a4274e4477c5055a2921f647fc84e49a6f032c14f47038e1a415219dd29700464e0419d92df1eae0e521a5cff922e2082219dd381077a0f5c2028111270207e438183bd07ae4b7c1a5833b0e06332c988907924250cee95582b106763e821a5c3d727020ef4202811105ad0ad61a582b496d334dc5b446ef8dde1c92988c0e915b142b630690ac806b00ac01a52ef8c1a083a96fd381077a4662703c06b035d0d361a683b89a6f4c4496f4703a702409c071862907c61a9c9e58d3721ba4bbc77292590e4a1c0c9ed83bf27260e4470352efa7024f2c69b83e30c52089481392ef25d20d1c70353db83f20b0a977d3cb270234dc9778e071e360e4a9e6c60d0ac90d361a693cca79704449e54265800e09929ecc1db04494f5e0038005020d4f56855935aa7a71c3490c53d184da34aa9e7c2ed07714f360a49386a52f044494b53878e060bb29c0d3872701477e1e691dea7974ea416b5387a0f24e1a9e4c263254a01c40f453c783ea07dc54150818c1e059484052e78c4e4b9a9e2c6c71b5d4c161388c8086c70d8c98247ed8c4e405217dc29705f60bc43f653c39d7e2f529e0c23f1a494efe34986970ded420606c820a84af08bc8408256a77b314c62a845d18a14eee414857ea5cb17ac9724d37877a34da9dcc49b20c90e9676291fe85ef3b143a287cd074a0bdc14d4e8d9d1645cc74647e585c20f141f787e506654ede25892b2a76b005c0088108a7670d9419a53b18caa1c4a9d7c60b0bea13342b5518f8796463a80bc721202d4e4e9d7939316914ebe1bb836716b90f9e1ba83e723454eb61758356a223180c88853ab81d242329d4c0e3057a43729a0c3dd268114063758500a7270db45a047a1a7261e823b8c7710fe64e9e1bb83eaa74b0af416c4f5f8a8214fc17642c3877202e616180b89c07380c7af8e00a74735bc7af8d6a90e7221c1be8872a73b17742be539b81c6409c75792b28fdb1fb44468744a733355c6ad8f5f8d063d7a156c349058d0aa6156839d05514e06011877715394dee33e86c10cbe1c4a888d1111e0d4de63cf8ec51e060bf476f5371807605e29b2cbc526ab3cd48ff5139879a44e29a4c70d26c94c963298712a56348e48ed875ca4db03149bd90e2a3bf061c30d833523be086292ac67d0e2544464458eb9234542ae00480110145415630191c6988b180c6228204a06712142d14fdda6f235a27e0c41b082a158a6dfc11718311bb6376926c96cf046c9aa80dc8237003c00280dc808f006c00680da8047046c02390dd00462f8c15e93488047011c08d90dd01ca008c1dd838d1b7e2d9c1fe85191aae4ac43704b67a1ba0f7c5b384049b7f4e049c380810a3247143c581209adb10c40bb8f5c99330d1c9394baf8c1613a42f7856a96cf0af4071402380464ca221ec3bf2221008e08d804707be07ec1dd83ff00460b9482a90dc80470eec08d804707be0ffc0fd862921ba210c11282b1057a0adc1dc927305ce112c5b38dbf036635b469d8d630ade164c34b80611ace008c92a86e11ad5008e0889387270232642dc8081097210f460d880b0156028c7a784270046107c6b0403d992e00f418e4047a6523c6c1dd8fdd070e046c1ec80471d760b94088938727020e145d78c9920660ad47e092af06aa1c849a3860b01564e6421384e900ca13942f78fdf09361592023c3bb1fba0e1c08d83d91d760b94888939d270e1aec3bb8919011640cc1dc82b51f8242ac9578da924ba066c33e8046a63f03a410b511182ce4e3c90f4fdda6523c6c98f8fdd264a0e343bb939b26e13f765b38f1b1b7e3f749c34b67a746) (ReplayFast.packedGroup 6 0x308a205c60d0bee113421280310cce196420b840b082a2464448851513222e4494686b30bda14ac36d890d095e18547598d7d1b162efc61388491096213c015883b1d8a219c3a186f50cea16a437f86950dce215a5c8c5ed0cce1964295813710071b6c6ab45ed884a182c29a451d87be3b32212c0310cce19642f684250c0e182436d890d0a16365a212c031084a1474a1f45ed8bda1094018851d0c7e241a2f6c031084a147429486670cb21b6c2f6463f8c1250fa2f6cc9d1b691476333865903f2241c28e85290db62f0228ec5ed0dc5109620b8415084900c620b84150a3a00c4212c4250c7e2e445da844f125918fe40184190836327467586390c7e17d2675c41728a250aa64ec419083618ec474c6410be9200e21284171b22514c228892d1b4d10969148417082a360c6ba8bb308ae512c6bc40318a3a113420b841528aa51440188d751af6118422e8c1d1af21094319884b1d8a3b7c40181e70e6a3582401c015001a02a2212c031082a105c6ba851d28aa51446bd8461183a35dc21288bd026e3532212c031082a105c6ba851d28a235ec22e8d7908c2307410082ef100633ac0a9842511d2079c6b04803803e00340f18178884b0bbc32c866b082a0bf43898d7e80631474a2a9451089a00546c6845508a2114c6ca8d9f184a49fc6b48031018204cc10290650f3e1e9c678884b111a18cc76f82fd117900c628e8d8d08a65154a28844d08a2367c22a8c2524fe35a400f8015001a006c64e8031283e51648328faf014a33c468381b9028610944258633117a2654177944c884b4de44018424a8b31474a2a94511b1a114c22a8c251b2a04dc6aa44259d8a3b7c33a8424a83f199c32c84b90db636a293fc015001a507a6c6c51d28a2113420b8015001a36242368469183e361c6c6941f1ac5363628e841728a236246c884691b0e105493f84191b1a1524397874f1b1d363628e841728a2362439a8d8ca8ab1474a2a9457882e1054a2b8d7508b235eaa2bc44f08ca3622a2ad4510a39514e20b84151b06113c6c85451889a513e33086590d7d4cb6236932ca89b19643358713082a106c305856b287b053c9aacf351e0547a69aa8ce89e9b180c8f48f0e976f219c37a492d9e9a2edca258d9c8a3b1474a1e85c7125951261698ebaa87b1474a1e94490b9623a488888bd1e1e222c75c82050182513420c84150c1614ac271544d801a007c00d8015287a26549aa800d003e006c00a943d19d22652a24d43d2892199c33086590db6251436086bb1b51512620a841b1eba4a4c3058fc0a883185434c543da87a180c787888b10563ac2914d4412452105431d8641176625daa22c14f1e05510620a8d76a87b1474a2094450a2a5124283943ca89718fc31c8976a89312e43338659082a1b6c6be544787761012a20c51d0a0e5104a228515287951162e38c44a87b2664305943ca7ff18543174991882a105c4c848bd917a008c4b24c45882e141c20a899189421b4633086590d8114769ff89910a3a180c368884b0c2a18c42838c45288714244c3544189764c5a79acf351e1d4ffe28e892d882a106c302892d0aca4a4e383814f261124b620a841b27fd14762d6892d130e4a4c33386590db614745e08991287e18fc6da543f8c4225da949c619131616f49494f4d8c862f2ca20492d9e9a50fc30e892d03f65104949543fa87a181c949c61513213d3694985071e9a5104a1f8990a88318dc31e89769e9b141c2f38f4d1322190c5e54f4d8c06105420d862f1e9a212c383879f1e06053c2b552938c0650f43038991252618baa1fd2930c6550f620c841509c650ee0609316a45310546c14c458832105420d860b0ac6138c38380c118891b46762879f082a3b7c9148f028c2317bc3084337867a0cda366c6cd0da20b32809c653202550e6028811708e60232a1bc0530052070413c808ea86b076c9ad54338bf61d22a18c3bd17dd50aea158d9f1b2611646c34d01a86234042ba8d8ea86315cc2b88d0aa85f15948ee85668ec7050c3b1542d9aa6355439c8d4aa85750ac6ca845d1b0950ae23784571b1150a63028646a84f355413d8d4aa84b1aec35c8b14a847212c759542183e61922a0fc1e70151216e032885aa83b0a845d2541b890a04dc6e14b9b865215bc5cd541980ae009c0e2808ea82f04dc055541580a607048a0503d8ce211b481e54139f7e29741b68a62a48b49145ab8367168504660938fda804b009408c808ca28311b48a054118b22458a890c0672241503e3448eca8a3b147434c540d877a0822860c60b218215aaa05cbff04fa09dc69142ad876a0ab26fec3c90c2e37f2155c0f5055550261b683eea80f188c1ea8224971f09b45c7456d80ca00ec2b647b78f6e44daa02c0d709c94aa603180a4906300a495445879062161aa01c56f1fa5486e1e9921a9fa71a747e95401a31a1bc29ffc6050ac54ff61de92eea7f717bc2f28562a7f34fe461b8c6104da311a9fcd3f904f209cc6e353f99ba609bc6f553f784f2373a9fac60b0ac54fce2db8632a5cf0f549734ecb8c0a16f47654f4d8c0618b47a68edea0eb49c483a86daa36f0b941c491b69f6f3edc3a34f1587be18a486e8225031e4b7243ccf1507d920d641a8878a7e31a8c22153ef8d8e36529f6c6130b5e18ba988c247049200143299028a41b18349064b9980ae)))) (q (q (q (ReplayFast.packedGroup 6 0x23267bf865d096d230e03490a0917b421c8a848b7916e307c2288c1c916f11ac22f8d74916343c41ab8262915f00a4029808e90bf45fc2d14855875a1592418c67b0db91d4681f8fcb00491b1602a88308cd701545d288310542044416c46598262409231fc6b10891052e01d806503aa02920a3c147029618c61d38eac8a2f145c758451d8a7a16f42b1442587ae3bd220dc3b507560c7206ac00d019e035220bc00d01a63f3a20ac415147e0ddc51d441586fa0e0c57d41ad8012217a023c1f1067207aa018c37307e10036023800d0a3a23ba006c0311be60032018c425117a00c43fc882b0a2a18ca018c425117a06b40238415006216bc49a90ad11dd00c62d681ad082e00c420d81692799106e21288bd0b5e244a20bc425117a185c2d681ad001a105c20d8b830c4a168c0bd8eab1d7e1fc4424863f1322141c2fd86308c7f16b4362800d281225b22bdc57b1b0d011e02381ac8aa703fc930400d801a147678d81ad0cb219ac389851c835b06b431f400d801a24020d6c031035a154c2db88c28aa706b42d68751035a16b4a1f8175279906b600681ad0aa622bc293898a8c57149c9f241ad8c5606b428a863310aa1de45f08dfd119121462938632909f0dd41f5475787be4612368c6210ea918fe21288bc835b06b431f4553884a154a01ac27900691b0e1ee875a8aa7154c0d684171b7236442778d9d09f2332c0978d5e8ccf18948e146618c4a168231fc0e30aa700343b0441987a21062291c3871f2d0a8e6a38db705463322287d433111620ac9f94419870e44ca205ce0127ee315a125cc3b04de09f46fc41239b9618fc1368eb4808f06b4939862922ed007e440930d0771006e1eb8756801b0034283890d288222f2006c01b003e105420b800d01421b44252400d801a199c32c8419082a238c023401b921a22f428a801f116e003400d81ad082e36146cc84f9197e049c6a8401f801a243445e801b0182007c12588b10a46102c09188dc8817003400f824b1eae011a091c123121a4fcc45e424ba40a241a091c84f0f12048c4a0401f8cc219643619452803710544bb84e4802b0ef487b400d921a22f4205850f0aa6199c32c86df0816105c20a8e751cca3a1c22988511c2e105c73a84151cca114c32c801f002a003400d82d32152092c951894090a3261c006801b01ba32ac4584553a89e102e32c800d0816154c1258d2a8aa7105420b86d10942199c32c86df0816113400f8015083224b45e08e751cca3a1c33c89951d12172c2a985bf0a9243ec81a874f0ffe06bc6d98fb310a234724cac7351c7a0ff470b492d8cce196436f8e8a8817102c486c1ad197918fe6f082711bfd143e284850f130d10061dd84008a3b105420d8169283d138607f851c835b138445e8515035913860d685070c7e1384018850b1219138630384e0835b06b42d6892d117a262e319884b1d8a50ca496c92d035925de33386590db9238e36e9118916f198432c8417002a003420a86c12579011e3338659082a011c36e84e48ea318347e045ed877a0ffa0d6c6c5035a17b43a88995120d1d4621288bd0d8a18943a8898b0b5e369a2f6c1ad11c614ac33386610de225dc15e90dd084a22f462285ed0c4a1d446d38ccb0b5e22dc0748934988b198432c86c1188925de91481ad11c6127462285ed0ea2357a2f6c52b0bda25da622cbcb0e9a3ea2471d45b084a102e28a88bc835b109445e86c5035a3114a2141ada8b606b45dd84250a62369c3a8840b12ed06b6212866128b614c432c8faf084a14d445e8417003e005420d9459025a238c86e86250b42168c39081aca8b7198432c8d9313221afc6ca8d9d0e5a1d346cd54598a6a0284298545781fe4372a2ac7051d8249e2a29d457082e10546bb8d8508a636529e7c295279d51360c08d029bfb17ec6fe45238a4e148c458528d88c2319a66cc0e919b147ee40f884ea3a30ddc38687151f6d34f669e83ea9707189420b841b033e2e0a8bbcee5251940d60fd903491df00c44774901806224024cac1f90c1e25da4c1c3dd0c52089481383470159100e1c3840292cb0f5c1dc48e38b6e16bc47149198a1612bc8bb42ed8d763a7a161c2ed058522f60188919003e0054006801b117a2594902899523fe222440f85ff006224644c185e11e8a03044ccc50b23f5260e0fc860d12ed25964c188bd00622464a268965133222343bc83f117ba47424ccd1ff1332514606b8210a89b260c1bb894587e21fcc7628f1e917b251445e544b87ca1d824a2d079128946a614491a8a87f19643358712a79b105420d93cc88030e1c200541f8c1a15aa9bcc24b06450c861dd8320a5b71bc4939528d8cc219ac392927f87c6496291ec60f2479477e17083670e2e477a914c6610cb23ebe20b84151f5d1a6e34d825ca2970f8c95f4faf8d82129a190c2e5070e0c8272dc509235d241e018890689c3199c32c8419082a1b742704d8d8212437231fc1f90c7d21ae0648c9e904320844354d7f8ebe489a675cd011a09327630f85a2977f18942d14b9187aa452a362c6c5177e11745c8841528a235ea5dfcb91082e10546ba4b918d8a1144234841728a23622448c6230c121922362c4171b0e113433086590d8a10546cf84531af1215e96d845f08ea11ac72d47438c4a17d237fc45108ba31aa34ac46918ed16a66bc8d8708aa) (ReplayFast.packedGroup 6 0xc7e1f186630cda463496d90210e4a0d1c16a8d4a863b007400981af07ca0c7418f835f06a6254218fc603063e22343a392a1192a0f24a2a83e712bd0c7e3bc87a724f23c0c4628153123d0c7679a8f03029e0c743838edf111a1de41f8801d002606bc301823706be43544918878863b08d4191835f1e250c663018878851b14b48dc4257847608d418f9293063908ae3118224832f08ec11a8f04805f00bc487822b25aa23ec1e2909f03f616bc3108197117e0e0c3348663002600642de86050a7a17d425b825712063dfc2dc86b90b421c544b342578016007421392c327f60c640bc422b805e243c2d78621032e22fc1c188eb0b7a14f430e92790fe23afc1e490f71c4605ec47d87210b4900be0cb88bf005e4bb4475402f8456065c45f85b50b5e0e0c44986690cb608dc2db86dd07d21fc43f987f70fc23b1443391ff0e8a2424384870b0ca2226428c802f0df2471437e83a105120a3437286e90d72464412b80e303e637c2328c3e30c4219a4331918d280243748108fff11ea49cc072817b12061c543758511270916de1158197117e23dc386884f0e8908ae0cb88bf0b5e0e0c1ce83c711ea463444c83f10fe63b140178f1f11ed00be28c8197117e0e0c1f887f710ce1fcc76287cd112608ac177829d0e8a1bf437c829b238a00bc384870b0d6a1b9c32882428b5f065c45f8383122a17ec2d7890f27c64fb22d7c197122a22fc1c18237047616bc47d92d507ba1c84475835d079205ec97945af832e22fc48a85b70bf63a9c3fc882b27fd065e930927f24c214f42e086250b5e065c47d836d0cb619b44758ef30e2623dc38682e117a62f9c48a86051d96158c2fa814f238e17fc48484c51fc53bce47592610b8216bc0cb88fb046a05bc191870723a2245429e862506da0f143318013261a17442ff90f7121205ec7795261832e23ec331866d24c116be0cb88fb0cc619b42d79261921e1c9438b92611b654b6e3348663231a4b6a2d7c19711f60db41e285af02f6066447593670ba243da9b3c19711f60f141b685af02f6066447592f3122a075c986d4090fe63b2c76292fea5e7185c87b45af832e16bc48a92f311ee2f4c93f88eaa5e723ec8e8870702de170433186670ad2230c0f551d19f6a22343bc94088b5f198c32d80130cda187c2e285af0bfe4bcc484871302de14f4779d1c325863dfa2d7c19711f60db41e285af21da1c1c77945af832e0f941c841978cb619b40cb890f033e16bc47583c923a21c4c47b83770e1a2f4c48a8ef325e7171430f85f72386147477d923aa3a308dc11d823507124abc1d38f0582de0c725e9c5fb11e30ddc78245af832e49944874197846e08ec47888eb17a646ac0cb83db071224541ae88f70bf616bc8e851d58b924752478d2f3071223dc38688f106be186c1e48237047643dc93c817b0fea0f743b9835d0e2a46d2979c61b06a605ec1e490f7070223c2973c5c30c994b8e9c183eaa5bb16d438b873ca13f07ec84f52d587b608dc11d81a9256d248e1e483c51245191630f85bd0c894b4e2fd862ea39b053c7654d178e2e345a84fc3e30ef50a5e14b87e892cf0fac8e6873e92a3427c4a8896706ea23427dec2891f794af63868950a547151c26e52a18e1a247a935c52f0dc54986334865b0db9497638688a4a45308dc009801d047606bc96a81b2916f222444687cf0ef20a741ce83e88b5322dc2d4492fa3fe24ba8dcc60723712ffea058bff1a8609bc6974f91a8ae1bc4071411f81d2047a77dc66300263e42427cefb109d489e2948644a13f427c1b2836111a9427e466836b12a9348e294864c996b1fc42e8909e992b1c344664c4398860fc21a9c23704760d4a083c1110016004c11a823726ce029c0608019192a04440058013046a08dc9b380a7003209b413d8d43093a34fc08a81071969325669182751a5e12746958107192946ee06288f0a30b0b849d951778a1646ea8a8c93521b93a6635190829c833a6472087291ca13a6639587311d31452e28a8698a233008c50750fb80462772632c6ff18c91e863d08f029dcf061c1b38717079a3b9a87bd2a1043143c630284271ea6171c2f785649f9f003c0028fcea1db05bc7654e7b886e39ea854cd711ace1cb46b450a78c463112852c3df1ee5428630c8513086e140a843c629229540fe1ef8f26a06b3b0470f4fcf8c46250407d82229f9703dc0064fa9877a18248b28fa91d593f067669375120d3ebe38e87190cdd3ea6a038dfd1c853d8e310875f07ae1d623cdc1d30f360faa7b0c62310851d5631287549e4f188c7b9800d04493c569ca82189deb1e7c7628f271e053b3e75f8e1e9d6b1c341bb8fb69d6318249134eab86864a92744c09f013200826fec0b3008200326f1cecd1bc30e9c1074dcba29249f42724db98732352a457c1bb115d36660378f809a3b366c66481171851000e7818003040932ae30f90a6988b181c296864a97df06440cd80d497a304a47ed4b838d9e02dc25b400d801a3b3a57dc00d286126560068f1493230034973498b801a4f7a4c3c00d25a525de0068de292db003497941a5801a06924a0c00d21491bb600686ec926b003496e492d801a43b2489c00d25c52436006925c920f00345f74901801a2f42477c00d24d5238e0068f6091bb00347b1466f801a19ba010c00d0041022602981c10111)) (q (ReplayFast.packedGroup 6 0x190c058c1110a6d02be22a941880ef2e843bf405fa86e09e43db404ba06e36ca013c04b1b5a3a9c013804b1b5a012402f8d9b170a36ca02fc04b1b5a13c47c18cc8809f223c6ae404b804e15846dd804b0e663692025c559004d00cea088d0a804f009c0198d7100ee3bcc6d640339aba01dc6d680330d2205546c740338066452469a4033804e017c6a38d5d009630a403b8dad009e223c6db8033091a055a019c05f1a8e009c0258c2900ee36b413e80331942137c6d9404f80ee36b413e8cf5004e01d40388d8f1a161184457877f1f0e02ba025c03f092a079c86640338066013c6dd40339aba017c6a3802700ee36b467a86770f6a1e44019804b089a11846c7882d20c2221493d8d0a806733d433b87b90f0208b402f8d471aba00cc61488af000236f468581b907fa422a02fc22f229234d403b8dad04e2017c0198c2900aa357467a804f1b7619dc3da87b90f7a1e0412c86c50542044477d404f8aae009a019ccf50066009c6ae803f092a155c84d81e7100202a432c893f1b763324685804f194219dc058876280bf452469a80271aba01dc6d6805f009730a401f804a80bf01dc6d6827104a2009c6ae805508c211cc6c78d9b00be001c002928501861ed43de82590542446c15140c39e0a009a057c6770aae36ea02fc76f1b65012e22681e70152505c0348d9b08b2363a013c0771b5a36940618d71009601dc6d68d5d015e363c0618d7102aa369402f8c2919ea009c5e3867304fa06346a3805509d61f8c3bf877d02f63e1c3de81eb0486096c177832907260ff46de418d80ee36b402f8c2904fa35740578d8f018635c467a8da5038e11d4416807503d6223c5208db708f2055e3798d9a82ab1a4c3478d471b6e01d444740c380ee38ac6d640af9b4a01dc6d68d3d00ee36b467a8da500be30a46ae80af009734d4025824d092502be1af80570d2210d40e38475004e2f1c339827d011e1dfc3be8dbd1f0e3ecc1fe8243251e20fc1778d010fc6351c1a1839080bf36946ae80771b5a33d401f84071a6a3c843548d8f0d221ce46b88dbd09220ff4405880d10221e343ca87c502ae017c68581db21160e5c6a3832904e240aa02fc033045a050c02f81bf0ae606348488329015e0e5c1c880a105de0554061820101b632820abcda5080e34d479086a91b1e357403b8dad0e7235c4248880d0f2a202c3c68dbd07fa33d4019803f222e342c68085a70286017c0df818d16da2c4c0ab827106c1124603b8dad0d2200fc6ae883f1a16445c885849102563e2e6cd8b9f89e23322461cf711a8d1aa66ae803f08fe2e7c6cd8069014e230c09586a9199213cc6db4f21807e357403b8dad089a11742378d8f1b362e7e0348137014d101e03b8dad1b4a34f420384938e6636ea247c479064d01de2498f8b199219fc03b8c29173e125c7d68f9080ef3e2c03b8cc90cfe3c842478fad1ff63e466db84f91b1d3c866648d9b09e23c8203bcf8b199201dc68580731b1e3e4433f848f1f5a13e46db407799ea36940e38f8b00f205ec0f580791b4a452469a8fcb1a8e01dc13786a308fa29047fe84711b353f2e66486a500ea3ff47d5cd8f1f2313c46cd4f8b9d4e35747c18d9b1b66123c0978f8a9f0735742778db7057a3cd66998db29e433e0c6c74f058aae33d433b8dba9df741bc6de4ef38aae1cd46dd4ea79ff6363a5cdc7b9100a4532030c69d00c22e843df880b04b62e6c7e94e2b8e7236926f8c12b1bc31ce46de8d49a1d235c269ec7391ae132d63a88035194232ae6fe8cf48f7702dc26487ba97cf07e4312853d09ba42b25e9c37d0e1a45e478f4b83844608842f08de096cf13442628fc89317002400281b292cf4f2c3a4495f87920fb465a887892a314e486f49138c4a244a491c3cb237d1bfe22f86fe923709fca0a491588ca4cb2156c3af0559244e0cf90168c8b1814322485b8076216a487c5bd1955148e1e885228a3b181428e49098762244a269c06f09a5240e2678b8291f7121484b4215879608523f2d37525b10d861b087e491ef4aec5b348f5877e262a2cfc6290b3d23ae8108fcb21b9234697d9248919715042b248bf9a7a18ba44cc2eb03223f8244ac36723ed224e11c823b12c9213e0c38d0c8fab1bac71547098cd2198c7c846e997961dea373cf211a8d194670f89368b5f109c84e43e78c421d6a192c5fd1d650c760ed81e70b490c3e35d86f684af0ff46a44197871a065a00ec31d0b7a0f9c18e802f061e0074789825707060db44684257846e08ec12b83a7064900761f3831d0cb6002c00e866d0b5d0c963908354861f0f9c18e865b0016007433685af063a0c3c38a861f0c0a14f465594291df63eac28e430f87ce0c7432d800b003a19b42d7802f063a19441e18325061e2f243bd465186be0fac97187f30e0e1e7c8e68f028b6f1c1c8e6432587ce0c74017865b0016007433683250b5f1c4c0bc8eca864b0d7c11d82350e420c3c84f892307d64b8c3f987070f3e5114192430f861e0c44765431d863a0f9e0178f130c060db41c083e712760f1c43c43e78c060f9c30188790eee0f2444e91ab11510f9e8c6891b063f0f2443c431d805e180c18e831f10f21ddc1e38895231a232a1a9c2890dd61f54787431f805e0c741c183e5063e0fc43f9879f040a0b74331865b046e002c00982350d82028c61791bb1141) (ReplayFast.packedGroup 6 0xdc25394190e6a08b467a40019aba00d46d68155004e36040308c29006a36b4000804f0f7d000601b84811b4a00d46d6806d00c230a43998dbb1aba0144664812f00de01dc03d8ca1000206e40e581c3038e35c46858cf500b60c5c4168d47174a096c15083290212042c7c98007043e165c8478ff480f735740308c29006a36b480d9043283a351a03bc0271b020184614803500ee36b2028c0370902369401a8dad004e36040308c29207a0184614806d006a36b40138d8100a23f3467a87331b76357440387832112450465081cb038601046b88d0b1b7a093441683fd1a6a19ac6a34077809e1dfa029c0531eb6164468540619aba36cc01b80351b5a01846cd849b026e37846d24061a4fa34d403b8db72176351c01a8dad004e3604036803710ea36ec3998b8d1b4a33d42448d8f09e20184664812b20464aaa03bc0351b5a00dc3798d9b093612146d28d8f1be213e4664406d806a1aec6d64043806a36b434988c2806f00d46d680271b0200dc6148043009f3d3c81e4043806e30a401a8dad17921efc6ae804304fe09dc13e8d711a8e34d47b88d8f00da36dc027804b001e00148ed912322860cda036cbc909f213bc6648d9b056e04bc036909304d1010e6ae87bf0efe00dc61480271b0200d46d68671008636945cc87330e72363c6dd8d711b7a05541fe805b228222f40dc81c319ea342c18b882d0726351c194825a80b701540298d47105a342a021c77f004e360401b8c29005636f402181b9011e015402980571a8e342c31f8d8e809700d46d682a105722e946a340438efe009c6c08037185200ac01a8dad0d6a010c6c7804b1b6e1bcc6cd86430b9e1644685805301620232025c0271b0200dc614802b006a36b48ac8cc900a250e404680c31b35010e405877f004e360401b8c290056015c947808d0ade14642e786431b3500de6ae80351b5a00dc6a390bb0086369439c8d711b7a0ff43b086210eba01fc19e92a4808700dc6a3805b1a6a019c83b8cf5008601dc6b840438096010c6c7405ba24200d46d690bb026e055c6db404b806e230a021d025213604dc7c54037806e34d493e8db2806f36cc01a8dad04e2357401b8d8f00d2012c0218da50e7235c46de83fd16123bf41f84043806a36b41388d5d006e363c0348043009636ec3df825120ee33d403b8d712136332402d8875023101de01a8dad004e36045cd8fa68097009c6c080351b5a1ccc5c68da520ee33d2021c0271742360201bcd5d004e360401a8dad04e200dc6cd813717421efc7ce900e806f357401a8dad04e214644ec812b173d00d601a8c291aba010c67a803b006e078442c8cc90096412ca0b80691f55012e6ae80351852010c67a803b006e078442c8cc9093a122c7d54037808633d401b8d3520e200d4614804b1a8e009c6c08d7104da01ec6d280770916363c5c780611a1501de01b8d350096351c6b8826d008633d48388035185215b403b407b806e34d40258d471ae209b401a8c29008633d401d9071093e403403bd12d1a15010e0258d47006e34d483880271b02010c6b8826d2225010e0258d47006e34d46ae9071006a30a40138d81008636948a687ff1f661b1c24e848b1b36363c2788fd3199215bc68084ef00c604ac0ed8db7221642ac9ea81af057a001c19f821f257d010e01a906d185100de01a8c29006e4a6c6cd4037a26a1a7c6db80351852418c2778d8e806b009c6c0803508d6119c0218da4806b00d46948db2806b36cc03b85ad006a35c40258d47004e00dc1378d3522764f6c8b5403780ee00d46b8804b1a8e01540138d81006e34d489d8cf5117a19d46dd831522d500de0258d471b6e1a5c03b80351ae201540138d8100562f2433c8d5d117a33d401b8d9b00f632845cb8cc9090641240978d8f1012342c0eb806b05ae0b7415082bb07ee09641dc87c3203e203ca01407b808244a409a84d905ae2f441e9910f01b900de03b804b1a8e01540138d810cf222f467a8d5d0d2e00ac3a8912b194233240938037255a0b5a03bcda51aba00d46b886c71b7a0ff47dd4043a24e366a01ac04b1a8e01540138d81005609cc01a80430f7e1f0c7a78781209e023c6d281c5011100d601a8d35004e360422684551b1e1a8c03e40438096351c1398055004e360401580430ffe201c7d98783209e023c0468da503720704088807b1a16401c6c78fd30ade3fba021c0351a6a009c6c080771b1e02bc685900700e636947c28f591b3636ec8b5831b19ea43e402184bb194102be0258d4704e60154195911f04aa1a5c1508f351b6d01de0258d4704e6009c6c0802b00ee20443c1904f015e3694044ccf50ab640c46dd407b806a34d40258d4704e6015403c8d1d023212648ab40778096351c139902b0652403c15088471a163f4c2b78db31a660a8c939807a806b009c6c0808900ee00d208ccd471b6e0a8c8974037804e360401b84b90096351c6ae805500561d446508db3008241ac08c8db72256332201ac04b1a8e01540138d81011200d467a827306be00ac03c904f286e023c0468da51a1606e408890071b1e06346cd8d1d196a48a45d0856f10163f4a0c6c0271b0212640c69137045b156c6dd418d8f72201488180368113012c6a38273004e3604015844d08aa11ac2338d8f1b4a366c35190071a163b846dd91370f721e046de80890187))) (q (q (ReplayFast.packedGroup 6 0x120c2e38621092250a429784eb091912662ff91ec8923181c7b3448d83ee104c208883b0fe2220493c87370e8d120e241848d0c3a124424c863f8c0a15b62e38fe2893307dc294852f093213ae2ff8f0b1165126620984110fd6222c3a38ef90e0e47fc4c990ed12b912460fb8413081e104430e84990a0e14a429784d912fa22b42ff849089b33d5c24dc49b0c0617fc485449b83ee104c208883d0eea103c208921709f512663029073200a25fa24ac75f230d124e30e849181d245b441e448d890623842e3840d081e361c6bc84792009120e30d81f70826103c20884830ed220bc2be81f70822104c3f5888b0ed21fcc24683eb87921d1c39583ea891b171c30291ff0919120e2fb8482891b18847ff86490ebe25f2241c5c7081a103c31086471b0e11e46bc44818a523f92210c413081e06042bf44178c4e470a0e9c08106f2074a203c3bb1fa10f9e2e3864886c3393464882731bf10d3e20884130ed10d2630593091dbe053c445935f21850cfe1b6837106ce294219ec21f21ce02fa195c159043d0c6e31181550449051e0fc81470be90c564c59116857744645a7425b9f42096a15bc28f017d0a8e1d788d884d32edc444425ba4e61d540d8402b8d061b3c030400b801600aa12ac00b11d509460058dfc849b002c7e7424b80163a22121c00b17dd08ee0058fae8473002c81f423780163c9a11ac00b22a108be0058fc0845b002c7d4421f8016105a06ac00b01a90036005800c8397002c57d41c1801626520d2c00b1321065e00588f4831b002c4bb4157801625b20aac00b034904660058940820f002c37640c3801624d2058c00b1219028e0058906811f002c477408d8016238a044c00b11b901de005885280c3002c337402180160082028c05d205d010e3b08e28806f182491d400b801619a432d86dd1aad00be09590dc803b00746fa826f1915007613e8271188d002e334865b003a00dc00586dd00ed002e00e86690cc600bc00582d30de2196c49d86eb0dba3a8a01bc01d0cd2198c017800b05a61bc432d813702561b747458ea309e6339200ec6690016196c1fd83f50dba014200cd0351c09004e35d8df5191609bc6ec400b801624f4334865b0dba198c32d8237046a351469882710d8236a2005c08f011a002c46283c9006e0224472400b811a023c334865b0146007436e804307920fb43f88ebf0e0a002c11c80130032187470f8e23043205ec05883e1130e0e6403040b1846e08ec4a3894b07ba4ada051c0b1079202bc051894d07da3b0432840b1815e24da051c61d079208dc11d83e112860dfca2a90f7133605ec0bf92b712e102360469457005d023633486630de2038c32d86dd0ec218a40fd802f0cd2006400e808d21b9023e051808f014619a432d8237047208d405789370c3a0f241f687f10fee3afc43386510436253407283e105a2250c36e86e51a8a481c69840af8c2a452a051c02f003a182492485c9026a3f8a047c02f0ec21c22046c12f024e42bc79c855920fe501425b4043805e00741c180430182035c45b892e80873ce40a781752542010c48f4089803a3c6c00e88cd192a0ddc78f807d80a601ee91f88b680ef08dc11a8dfb1bbe09bc649406d849630ec6e482771bb9018632d866d0e2601b403088c5123e4a841ba8e5080db23544aa837d0e1a3942030c23704760f244af8df310f205ec3f887f30ba23f8475f8ec50e8a32549508e232579016e293869880af0f841f34055910e22343ef877923f9014e1bb80439e021d141cd91a0805f0b740098019005e3634017804307f64ea2017c043001600641de80db07f60fdc0178d731946041c8dd40438cb619a436e83d700a100be021802f11560fcc1fb83fd0dd100be021835f005e0f141e383c91152228c44e90dd204618a415e834700fd00be1f487f91056014c017801d0c063acc45c40539e363c04452404f8ec236d2021c2dd0cc6196c11b866d046a010c1fd804f1142224c360871324ba2e8c5fa405197821dea027c3fb114208dc0058013046a224c0cb80a316f9010e021804b87764662021c8a1114a198c32d86c10d760dec72640378bf621e201ac53d0b7a1692019c5e7077100ae4718f68804f41846f74025869e0d241dc4001804e360401a8dad00021134229846508da363c6cd8c29004a35747b8941b0dcd009601a8dad004e3604000846d185211946cd84531b1e009469a941b1ab900960128d71000211340138d81006a36b42328d9b08a6363c021846d185201a42348da51aba3dc409b8d4720ca33d47d387b50f7a447c0194025806a36b40138d81000211b461484651b3611a46d2844d03ce505c6ae4001804e360401a8dad00c230a401580010efe3d3c21084b90dc236ca000c035004e018401b8001095612946cd8d81185200ac0368dad28723324037802500aa351c3588052804b00d401b802700c2000425284ab1852012c6b88d811b5a246c6858591005601b46cd94391992023c01281b9038a32849148caa809701846148035006e009c00084a51aba016c6cd8dad0de636dc6de83fd009e1df43de804b05a9013e01a8037004e018400084a51b3635746c08c29005601b404680251a3a328403790fc800335740138d8100c230a4015806d0002363c02b8077011a04446de8d4900c230a40008d8f00da009c03b80351b5a) (ReplayFast.packedGroup 6 0x1a442be849311fe188424a897f090625e492085c912ae50a428385b1097a3c7c762881489271a442be849512fe120c4bc8413081e104430c8493115a144428988d70b661cd4494902321ba05ec0728ba68a2715f434886210b9250a4296867912f9124e0fa86910afa120c4bc85130ea224a430184928ea31a44241857d12f2144c24a897f0c32104c2078411204643740bd80e509fa209c7a485b10afd1cd624a86910afa25fc30d848312f216cc21087eb106515f63768605092a104c20784110c4232f47b1875f0dca1c5432586490a0e16b439a81f70c3a15f427d8911104a180c3b44735997a1b9424a84830e6a26244998e4301ca202239ac5071ec61c5465e86e50afb104c20784110c3213ec92d857c8dd3104c20786e88ddb1d7c758860920e618dc30490cb22d207e465e87bb20fd1ad62ff86728d5314b47ea44958b7a125234cc60720e512f6206840f0d31124e209840f0822124a24ac691092a1aa425e89288d531a4424184950d5112f624a8691090625e42068413082207dc35a85f70c0e25f428d84bd103a1b9e30e883a8d6b1254348848312f2187c32385070d721ad42dc88d7122625a41e6867912fa14b424d88ac8d8b12c403046b5881a103c37346a992f2187c35c83e30b3e49fc40685b911ad19ce209840f0ce51a4637686c50d221aa435a83f10fe61fd476287730e6a237c2dc8f1b12ba1c3499d47358d8a1a4435a92411e3e2572376c6c50d221ad41c1837711be49044ae46c58d221ad43628df328120fc4498896f070646ac46f46c58d221ad436288b30d52149435c890b081a103c3f987f7103211dc2d885b713251b1634886a90d6a1b1449890dd231a03944a4840f08221ae428886eb1d52208427f46c58d221ad43ff890a8d23188435486070dda16b42d886470a0e14b43c186c50e6a22d444d927f0c061a4444f47358c42181c37685ad0c8e14b43c187350d5216c43bd85070d8a244c3a8876f0fe650223a8c5b70ea223b239ac6210d521ae4241840d081e0f8c2cf8d751b1210bc40546c58d5216e42d684830e6a230444b87510b6e1b143f992652812234a3c1c6210c0e1bb42d686470a0e1aa42dc86b91e361e0c4678f291e3d1e0e31086070dda16b4323852d0d5216c484087830f7f0f8c0e088d08f071efc3bdc9330ef622d2376c62110021bb43fc87828ddb20043e286210dda1f8c1c183771e36172446746ed8ff21bb2400c6a90d72188424183e30b3e2002406c40d081e39dc72c867f1017373435f4809881e1044288879109fe208c409459fa1ba45642cf48058a5a4012400c40d081e361c6ba8d891b9a3f123e2c6a90d7218843e287f911da1e0c0fa86030b7a24cc20984110f22186441d88128ddb16f437687ff8c061a423c1c6a90c0e120c323852d0f061b1644f86c5118d1fe635486b90c0e103c2e486471b0e15746cf47e387921aa435c86070c42103420787e30e1a1fe439f871524f21fdc40c886708ee149437b86e50eba0e9c5e68ead02ea229a3fcc6a910ee1fae40c87908fc71ae43a0924310f51f1678d89211e3e0ddc8bd47bf97ce49223dec0f7011248f2354c4830d6a261435489050c421ed42e48f1b12b63bc44a246a989061ad44c287b70d521fcc24185c917c2236a354c4830d6a2614354892b0c461ed40fa85bd1312180c30c834e8f7317243da46a989061ee435485c911b51ee624186b5130a1ede31087b58c0e508432345b79d8a1e7c78185b71dbd1e46206840f0d72144423b40358c3e00d23c1c3c9081a103c35c851108ee457c40d477f811a008421885648efb186c204c187227210242bf477b8a261d423b7c75112491b160dc86c48ec7110c7c08653000a10ca3aac4330a391b162dc86c48ea30f2424d47358b6216e447047338b461c2635683268d8b0444206840f0106308c6bc86c51b0d126e074849a8ddb244434f88c08dd30d3c8a346e79af2367c7fd8d868d8b00fc03480a48d6b142c33cc40d082219e2354c5ad09061a7c2de89888d3f186c21084090e091a6635c84768d2f0f8c11b46938a1613ea348c3c903ee104c208861d0fd61fe41f6463f8a1618fa241c62124d6120a31fc6eb19f5120e31f85290a0e10342088483116619e62ff91ea890718fc294867909061ddc485468f86ee4f2a241c4830c7e14a433c83e30c46141c206840f0c12437481180e50dc24b3475e83bf0dca25743ae870d08963a0c1d68e5c8d07094475644838c7e14a4241889f126219e62ff86748cef10b49344675881a104429091ea8693109c1a4870727f650ec7d14673869e20bc2bf4671a3fe222440f84c28ca314bc31186e28937103c208861d1eee086a241c6710a5e14a428384830b8e1944459861d01d23b0c4be8eb10935194633885070c3a1942338c4830b8e19322efc1f7082610442ef87b3043119be30e80e9188519b60ba8eca8cd70e0c93c466383ee104c208861b0b6a1da441784208907187424144998c12191a241c4830cc618fc0fb8413082214a429784991165198e3af86210b8e124431f85070cc603a432d46698bfe21e2331c65112f9196e1e4821b1d7e0e0c85144d98c0e489a241c4830b8e120426c46598c0e3f8a26cc4d90a5e18fa26cc61d09b2142c28c88b289b319444be84d911bd19460fb84eb881a104c20885ff1076207425e44838c3a)) (q (ReplayFast.packedGroup 6 0xdc40de85b9131e245c3068981081a072c97e8707097d103624180af11ce125449c897306e205fc0de85b9131e189448b81f90c1a14f42fa85ad081a103c0ba83930856022421f8d628857189400784b51ed2405468c842b047512560578483037a239c2dc898f0c4a245c0fc860d0a7a17d425e8495000e02ec11744bf8c5a3c3225ec6251f49059e24180af122e06f42d681670979126e06880d90041125630681a7011e022433b4417a17e105c03780bb0186042212ac3e304a9108692480c10f750e7e106924907520e9c06980cd0f05065691e80d70c1e42040ac819482cf059c7b2921f043e067404a81ea845f189c29e860d03f2088c6f19085011d072e306853d045d06f61cf81bd03950e8e241835f06da0ddc1c1897312c6433c47342298c4a14f41f1808f24e608a43f685ab0b7e4562117c5bf0acd072e24181cb133a08bc4bf83a30e6a24ca117c483133a0e8c11784bf084108be241899d0c563c6c4b041cb89360e8c24d81cb045e12542fd840d0822408c86e84c3018202cc04780d90ce222ca261d05d0c4a0f8c9ba90dd0a7a423c0444495a046069c0d190dd043e03dc348422f8bf6227c1178929092a24c425fc6151cb512565f288c70c2a0e0c25f422f913e481449884950cf1072e24d81cb045e149c2618f1b1241130e2fd8ef92726222a117c5fb045e3be4445882b10a108be1f18625045e17ec31281f912ae14f40ba82110182185428b876f109625f476292ff275d072e312849b0c56072c1af836d0706130c39083dd0a2a44cc4908ee5119d14560d4819f118d130e78d8952839718540e5449b8906126c4c085150c5a147c49c869f1176008c4b1870d06ee0fc424187f50ee6130c39e45158906145449c851f8906126c4c083c909063c6c78089628a2b120c24d853d0c4a145445d9023034e068c86e821f211e1a4228ac4831302008c4b18eb509871c54983449b87ae1894241840f082208bc49c84c30ba218b490288bb0a3203a424d8ba909fa0f340bd882712e6205c3908791202a16fc4c744c3890618941eb822f127207dc20984111e36258c77c86e7110108be1de822e8843264c499869f116910262a281a302be431a1cfc51f0906245c1cf88ed0c2e10821d1c6170ed10e7e1cf84830a2a245a1cfc483122e18cc424882321ba039420784110c2a13f20dec4830826103c0de84c3122e184c20488ed0c52408c772817b11fa15fc3178837073e0e8c3f38717066a0dbc47944098986102447f83d703ee15f424189170c2606f420984110c5e05ec0c388fd07161ba441d8715110244cc77c88f88c5f130c2be8483122e184c33944098986120c48b86130e56102447e857d07ba0f24209840f1b8218bc25f817b10920d7c41493810e2a19d2395c4c311da120c26189170c26104c2078411204643740bd80e50afe20cc3ba851509f919d6899837711f115f6261851f890617ec48b44c3837a15f42618f570cea184c28f8e5b1165147e309862d0e5625f428f91ae8e57184c209840f25a612fc424884b10523b149c0872b1f6919d63168483117619d44cb47bb881a104433844c38afa06f4106924907520e9c06980cd0f06130c316c4830bf617fc4cb44c38182120c2068413082218b44cb893903ee186c41d881d098518b630984210c591ece0c8819b043d1e0e82686b5023208823bdc6b5170518b606080d3019a141420684110ce224c22bec1bd17ca18b20cac20f074e1ad41108de3032a15f408c46b581f603dc010462d837a1ad4309862d0ed307dc3b4462d9eae1ad4309862d0ef624a2316d0810c5a49223bdc5fb0826104487a839f1a811026209840f08111da620884130bf643d235ac48311761ad449c84831eae3b544c04751a6460fb235ad0810c521efa316c0d10a0b046481141bd837a120c47385fb0a0918ae1bb862a8a0b120c473840f0826141438a93811e92213430985150c5914162b7876911a61ad40bd81b107c6141235ac48311ce184c209840f0ea215fc0c386b48ed3120c473861307ba14142498421118d1d462098411105e1da40fb86b5a046231a282c48311ce184c209840f082215fc339883303ee1dd4463862924e63b3437280e50a090cf62fc83db0c1a088476681a10bd6087c19e86908bf303ec92b4421882610440fb90f4837b1ad40c081bd092623b20e5c5fb097d06f635a81810842184c0e585f9081a104c20885fb21ea12fc5d88bb9037a15645ce45f982f6408c49444bf8826104445f839f21e9074e1da80be83970ef47eb81810c26103420881cb240a124c498860d0bf23d140608495097d072e0a7817b03020f9430981cb2192227c3068f1b1e8a2484060876f03a61d4431941d3909a1e640e9891c8edf103420885f90a3e12fe31791fb097d072e0e5806f081a103c6ba85591b0d1d464988929240a149c44f47358c52142235ac421081e104c309857f1e922134969469f8a264372210c483122e1cd449c81f70d3e186c0c08421130220dc3d986b5263e22ea35ac3bd09062f3435a89968e6b120c3148f1b12c614244c08375204605ec209840f07e2259c3f885d127751a46044905c8afb17ac19e451381f61ef2284c3bd07aa08ba25ec0231175125624185091271124e0bd902289071a44241857d12f212544bf84bd11ae16cc24988ff1e36255c35c8bd2897b) (ReplayFast.packedGroup 6 0x18aa339c16723fe3c7c5a84671836623dc0a28f388bf74a0c5404509829a0082240c50907921204577450987da1fc43f98ebf1d8a47fc28445878c3a145a28ac3c90a2914269418aee890347fc0b3c3832795052e2fd8197064a016c0a5850902ce1d44566416787ca0b64192810b02ce14a4075851919a5052e2fd832500b6161c3bb8a9307c6188c0fd90dd20464afc97d80bb211e43147ff907f0a9e052c2cf85a90f69059e00c86eb0901000e0b380028cc7059c3b6463382ce2102317c1670ed518b60b387648c573fc455a45fb832e0f942a2c6e105b2355a284c3c9078e2b320cbc05b064a065c53386ed0a11125678f8544832f065c24a85fa8c2f14a434c461595d616e435c873e89032b3457580eb0901125619287770929184e302864a892b016c1928613092a2a040748519197a1b9475e4495892a016a240c5250901125672180e50929184e55a83250dc2037c43545fb832e2aac02d832526ca2dc43108fff16da020c29285b90c2617ec9a14613815630822fdc6430156308a240c0830d724d620cbc05b0dda0c9402d819715ce184c2e3832500b6065c57385fb0902184a250c4a10d5a4272309c51916da020c35c86fd0f164b822fec67b101517ee19285df96e247fc290888910ce4714586422d8c8635e20cbc05b0bbe0c941168519214a188c3048f610202065c5a380e51d7a14343728b7124e61c542fd870d1e3e221c3b98fff0e7a16e45b645fb845a0dc41be8b5b168e0efc02045df80b608b42d5cb2d0b0f4dfc192457d8c06468a02dc0af00b605d419245459e36295a293ca5706e6290a284c777144513ae058927280b713ac192805b14e218a429385091571149e011911116a9016e192861500b5147e21385cf27cd145e1b592c08a2b0f1456f44eb864a13ac287c02316aa41e458c44eb864a13ac1928a350a4e143a275c61700b5130e918826300e2432203ecf1f0e1a01f2020c60922ca3ab40208410897f0efc8b28609175605c420892cd11ee42e2208c3db063602cc7b943758c3a1bac07a8e1f1eea45da192c325139e12fc50384c3082226bc1ba85d109d512fe19289cf0986390c11680e5097e2702261c3750c2a28521bac325139e452c50a8623098627041168609140e0f8c20890dd26ea26bc28a8101032e27d41ba89448a2b0c944e7822d140e27a470287f31d8a3c6c78f89f48987130c50386032296285419289cf082226bc275c38312cd130e8a58a15064a273c72180e5097f47a450884958c0e32f483986e50a0e3af20a4c149092912f61cc8358892b01c40d94325892a281c1e483251e023c6c4fa4495864a1bb450a861722950c964e08325140e124e301831e891b18843af8bf2864b27048f48a111e1e222c98b8eb901823c0c0a78325142a32f43728cc70a2243c450643259e1e222c41583248907042c665442b86963492210c1612585104620889e90c523b944ff836d0b923ee43f987f71d8a219c8ff8a110f6a1ae42888ea88823070420886291dca2a244ff44138a7e4952208c6030bfe27048408a1086631f843e983c50661103e1e28ef68663094c198434f8d723aa2114c6ad081d06ae11d822882cf059c0d585fd03ea18541a79422881f3d6c22583eb80de42fa1d1c1870c3643da0dec54325ad06ae0b38483035626040de899d07463c4a0dec1bd090624e430e81670c06104420981f5107622043f8848303562604246927907d60e8c374899c881b1bac1e7922c8357059c30184830356267420688e70cc624e40dec619092606f2206c48303562674207840d12e5103e24181ab133a4bdc49c84110826059c0fa86030c3620ec3ce8483081e493c45d440f8716059c30181f50906104c208883b110206f40bd840f0e2a1ba42d685b103de02844c7440f82ce180c24184191df2258a0dec1670c06104420981f5107622040de86730e521d1a206c717081a24e430d818703791036811817b0c3206f60b3860303ea104c20784110b0d06ae24181ab11ce244c4b98ed712720f342e081670c0607d420984110c3a20ec2ef879d110205ec7818ef9029e258c1c681ec8357120c0b3860303ea104c20881ab0e1a258c01188bb081a2204411883b0c4a059c241840f082218740de440d9e1e059a0d5c1672606120c31281670c06103c20891a312c6008c45d87471102208c0d581bd9272138486e894f01ca1bac27f85070a22142c4c789970b7e0d220d5c1670c061d1c4408411082607d43734167815e120c48b81bd02ce26742da88e70356265c31684208357120c0578917037a059c4ce85b511ce3d5c5f288bb02eb1d8419d4167890602bc48b860d03f206f42d6853d0c4a17d40ba9001215a1a240b387131fce197c92985a1033a3dfc24180af122e05d48008f5713020e8c48989730e0e05a430692fd097d05d605784830c4a245c0fc860d0a7a17d40de85ad092a24e40ba872124a605ec30e81ab13020f241d190f68357120c0578495127206f42d6853d02ea1c8430e8625122e07e430685f524a606ac0fb842b011212cc4cb850b09d505d624180af092a24e40fb81bd11ce16e44c78625122e07e4306853d0bea16b44b983cd02fe0dc420683bd07ae10ac0a7817512c60b8438683050fb61f843f49185050e1c541dc92530b4210fc7b5442b815e120c9078916881b02bc24188e712e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22243e78867077a355c42c89b10a42214a42cc3fd1ad60b4c5268a45262641e435d937704da29646d482e51a8a49d48164853a38a2912427c041107f1b843af8db48bf306c442740418bf2010453791ff111a1de47028a4d02ea26c46f99457146d01062fc804110a620fc1ee8859146646345248f731c0a0f1c07288758dd621ae3f887d31fd921661e4887910b2180c51040038286000a41fca5f078a21e41f686030fe62884762883e90a717e4020814b10a647fc44687791c0a4c6c51c4853a31a47fc44685458ef24c6c513404180821512417c17b0e4200d2020c82f10a60f744d686210dc21ddc51088591466010485282251aae0efc9d28a5500fe0ddc1a38d6a90b30f246f98f010fe629543e684a090a720bc4d68a5f078a0fb43f98ec50eee288441fcf1b1e3e2952417c14b105e47fc4458eb90bfe3fc44d08ce912ce267c1bb8041077e2692417d1ff111a1de47f8883e8bf329948ff888910ce142c4174171a04617e486e81a1043e05c435a48518dc2368219ec33f072633fa051c5f9067a03dc051869101120ea4069821f02aa474a426c38721e5074604081d090970df44f7482d851e20b2180c23f05360e8418044198832148c03881ae9093060c38b8580908f14f43a14841847e0a6a41fd409134d20f61e28668906f1b9440847a39dde0e743d14833847e373a417d1c5147d20b61ec8fd09057032c4d9482181f203f40104415807202a21bcc41506f23fda40ec3bd27fa3f6410f481b87960d4a40cc17f06e23c523d1cce901961e8a355c0c127f9130626084b68b4f1aac97c42458e2205dc12244c18dae0ee2202c405025e2e42198c36906610e8e1e683a2880f17fc260431583b60c521edc5a71ea90c6e1e8840680bf0f6c18d40298052017a3bdc3c921ed189e1b892dc896b189c29e822f211e03ec0948690845f1834313822f01a6378a204c627081212d406980cd0d6a023c11144b58c4e10240b8877b011e1ad425a4171877e05c410444b59d9a0ec43a08de2852712d414948158e4e3a4a201c3d10805169e89283450686169a409c5e1203120463129340901f12a4251867f1f85203669f93d11ac9202633f903890030f5476b9265072a0ffa052c53d250202943ffc06500d2470a240c561094d0d86693836104ea4d821b0cd2f04da350a0e4c3610902318c13b8dec836b06d46038c1b0392308a3a5c5e10bd613a2181c3030e951fe623a846918cd1f6e3ed8dae8fdb03a40758ac88fd70f141e389e08fcf058c96147518e221d423f1c53d0b4201cc80a47db88a63642399c5a50b42067484a4199a1ba0664313873320051f1621684a68f7f00fc80847bd807e01240f547bb87924e9a3d4d39113511e461c193208f171b4c3c1c0bb096d0cfe3c5833f0f051e2e19f838306ee293a3c1ca5b06fa2cf23bac37116011dbe3b790ac875b178c88e41cba4d20eb40e5476fa3ba40023b6c2e506b9120624083608ed7157c2714769a49a24549468e568ecb38cc63184551c711d4621793f48e83179405f46e7833a1b9a395c19d0b4601a40f547138c4e0f7c76682250346030a374d1db24721092373c19300411b7e03780208d33131c29a468f8a52149e21385c70945143e1c1852682930524163448d8c5e1f0a210c54108410d3e16882910dbd07363758fec80b70d3c287805b091a073233cc657216519de303863b0be919d632184e483cb01940db41cd83ca080419280df0dc208040e68c9e8c57173424841e58a1e016c1a783250bbe18ac0f28a810c0e32f483986e50a0e03a475e462b864a18ac2868ab48c57143c1a781e500b5177e3af8bf6891b181c246434f8a1e016c1a783250bbe19d43bb862b248219dc1e48ad700fb0ddc03e467787da1fc47808ebf25062b5a33ac6750eee2aaa33ac62124822d1c2868b711e3e222443385190dfa1ae45b685cd0f69177e2ef8777038246ac310867521022a8c28c83c506da0fa43fb87f510ce1dcc2e4843102da1ed42b486b90e0e1bec998873a8ceb46ac2868ab516ca49041e28f0116a1177e0e086210a32177c55586030b924d945b887b50d7210c40b685690e0e3cc22efd0810bbd18ae76a8a808b571724a144495874e4bea1a7c4950a1e016c2d583250c4218ac3bb8a931c0a1fdc43385c90f6a14641a7449580b6143c310832505b2083492483a725f6042c24a8cb68ce710a42724615a10207022fdc7d11e1d143e19280af0a1d14563d48e1e897f1aec1bd8740892b03a40758acc890309fc62541cf885201320e6c0c9018a2ad20cbc0ab1859016e02d8197064a1ddc5118f1b14ae1a3c24a414b879219a202dc4810296065c192805b039a2f843f887f31d7e1e7c0e790e315020f242fd41cf97c21fc475f87f31d8a1f341f081cf09423c7c9938ad6894307e41df821105ca3caa0e7cbe10fe63b143a287070fea1dcc3fb88670fe23afc310851507064704372807f0e2a4b4496386dd2506185429485c721fd073602d84810296065c3118325039a2f843f987f70f3e219c87185190dfa1be435986e500ae01fc35c81f31562109c2e384a0839b0c9431186071086408c0bd84bf0342126c79c814f07060fc43fa8799039e07342d680830f6912fe81188431e360f7c1f287e503660e0c1c98145218a240c6b54481832e016c1928481064a19cc25f862b8eee) (ReplayFast.packedGroup 6 0x454c16148df803a4fac7bc80e082d705ac04f81f08ddf1c0437748d5819e235246ec6bb14e5086e1c08f1280071e7c75f81f7043608c4001482d808a477212fc2e504be20b40ad48db80d64a62416c1ff10591bfe2ab86fe91b3077481148d7851e056a130c2610ed91f9e2a087e6819f0a3c07c84b3019e02fa46ac52b012e04fc0a080fd01a9215e1f0810705664b2218bcc3f062e4b12427cfc71c0d1bfe8a4855906451a56975884f10ae1bfc34a48d39efa420a467c45b1ced0c2e388830b12590a4614882cc85d3041c29f82e8919b262c81148c78e2a4862174c74d05d2041a0a4c3b5029106ae29e81fb0c161d0c25881aa918716fc96288b502c6008245fc073045122d629e8d6c82af055c10448439086268a201c3bb0805229e1b8889d9a1a33fc1fe8cfc9127000c10c487181362272437c6e9269d20268f489ba8ff30a2479f4203828204f403180a880b312a440484a28007016400182028d6f056c0f846338d6e18ca3bfc3870c4a1c842d3473d9e5e3c3a284c62907c64374295850908524ae425246f18cbe4c9236ac62907c6182c28f87e482c3028c289816104424d6c09d46c58246442461e42298452438493946a5a1ba18a41f1928901723abc93945158c520f8c820851524e519f6217856a8a3f17bc28f467386de479228fc60b0a3e15aa28acdcd20b50c8619087e4835710c421781aa8a1314ac07d86b501aa19ca0c6ceed243e034c066818c89c309947ed433987aa07ec19c834707f20ee405c927285e30f3c1784337a10248f45e681590752097c19b44bd8e1a1cf4437887110523b1490944bb879e47221fbc60b0efd0d362e08bc285e70ef41a5424f8136078428440319ff2093a00dc03105a6006c90282f3153a2c7c57f8f0f110222243e987cf10ce4c4c1a68ad921ba0394375920705510d36179803105a62c7c00d9205153a0c1628a8f0e85e700c4169801b240a0bcc86e80e520f22a3457c83531e1e0e6c1e58887160e1f7c97b8a450e1a054c1be8304868b145478342f3868a00c4169801b240a0bcc1a68ac3116a0f3c1a9434d8062006c902834505e60a24787823f234d0d1601882d320f22be21a0d03b0ca63d02179ca83151a0a2411f83cf053648d417942fb84ee3332018c031169241e458742b983224eb2018c2b928ae00c415c82fb0d3e006a17dcb1f078e2a7486e80e506a50ae6451803115b20f241f487f10fa6006c77b8a9d17ca296417988a7097a2c7c4af8721102205ec15c42f381ea0732018c02900610bc614482f305e20bec8aa4337804203e485a40319e020e741e48ac311524a7c018422f8a2608ba179d21505e60a56799829a84f713947cd842f0d8909e623188be84db0ea4868401d801200140db401b84da006c017902328ae1b8486e8279003a45ac7cf93f884f32c5c31f8af88493142c67d401d859e007497c8653049109b600d826d009d09d609790dc84db408c1f181fb07fa0fdc86e902701c602e41a640298c52138416a401b809e0b4c370801b0ff200a48848131025604dc13a826d1e860a543708ca51a56375425d907916a509d688490bb254a204414a8cb284db09e413a827b04da37d213acdd904ea371a13cce471ba609c46f54029809e09e48b5801b0dc20b4c9fc86a525f21b1c816844d0cfa00a213cc01b009e1b841698279003a09241238653000a099c167c8c304ff0b3c13a827f188d0b3e6fa8273191509e657f8b1715f217fc144870d227e030406593fd1519007600e82cf04f209ec64542cf98c209f4723401d9ba6376413f8c368037013c37082d3052a006c8b58d308037013c16983fd052a1fe41fb86e100364424095813719663e3c00e42958ff208fc5a9889315b100761ca80a1284a36a200dcbc107ae007416780130492091c3298655000e1bc414a834100350b3e1a2833700361b5472a401d97824d5c00e82cf0492091c32b8655000e00249e747f9962e2b0c1ba8af888c7118c3fc885288c7118c237847118d523160358f951725230e7238c6104ee37aa0e1ccef19ce070c60348c19902374422e8c72917f31a463f45e1809210ca014cd6b184e34246d880291a61095603981ae812f027404b8020844705dc12a4179800a05e20c6c1190bc617841128223075e03ec35a818d029922f601e81e8917703e493342eb85d605748e948b99bce48e471648b581ea2be2273c0d509cd22ce7fc9109027122be05085cb03e122b635d8e468d430e1c17292750d8240b43508522915716c48c94517878a145a454c23f1585229e56c945516a9093e12787d909d1139e27284e708622296259802091470ddc92842c187720b041ae45878d72144437e44bd8792161c5a042b9857212f221ec3890879228635d91c509e61bda44fc761112d227604a80209137142c8f3443d85ca10f2027c6e1009d225e31483e32735224e1ba8b1e8b4f0f747cb91330b4e1d720adc15b02d600821d1c6c71aa906f611d81bc84670db41d14231846208cc3f4488f877622161ca80ac908703ac0748a288e2717fc48c40898a7a16f4302862310864294080871301124cbc348487b8f1649ca2b3c6050acd083e9eb92a882bf0efc5d5815f043e083a42cc0b10eb91cb60008f251b461cb46d548539cc63a142358c80909f4bac42b8c64808301044278a6f273e1b848f48a2523fe)) (q (ReplayFast.packedGroup 6 0x247e0578a6c923b02bc522491b815e2c6248bc0af15fd24560578af8922302bc561490d815e2c1a485c0af161d241e0578aac920b02bc5594901815e2ada47fc0af153923c605789c291a302bc54648ab815e2c5a432c0af13b9214e0578b14908b02bc4d8482d815e2ce240bc0af152920560578b3a8fa302bc59747cb815e26323d9c0af16ed1e2e0578a0e8edf02bc5a74737815e2cd2393d24902d20bac2e480cd0f6621c40f5471da34a4b1c79e8e730c8639da389c5c70ad11aa6080815480bf040402f461582aa3c62309c6210c2517363048eed039515fe2bf87150a721e2c93945a59ce2458c68d45a18e3a4cfa2bdc5c30c3e124229ac0bf012d14363118f73211e08da139cde518ae09cc70044e187c2456a178c60917550b0e30386a8833707dc1784189815e06240cd8b5515720ddc783888d0ef249e47dc8af328ae2cea0cdc18903360b0c784849315ad0b0e54d8f23150106260c4847705863c240578f2315050b0e0578ad909262a720c4c189033746ac8c690230d4a063c1e090dd07c607ec1dc9387058506260c48f0903120ddc31085ab0a5a14bc78083c90e1a066a0c4c1890c4216ac297849315a63c3c7638586898725ac37b41898c4216ac296852f15322a5c0c491fe891b34042bd800084b3173428a84a88337096453e819b110d11dea2b889e88c70f744ac44459b9a3ff2209c6210b550cee29685aa80070f2430192790ef6000c3f84259a3b229fa106c11b00b6497c48292588397072c10682590236016c30485c50a7a49249408be70edd0a4e3a682930475083608d805b04b2083430f862b0825083612c820d0397096408d805b0b8a187c30481cb24750a2e145833a839705a429e90ad039611e42d0433b902a1c9c72487311d410a2e38388450e4e3a5439b8e4a84b3046c02d876124fe02bc19d82590515104e0b4900124921704856882d210207ac86280d10dcd0cce05b80dc84f309e4231833310a6119c733433388e63982145c0af09860cec4fb89d107923bfa136c0af11462d241bd8b0e84b302bc4fb83771411065631285a482eb02bc19d411b9e3605d4376811b04b205d40ca861500ce1884315828b06662b4c28c85b10d7209b2199c61b1e150a2e033817513e216c435c851104db161c21b886310ca3b1440b874508ee1c1c20e81690b9215a212cc1750236065403389ef0c2a2b4430d86210c562d0c0748519110616c42c384370dca218403f882310521c549ce84fc8237046c0ba820d8c1214cc2e48fe283133b1c96f411b80ce1b8410692490182046c2228259031203a4662425993e61c4c8ff420d82ea17340ca91ab0382059404f88aa8313143456a41858a1a2b92033c0670dda05d2033d249018209b40ba86090b923f8c20985070c42019c92480c10b920654150870d041a2b6c49390791fd20b841b387171e3e0e741458881110e22243f087df10ce0cd41999209031206149df825904821232106c4e1041a0b841b391e0841b3c7c44488670dfa1ae43da820c89c3477c4fc441382ea49242e48169032a15bc30a90a51ec20704299900b045201143e2856908264832106c50d16b1019e0339249018209b203ec5ff11e1019e0ba80670b923ac2033c07d02ea06542e482dd00ce41e42868b0a80cf08341d5924905d60f6484080670e9a240203ec17500fa41e44eb41759eae02bc270817513ed13867ab84e1032a1c3429a80af0ec20cec30a8f2313a114d605787610676284c29a850b1d1913863b084c2832b065437687d1032a13849208b1b13be234476a8ac489c30654468937f032a49043e89249138e03049008ecf0f95065605787d1032a172c01189ea832b23fc86e81952202138490f4195815e23fc1f186290fa227dc91b819516a5008e057802291ff3d5c3e88f1b015e2d2405789f711fe2b62482c3a72599125630486231e72125475648d187c6188c46847d1a49203043e8826d86ee22dc78f419b8ee616c499d4067a49208340b482eb0936066c0f5806704d91f4648286ed0fa241e457a47d1a6fe24143e886ed13c51f4692480c105121f4478f4905815e241419d8f570ec124160578f57141123fe30d9332898702bc19d8a08845f0e9c1124161845e05821b1c4c306c51b5638386d491fb47fc4fe417d95ca29ec9b289c881e305f4078821691f326cc0758a748af315e427e42c187c21c84160881090ab182c42a48f79e0e463c44044839086120a13bcc330aea302c68882771a1d23ce03281ae84173fe48b8820a8f171e2c2fa42219f02458c037822091db42dc7c088eb80de04e20c8c1911d6d05865e683a7247a035c0b048e58182141c0a048ab872207c22d2c74d0b49000e00187f28e671d3439943f791ca0fda0cac19511d5097e1c4825e909316d442444e78c16139a3fcc61911551a861dd86a0880b0f5420240538e1a014a357c3cb0ff1118e2d68462837b195c0de45538aa61aba2e5c0af163d072e30681ca894702842e5842711e6128c74c84aa848f091c7fc917111d90dce7208db286030dcc18048f58b9623b2026c431009a1f648be8bae85d7064417548e583fe2392479c0a1084e14ac96284a3087e0232477c6c71b3d0d761ee835c91db10b42b4917d009923ae924861525f5239e98e8f5c91cb182c2fa84b307ed238e2a0907c91c30dec8da42c3a4e6) (ReplayFast.packedGroup 6 0x104525852d05863ffc52386b90a2210dc16bce731b9a3f1477086bf0cf613943088251275d04a68c681290ca20bf459986190b6a0e0c811817b05ae49cc38a84bd163a3c6c19a42d78c320e0c86e80e50dca0b5c34f83359e262a42094c2fd0706188c3029023117e43741f1918d03f604a43ad902724ee192c32491530d4e1c94937812d068e151c3b2412985fa437407b862307c64dd481188bf231a0cd4288833b0a5a190c094812d166e1a442578a931e9a10742d4433b8a221ae432893ee866b0bf435c8651204622fc19a8511086e0c3a19ac6b90b72188c86e83e30c8604b42d484451b3d0c6e3218d86861f1b1c73942fd84b20c3c18d81fb0c4646349328605200a14f42de84b50a5e14b413a90751c360e0c2dc82fc863707ec311918d04b20c3c30290050a7a16f4297852d04ea41d459485b91c350c3e402804085af2cc48bb83a5104909668d5918d24fe437481188bf01ee063c4388259231a0b5c44b875f23562c84594836d073e0bf67758ef715210966297825885af49fc31182d705fa0cec8c68437166d0bf6311918b05ae113493f9023117e46ac8c686230b561724283852d16462cdc35c87170b621c7473d42d78a3612e4811818f21ba03dc438918d24fe22fc1f1824d2356188c44b875f05fa0b5c04685c9073e07c41af8437165a2a4c2078b2485af39d432182d685fb0f8c809903b24e63abc96386da85af39d463c8e7908ea11ac73f84451cb90a9630283e6841335bc9bd8d68804b012c10482a505ae008c012803b925e1ddc7ab88fe804b00ec0128f3685bf1ddc49042d78076009416982b5010206e41c286bb183635a401c91072536146440642b580461ddc157d07911fd0a96025820900760a9448e8023122e0df438693a2854b08247ab877711a1097e0fe8899056a0ae2104c04b04be0b4c432803b004a0a941fd82af20f20e14498820910890abe432836f12c10a96169825f10ca00ec169921b06f624c212fc2d310ca097c83c8930852b3d7c1dc425f85a6009401d825f06461c1c43283bb21e625843a2888711121dcc43386bb0e761bdc38a87170dca0a5212fc2d304be05bc422425f84be0eec1698865011600ec01290f30646258438386bb0e8a221c388877310ae1cec3138715052b1094192425f85a6053c78d88388413097c879403b85a60ff40ba886507a61aec6d7936b0cf636d2012c2d307a600941fe817510ca022c01d87d90d0e487461a800505620acc14a403b90ca452411e82a7054a0b5a012c2df02ea08243ec83fb22e2442401d834b221245ac3ec823d004a0b3c93688d0804b1f645e0834b221245c498882af004a1ddc0f4892085bf0824169893110ca45f4884917122d61f641679311055e0b7c7298cf905fa3a9216fcbc107f600ec01281e910890826169802304120b5e78d88f084130b4c01188650412452411e82a59e1e22243e78867053e34dc060895509ca141c8e2429b83f60ac49b180c28413008c34382d32522082490e800510ca022c9eb829484130f4c1dd85f30766082493e8687047a0b4c0fd867905c64a447bd8909125a0c6c16f82a510ca23c44b08f0f110222243f087cf05360e74811927302f61c541b78334854b49b4811862924e61c947578593036a248214ac3d30cf20b8c48482d1063640a212dd1670fb245ac88482ce8097245416b801b0096256c12d87ef102e3c3c4448867050e00bc81190dd24e6112c13586bb238a1bdc277829512a60dbc71b8c171c690a561dd832d0d424124167404b8fde205c48a8f0f1112219c02582878dca0c3a025c2d70fde205c0258f0f1112219c3e788870ee622043f08ebf07ea096c48a808b00360eec35d91c50dee13cc4a982e518620a941438707052a08f4a1e841a89e71aec04583bb079a0dbc27987150e7619cc38385ad054a0b7c19a817b02fe3b4c4ac44f3884a2054279930e8097096c16b804b0035096e3f7881705ae006c48a83fd071a0e1c4ac89530d763c3c44488670dee1b948d9895b02fe36d46d78d0d0cf640e412d47ef85ae3c6c00d462d9e523c3a203d09d05c7194c57042a7926241e443241c58ba2472a01dc1c507fa355a01cc03b00725032120c313041507166b58c27038a33ca079c4070fde47fa077c6eb05c60e8498981cd20f2090407780f3054e18b49df928a84db256407a8962815f09b4057826d00460e04432426d84da2606011895692ff24740c0891092fb1b8470b4979929648243b7483980464d5447847fd90e207a2127c1db049d099e04a82668b7711a43fe88390b75228e6cf85731b111c8e69c8c1927c209bc5c586811a4909861ec872304c1139e29684e6815f02bc45148a9815e22a200dc0af003501060578040857702bc15d4977815e43ea4b9c0af284925c60578b6892df02bc9e3496d815e4dda4b5c0af25d125a605792ca92c702bc51b4961815e28024aec0af13d5256e0578ace92b302bc5264957815e28224aac0af142516ee05785ba92a702bc593494f815e2a924a6c0af1681252e0578b62929302bc5ae4947815e2de24a2c0af1571250e0578aec928302bc541493f815e2bc249ec0af15b124ee05789d0927302bc5344937815e2dca49ac0af16dd24ce0578b52926302bc4fb492f815e2962495c0af16a924a60578b48924f02bc5384925815e2982490c0af1449))) (q (q (ReplayFast.packedGroup 6 0xd5c06a905f0d8e127c1b940d59166102c7008385021a077402040cb87b2473a05cc8d123d222aa04ec91d11a2444448b4097812e255406588f0812f03240628900811f1d5428e80491d95012e9b28aa680871c343b7400d801a11dc86e80e5011e0034a2b804b0fa2010c2049265120e206c4a4408fa04603ec07b804b001a010c047890728a20efc0b8893702ae262c285812717a225f2047c0e5001a515c02587d11e1e220444487d30f9e219c0d2890a8097012c1e38319011e025c480800d00960f1c86e80e501ee1bac0e68ebd0fae141c28887f701463ee4251896a812f18fc025408f9e36010a025c04328ae012c40b818d28a2256441685ff049a05c44a9404b8632515c021800d12d2154c4b58f1280870034a2b8be30682006c021402f8e1a389a006c02f01aa1bac025800d049222aa006d45720b2035401786eb0e6a234486e80f71f86003404780a312e614441348f0e811f0f543149375204614ac04e8429012e12ac2c88228801b4374811800d02aa023c282890d1236247438b85b506e21b5490c40978012025a025c0d5005e1bac39a88d121ba03dc811927308963c3c44487cf10ce012c91786f7034205544558973012f0274284402fa1ba408c31483d5005e01367b7878f0eb900be02680b9005e006c86e80f720461b14363804b0342025c139404d82be00bc00d902321ba515c1fc8339254e20041ca8515009a02840ef8247185d057e017801b1306057c44240b9a8ae02e41a080e2817300bc00d902328ae18a41ea867905c60d043ec92f924e602e495c81228173437481183f906722004392402f80960eec86e902328ae18a475d832d070e1a8413a802f017241242d382fb04d609fa06ad457122a0094a2b804b20f23aec2e5404ba8ae1cd406a804b102d073e83c891481ab43740728735009623444a786af0d761bac3e984d08097515c86e80e507aa035431493752046180c787888111121f4c3e78867034a009414386bb238a49cc37b84ef0096112c8208e12834b1bac15492072625035648a881b1219012e86e80f701ca408c0d2926503460d4c0258f0f11163ae444488670f9e161c39b809d0afe0fd4103829f105a053c11e80d5039d15fe06080cb028214ac41643539e1e222443387cf11021f4c375835326261bdc15483cb04e2243217dce4f1c7a1bcc7234019803228c213ec27d180a33441378cce84fb09f46018271180109f613e82fa8a27115c22c8c8489fb34ac36c93051881115e25a84f308de115c63b44f388e611c446740b181620d52268c8610ded12e630e8516896b23046e8847508be39ca212c6c706550f9e1f38ae88837178c88a440587061dd21fdc53d20e9071e1ee8858838714b432c41bf838606fc0dd81c71a0906fe61181bf18110fd648c91fe87cf0064598439b8b1e42c4368436992e64f121a5c6f11efd03d607a91ad09750cee1a3872c85e31b1c17843358bca42f2198c3ad24750bc63b089731b5d0a5692094510081094638681c5a4f21dec0e287f283b30efc8b282f121ba0944811418f87921dc2077c61b1125013614a80a301de18a41f190dd2046167c46c937501ee063c0ec85050662006c19a80d500990cd629885110dc2050473a8c83008a11547324331a8ae03bc44f82950c520f8c99588d924fe4bdc2cf945701463cb428a82750dfe0cae2888768852b03bc051862907c64374811937501ee063c4388477052a0e3435b42958b3e408c0c790dd01ee21c4282945725ee49fc14a81f10092145434a42958036167c23b815f2046063c86e80f710e2141493f92f728ae0f8c31481fb07f2145434a8045028214c426284d10bea1a9414a415fa8ae225a094c03d03e103be05190dd01ee408c0c788710b3e188c2e485ab04ea1b1c9de80ef1c2211d470940ef88be118470c40a381de04a412c80a30dd64374072815f0a262a9c787888111121f4c3e7886705524c4c37b82711611057e0778259014604a4375824916d5028e0778129078e4374072862307c64dd412c80a3065618240af924506690cae077832b02520f1c86e80f701ca408c12c8331008249fc0c7887103121724768835f066b21d47dc433181460cac0778129078e0964311852d0b56504c77b8a1e81470cac0778129078e437407291ab01460d4c50f42fd82521bac1e390dd01ca0bf2195c0ef02520f1c86e80e50dd60e0c17ec86b1f7103be07794570e6d09361e2836b1e2d03be077824d126a03bc4a582fd06d2214a17ec93501de252c1f1862907960fa43f882251d9a214c0bd80e5066103be19487cb05fa1dbc05189051e0e220444487d30f9e219c97b891f06fa054c381839b01dd0bf62a9891f05fa0e1442942fd8aa6247c17e92650b9e2e544b986c71c7d0bf6150838712e61b1c3b082d51c49093686e80e50e6a241440d894a82cb093431186090656059435a8de285af511c44242599c86501c8c6875f1ec6096444b859324ca193c097888f080909663af825904ea184a094c1290ebe04a43028e430c46461c325812f04b346344c18cbd20d23d8a094c2fd231a188c86e9023117e05ec12c8129165a18143288b290b6a1ae42888437066a0b5c16143358c3203940fd8b2b095e13f44138f490afe161216bc6510c46408c86e83e303f614b416b425985fa408c45f90dd07c609648c6862303f6) (ReplayFast.packedGroup 6 0x9d40c482910552124c10d42a98792124c43c86690bee4754557429189262ac210dc61b1e1626f20c4c275031210f453e821b157d062613a83e5051a272c3938188851b04442e6877714f909d60d48a3104e6272c13a87f30f3e1f3476290e314fa0a1c56583d909423c7c56942879d8a1d242eb87cd078e0a2490082f7018208445694275a1ae2afa139c27314fa059e0b38f0e84e72f843f987cd0fba3b148ff8ae9247a51440a78ad306022afa0d4c493035209cc33583c90fe21fcc75f8ec50e0a47fc5588b7528a23c045a642738792287c14a8f0114a506a602d861b25da3c2c4d5407d84ea09cc5ab828715ba01f452e81a916c251541bf8b028353252c30f827316ae09d41438add00fa29747df92790fe63b142db85bd23fe06a42968b5e850f028c13a4273850e2d7c4a586ed04e50a1e4a582750503181c296907284eb09d45ab894b05021bb455042818eee27ea13ac9fb04ea3b5456e427584ea252c31187b50b920f94a098a5d13f62c0c0558397268d09fe2de87b484eb27ec7f88b5e80fb252c03e8b5f0a5a104a03ec2731296490403e8b3e84e747a45504257896e1b4c14841aba81e10ca0d4c499154101c60d48625068601c41ed85a1205106a67f58f99035612a40d4825684d744e44a14257868601c416d8f6f2422000411989470e2e252a119c3e123f106ae1a181db286a3aac0d89457215506a67cc8343089a0c540ee40778d1201dc2a684b10865035649e80d5128102be01180ad815e06ac05681710c4a06a44ae83d70eb21c544b0886525620dbc1298ded04ae22e20d5c0af04660eec0b882a1035508ce4788171015e02b4498870d07ae18943ac88650e2a3c1c8c088e0835302b40b88f8e815b0c940d4893b11e202b4498823312c244e4134cf110f5502b619280af02e206a449d88f123be25848888f07108a220475f838b1c3e02b2119c0af02e2100a057c171035224ec4788957015e09a419283c91ae65154119884512c20e243b8893084d305c47c7896111e2255c0d4893b079202bc3b8861d0a2e000a0b8c76111e205c44b0826904d624c2134c269004a05c475d896084d70bbc888870d108a0e2c432837b04131aec1044269835224ec4788269068a24c2134c17112c20b941c383bb035224ec478825d97d6093e3d58e1e82e323c40b881f5049e24c478388810512463a127c1a9127605c412788f1035224ec0b88f03029e3c3c44088871d7e1f1c89c83250c4a0f5c150832910ca1ba41b786bb04a60a04141823d00f209741918de90e222e2a12ec3d707fa1c8a0b8c8650d7600940b841d78f564bc20d5c95d004a465a0d4c01f035202bc9a241a9803e06ac1cb839110ca2584057895704ba1fc493f83250e2e4374072902303ae05ec1f1862927b24cac0fd8829124625740e088bf0ff21e2c21687c50ad2373418881a884bb255c1f789608357007c8118347260d06a6387830a809b0eec426401f91e206a400f88450c520f5481190dd048e09741508101009a009443289611d360e148f489550c1606ac3f283251f26147c38b85b50e0e48620d5c247118606ac2cf878b0a6e02ac212425d83520eec0fd825d25ea258212ec8f121ba039440d895c835323c400f88451262054c1be86031e0e1c3444391e30ee6408c4b081a9064a16d425f8864803f18a477289611dae0c941ea825d12620eec9a5802507960a840fd81f50d4a0a2400f8f0e84bb1c5c783870d110e1dcc4708864849f3b3c3ce40ad804a02b2126c1b91972330465d8cc303c216ec6574247a04601ac86e4243a64e244205ec0bd0771032649e873511fd025e04b80c90e6a24fa10ec0bb20fd040e75f87f10f7503fe3868d670ab635ba026c0ff0542040c012926525ee016c02681750802409c478884512621c541be85b527a5013615080250c520f7c811804d06720ffc1d483ab2415040e994810301fe499411488f125ee408c354902302f62114301805b06520a8405793070e2a0d441a385b51a76358c6b387a11f6e10ec34e84370b9e1c2c12e842d084635820efc095049d077625a845709e6144c63a41cd8ebe033a0c6c52d09ca156414640cfa312033a07dcf7d1efd033e1e982d305ae032e169809d0ebe357a04ed44905a6032c1c5818d01f60abc04e40cb85a6352c0e682d307a60d7c1ff83ab019602b4067874d11760b241a882eb011a1ff20e6d449034b06941be837b1239069648b8385125d033e7b180ce82bf1ae435d8afc819f057c067838b28920b4c0c6c201031a02720d0d079125d063635d81719aaa305c6ab415f9ec6512407b80fb85a6481417986e101f6245c49981578d7604368ff850b1e5103ee41988ab0e1a142c25786ab23ad033ea2482d307b217b405680cf0ebe03de15788d0819f0b4c056875f05a65124067922107b20ea41ab83ab0eae465407b817b01ca03ec30e85ed1e1e47a444088891d7e1f3c433821d073a210404e88ab057223542c3885281f702b43af9079122103de16980ad0ebe0b4c06792210756465407283d907521d5ca24893d0c3a0d5c0bd8f0f11023afc10b40d5a222258a067c2d3015a0b4c1ec85ed289248841d4835506ae0b1445980d5019e1d7c07b809d1aae3494694942681ef090c15c8871027103563af83d905a617b405c82d328920f6491083a906aa0b1445986e10816)) (q (ReplayFast.packedGroup 6 0x66204ec1710112086c3c580a31286027439b8043123e44443b783bb070e0b9412e41718086247c044821b0222444415d404385e60da4021875f0112086c76b81f300fa028c4a38f0f02e2220444480c50fc21f3c900829d004a0e741d0934b20461dbc0bd8894808707cc03e808904361d7c4a183cd1e1e1ddc98b8881110e1e2c75f87df04d6251c021838d24061cdc4378852808701f4044821b03ea1dbc021897905c20a5a0f9c75f0112086c0fa8f0f0eee4bdc44088890f164d544a187cf0196053c39b83cf05124c4c3f4823d05ea01343b7408981121bb40f9808904e64814105807d002a08ee7ce802484170224139860f1e8a030490287350f1621a44a141f384e60224902878b10a6247c04080ab00460aec307820b047e3052044c019011209cca2892231685022600c8935140609cc30781f90c422f3c143875b0eba07cc9bf8b2904fe2db42d088110e3201f404485bd0a7a0c2457184b110d208ec060927104f509fe00c89350c422f3c143875d0e2a09fc50185cd14c616d41468b4303b22b8c9d587670f56174c985428d9e3e1c34439428784fe006450186e5110509fe00c8a0301ca03a486e8ae284e709cc3d98019126a1cd44a1828704e6006449a827f05de0aec169938c850f0dd439b427f84e61dbc13f878b003625cc1d1427f84e61ecc78f888910ce14848e2885284e720fc1394275815602046124273803204065b5801923fe2224433850b1dc5006600c80a3020209cc8ff888d0ef238140a58aca84e709cc00c80a302020f9a139c273043609d41e3831884eb00640518101159609cc249821a84e70064051810128a209cc5658f23163909ce00c80a3078e0fb43f887f31d7e387c14342318c4209fa0cccec503133c3c10d401983320f1c00c83190435006619181890032224492390ae80330f9419185cd033200641c183f10fe60a1c1c183f10fe23afc70f8198803300640cc418987ca0c8c2e68199020209cc0c4801907ca0c8c0808273031206641c183f10fe21fcc75f8231050d06260c482d9035109ce1f283230b9a06641e3810100820e0c13982a903b20b646dc427380820e0c1f887f11d7e0c8c118c7050b7a016a0ccc10113ca3b6408089e507ca0c8c0cc8a470b9a086c8d58eeb26722cc42e487b683330404191862107ca06645658be10fe63b148ff8b3102ce086c0c482d90f6a06a63218d5e83330404164418983f2188430383e3092a4b9497d876a81df0fb43f881f50462180c78487f30f3e3afc97680ef21b504060cc8323031214b428381011be61fcc3fb8ec510ce471419c419987c20c8c0c485070c4204040cc8df30fee219c0f9935d0df106260c48ed5020106260c48199064604041e4849312be21e410d8df302f60a442e887f105723afc4d580351c461c8403e4199820206642e885ff1e16282a0ccc31f020106261918621033206242d5804083130c8c802832304e60d7c1b6807d03520cdc0c441a9864606a4080427383320c8c3108101042649e43f88ebf0b5629ac13a913900f9066619181990c42040497682730f6a06e41918101042616f44af827521a509ce191900516e906660a5810182020a34191834504361e8c18c8ae9078a14b40c4819904e628c21a2c323068a22343bc83f106ee0e0c14a8ad2868b47fc78f8ae928a22b4a146c32302020f841f289cb051a1ddc518821b17c21fc43f988290f9a3b1478f87490e8a2b4c2e885d30e0e1284336807d10922baa080c323231a0d1410d8f61214a0394080832303b20f940e58ef107e21fdc3c487f31d8a3c7c4f885191db61a421a2c323231a1ddc1a2435183f618842de83090346069c45a88a4868b0c8c18c8f13078a0e0c03e91ab13550ce68ff8b10833348ec2e285e30c0e0664574432d8e1a294a191c3e50646028c4a183c9065a0ce410d83ed10f21fcc2fb8ec51dda010c3a243398146124c4a1432d923e028c4a1832d0672512c7c74339923e01f405184b912850cb6976894686474ca43c543158146280a188cc4d10562732185cc490aea3032180c1bf00810bee2f5864885933b544f242a98cd22ba210dc2a904362a9c48282c914fa501c721806b06022a5c1dd82fb03721d7c65e919f0c26100c95d904485370a6c158832d13150bee10d8aa705f62412180c21b154e24141648a7d280e05ec31182a915621d7c7b187150602287c30286490b5a0df430c84bc8603086c55389050ebe0b245fb8a7c85930aa45588905059201f489c87ab0c423b1418085c90f6a47fc557430184362a9c482821305522ac4164807d0ebe17e2164c2a91562086c55389051ec61c541648a9705ae0bee50f82f38ebe462216bc61b030216d41be84bc8593086c5538905058b1d7c20142a9920a16f4482861f04362a9c3af82a923e64e7a154c9050c3e1ed410d8aa7120a1d7c29986448437086c15483c5079201f49328a7c8553241410d861f0cd209fc557421b9562086c50f82a9137a0e0c1f887f70a3225ea10dc9050c420aa410d8a7d235601f41e286690f722aba0c4c07d01460622154c2c500fa241416491ab055229f2164c905058a01f431082c90e4220442de890f0fc64252164ca1f15624bb40518a7c858b028c53e8905107a2abc29682c50fe23afc89c900515610b160518df314f90ae6303923a8523016c08d81a88313) (ReplayFast.packedGroup 6 0x16c24982fb80f219bc3108491155217fc290861b03ee03a425792e10f0a3afc411883b0af2085a15ac0990142000c0ed81e703c20ad2178c9bf0297052c4dd42db8a42471215ac60524d2187c886847f0836168a132c03f0c0a50ba131c61f0836217c18f42438bca0bea10fc821056d077e00181e7038500d630f8035238505367068e13066e3862096ce0b06ae3822081c0030b9a07843048ead07523ce40f38133019a106c0ef406783c2079c0ed80030072188c11283df04ca42e201cc623044a0ebc85c809b025a1ad420d814c8007000c1c4838b002e02840f381db007202640f0891300b6019c38f871b1eb6040c24b92550ad1040e35d80dd9146341a033c2a920c63d6c378872c8073022448b890b204624440818242802f000c1c582f08007005c0448039071a006c050800300ce087c36380dc843f07840f38569012a026c050826305b64d441e98653117610cc471887081bb442400d8fb080cf000c01c838d2212005c04486f126a2006c0508f3b1f6100e600b808901420bc200bc0390222005c03380390721019e0888980807304447ab8089056a000a00bc3e50112008c1c8400383b6005c1c88977012a000c776921f043e178c9ee400383b6005c1c8835f1216408c48882ef0372234430e8002802f0e3448b831d002e23449a48088802f0e3448b81db03ce07840fc83bd281a00e403390cb00b6183c1d6801701ba4e1c05a8964863b0c747ab88d0863b180c1c689170e1a028448681db03ce1d1c44087e120462444773891b0c4a470c29e917f06390066235801887b711b400c43d588d20062042c08500310ee628880188747149400c43a188ce00621cec46500310dee238801886f316cc00c43758b6200621b9c46100310da622f801886af117400c435588b600621a9c45900310d1622a80188673114c00c433788a20062198c44f00310cb623a8018865711cc00c432388de0062190c6bd00310b1e2e082c683133df40c4425186ee094218fc5c5066102c61ee80b081eb187407a43198e6a4ca218ac1730a1905261d7814882cb06e41bc415982b2059202fc05f214905865f2816080cf0bbc033431182221732180c111039506f633281bc84b3096400642ad8c4a16820bcc6031de90526156814880ef171c20d92c2802300440bc40358c0a187c01a853d1d961ab42b28f7f000a01da17ac5030bb613fa0e7c1cf0b950ba63d884ba85933ef478742c78a7a1f8c80a819307ed0aee0ba808885730e1c3508dfe8553123467542a78b92010214dc4c10be903ae07480eb1575020e04180188523428400c428789920c2213fc6e10622327a13dc5970b3a136a03ac6b100ea187c7ad42798706212a13ac383140909ce00c86b91b5d06d60f881b5008109ae00c86c70d2909760f583008463240c25b80bb0271086e05086c7041750ac00c42058d7200620f9c279095600620eec51b0031075e2a0856a83a300643ed8d82833306c44b88d1483133fac84182c682e310dc00c415f87921e6a0a8c371153d0406080838507020dbc52d4101880a28f2078c7910f51021e043801881db12a40ee8018815b1294195801881471a5400c409d804602261538f1b015901f62c285d90b05012e05d86de808703047a38096805b16e400cc0190112086c0218935005a2db4025809d15c6028c53180ed1f1e01f42db81d681db006402180a314c624d4025802d16da16f404e8ae30a7a1884044821b222216dc5a187ab01da1d4430e8e1f1c462ca403e82e90e4201fa076c01900860402051c043003200b45b6853d126a16f430286210112086c2d587b50a0e2dac2578f4d233a4d52025c043003202240258b6b0086006449a802d04622db2016c02d011247a410d409d8032010c18a402d805a006402189350b9200640218b6b0f6e24d2016c02d03321eaa016c0190086298c49a802d02f6060c0c0807d15c60f74115402d8032010c531808904361ddc021801916d616d430c89350c4225d4044821b062a2b8c888929717aa42340788b4316520e741e180ed1e1e2204444931726aa219c01681510c5e198c403841f013a1c543ac875d05d22c24363842f0d7635ea04ec8290c3216142c084f9087213c427b853b0dea1b2c3194043813a0744021823102e24012021c09d0c0a074472194070c460f540c480430112086c0f987b51e06053c051815f07760814972829b0ebe511a102c3d503f61524190415f840a028c0218a5313e21b1c57e815f04e90816044821b03123c0c04e81d10c4607cc3da85ad0086054c3868f07110e1dcc25f8a4083e702740f981d08147028c0e8c25d0312022410d857d0416081404e81d113e2073458e828106ea2d2a0e8c09d0ebe082c04e826b0b5a16f45a6825d040a060410593ab0f5a1e640e88afc84d7082c044821b03122f145a581111e06053c021825d040a02740748f6304d614f442a8eca84d72d340c085b519be213c68f425d808602741058a530112086c7b18715065a3c1c443877311c22902105c20b08061d7c04e420b813a082c3af807d040a010c8c385f900b5082e3af80cf233508160c4809d0086022410d8a310afa2b4c3af8205019e100c8cd42058312022410d8205018a272a0c4c7a7111a02240c441f38ebe184c0b8c0a30a650276021891f02e21e2c0518943013a01f40eb81998112)))) (q (q (q (ReplayFast.packedGroup 6 0x5d404481db019623141368cd684b30c0430b80408207096400f86070c46040a00fc735003d0c061ba817102f60c041b0834d0ebe173a1a6c25907720d321b0c30102e2458c0d88361019623143af826d0b9e336a1b0c30102e2458c1dc884f0ebe258c29b8cd901110d362d2875f0a6d0c060b891631b21007e0ba801e85ff15cc6c942fb8c42181c0fd83e3214e038c81386a7276e17d481d854725f613a2176c0410c0e188432585290906010430386210c9213842c7864b1b222f2c17682f982e2016a176c58b0e861314174c0ab05310b9e262855e85a712242438c2c829b0a242fd412d829a04b419c83d51c2100c648e892f008200c49e042cf9aa615c46a742c980460c0215ad3b920650aae5fd832317f90aa664883d518e10a7e1ea8c1c85331b1c0f442858d8e0bc2141c00121521cc43978d9e8237046c02d41cd816e073213fcd9507b635da0f4c1e9183a309419c8c1e84cb138437780568097181429e91c3009617d2125c17105e9081e10281711b1107a60f48d7b068a36220f4c37307b635d20e6c4c9096d037e30f830880ab1b8483c805516163c7c4458eb911121f3c455824b1516180c06f81cd018a276c0ed875f1c510736653829f195a081c1fe82f91951037e83c824b00aa2c2c78f88890f9e22ac06080df240207340f4424ba0f2015458586ed1155015678f907911561c341bb8f0900aa22dc91f8a8a83d341e457b41e7a16e366409f40ef879203ba0f0c20507723aa20edc01b0ebe076c9cf41df85d21032043c3850d8e0c840438c5e83b70a0400d41d38fc63dfa0e3c9391e4624ba0c5d14921b20ecc7a84143810a020c48e4035874600d2094c5d50ba21402081c5290c9503ae0018d4a81731b1c1dc8171040a39ca058c01b0c420b4ca2b94510c0e02c451f8a1d145e180c78786bb03ea18740458881111218b443383b90dee1b94276883b0a7217d425885c70ea2071a058c01b0c42515ca2880b1142e28641e483ed0fee219c7ff809a81631884a2b852d0926289c35d862d0dc60ee204dc3b906421bf2033c1dd006b081437e401b80363c6c0068035004a017601c87611b6a0b8c04990e4809b0ee431640399216244424988d0806b006c78d82a105aa0eec01c838d02de22bc363806705ca0d341e89161236e00d4026803d0d1604a445e938f245608f4056805d01363dbc97c85a705c61d2c298409b85ca0eec2918b7f01621d3c61886d70a91019e15082d5003600e41c6816f115e1b1c1dd82e71e3600344b793c90172019c29e85c10c4a3b443ff8129025604c404d887107ee0ed43a090ea81732434468805d079608f49a682c880cf0d8400d816f001a019c0f4801d243a0b3a033c2e702de04dc095813122ba21c46e5803d0e223e240e9403985420b54006801b0072019c1af83fd07e602e44b881b1113902e6150853d020602e4075860b062e25cc5fc87430c4a32c425892b30eb103ae37082ec81731b1c18b939e80cf0a8401c82d5001a019c08180eb23061b1c05c842722923d0c37093f881d7003415082d50072019c08186e901d5040e00682ab122103ae4b68361252a49f445640b98a7a006c16a83bb05ce00e478d91830d8e16fc1eb862517161c4493a86810ea219ec9fd83b501724fe409581310a69019e4b881b100ce25b444e4067836225c448688a7123901768d488d08073006c16a83bb001a0b94350838707a20b9c01a80390832019c95781ad04aa23cc0d78c97015a003c02e40cf894e0bc2033c01b001a0b541dd838705ce00d401c841907a21a84172912526a63dbc45880ad001e001464b805d88061d3c02e84a712e6367c5ca8375124d01762e7854b0ab61554295829917820a6a01cc2d50efe006a01ac2e5229243bc8794003800600d401c875f04fd00e601a800303b6079c01c8cbd0c9e35fc47d85e3193900e601a800303ce00e43038d7e8073000c01a803900ba0e2c80e8cbd0ebe033c8a9405d80063d8c01a4039806a000c3af81e72362000a01ac00303b6079c0f08103006a42e401c8067262900d608181df01d6000c0ed81e703c20d7c0dc8079040a2ef46788d9f1a0e00d41ba8ac115ce050c98d87f70fea35543e4877305aa0a1414182a100ba062c02e81430f261e5c3c687c305fe1cec197869a8207076c81180a101d6040c00181e70c42124413241fd83fe07f4125427f8c420a92132c0df04fd077e00181db03ce078436380a10916125c24e841b193a016c154887d0e2503ae07582b50006079c0f081df0836099430386470c42000a0efc1df01d64a1c09b8d5683bf03ac943831c81d703ac15a86c681d703ac15a81e7216e0bc2075c2b50006187c0ed81e703c2098c07582fb03be0ea63ff910c863b0b746ab40eb83ce076c00182b504c61b1c178844701d6077c09b824da026355a075c2b503ce1b1c17884471ee201a484a856f04260d7c78e8dc3049a0ab407542f185e236246cf83371af503ae16a8d591f6203ac4e942fb807e06aa178c2f106ae0f546ba42f19b0e0ce46bc42b581420ad402d81030006079c0f0862109220bec17884930922186c0fb8a0523fe220430084af0a163d3420e895110750bee00181e70c42124405082b500b6186c081835f00f20bec18e936501d214645ef812116b21e1c1c48ec51e0e2d1218ec35f03ce000c08180a1056a) (ReplayFast.packedGroup 6 0x48ec2f3807105aa0e441f0807f00b210fc22581eb11ae414a038c01b0a5e48ec37092e70bee179c20d80a106be076c3728753032a01c416a82b3057a0e4461a813b018206dc3a4888910ce1bdc359801302ee47a458541b7916e1d22013c19d0412076c00d812f033a0b5430f939f0c8206dc29e8026836f0f84020853d0e660a8c16883ab076e0a3c14d40278c3e41840138c9c833b06dc0ce81370dc2075c3b181ef8d8e06f20ebc19d0dc204dc36380bc837b08146458e8f06d239fa0cec19d003506de00d852f033b18147f1801a817b02f46438c6d07aa322a05ec0bd1cd20cb473640bd87b60064747401d817a17d2005c0410016007400d85c90142025409b8f81043505a602081358b92006a00ec01b00821724020801b03de002c01481b5028a06dc039806b003a05a446f813502764b1c2978433053105a60208169036904d600d81ef005206d40a281b700e601ac46f813b0a5e1b1c14c81bd0369002e00d80410052076c30f85c505aa08242978137026a04bc0f781930016001c14781d7043d002e2e281b5033a002a104d0050035075e2f78243004e1ccc1f082d0837b1584145415182a20dfc1b58a8482ef004c543417583b60b52087c655085e12da014c1db0051041e13f8c2081ef308c1ab8c1e818b309414f8c228187098408740af818602bc6bd83311b1102be1ce83531ae9025e10283750e7d01f60b8837900f9017606288ff013a007c006805c803f025c4a7801f0112006c057881728ae250406288ff240624840bf810711022eb407b4107879a3afc30e821881ef0f348ff87450e92240438385f70ba2174c71187ad1e9221244a282ad0c4a14f40de8c3f061200b4258881900c2053c33e40c585de03da057c2a1012e253c00f80890036234435d8d5523063ba200fc01f054200940bb401f815e250440b802311fe044404b894f003e03141fe836311a1031640b80af1282025c4a793351dd22342057c81701ce008c47f8097129e3c7c14482151101025e04b8817019602bc07b4097820e03140888175013a23fc1be870d012e0ff410488d082ef044404e88ff0e1a356c9bd933711a10316044801b012f025c062828912820f3c4b782f7049d041e49088d1020e02bc15741078716006c065914504b64f0447f40c5a5ee2484468838502920abc35d82b8812f3aec47f40438086009404b8289053a1f3c4448f1b1e3e24f204bd37d1281010e08880c500862502017c02f0e0e1d1444487cf012e03049008176812f025c65380c5020d025e088893f012e329c91b8177804a0bbc4888ff92781041e7a3894081ab022401180d481eb1ddc47f40e3917e0fac114405f808203d43148fff0d8e03d4020860700be18a432381fb01c613142a686c90c5203d4020860700be191c07184c507c607ec06f854d0fca0cec81140e38c5203d40208fff0b3e0bc402fc62901ea01047ff859f21ba041c0fd805f16ce190c07182fb057a02ac7078e15068a316202fc0f50b7a00c4083862900823ffc1dc859f21ba408c02f860703f605dc05684310a8e17d42598615067e0e4c1028e3a82ef18a402080f51ffe02aa083c05f01ea18a41f1804104560b0c328941126ea041c0bb82c328ae0a04296862903f602b42a384dd05aa05020bbd0dd025605561028d54820f181c2fe8dcd1e763f14273814503ad017e02080f50c0e18a41f1805f058619449ba8223020e17f46e68fc509ce3b840eb410781ea017c328820500be03d402086510a5a036e1dc8d94818736146bb83391b29017e06181fb0c52010407a860700be09b41f190230922191c2cf87e5050a10bc21884450a9a157c19d9378818707ec314804101ea181c02f85f50a8214fc13683e30b8e152483f854726ea408c86e859f0fca036c321902701c60bec1a38107048a030a06dd0c10476436202fc04101ea181c1f185ef096605dc02f842f0e2208dc2b5405f808203d40aa826d02ee12c436e84b3210e0f8c31485c71016076406d81fb00be08e41328baf16ce0a461dc82051b2909962ab867504c905de25884b30bde09b4303843102ee15ac388870f210e041c27588cc82ab17bc6b685ef0ea212cc13686070c520f8c81188bf02aa0a440b188cb0fce13149cb880b01d90a4612381b284db18a40fd85bd06120d4416188b51fba105a07ac00d01124ca428c80f484b30034044423b8bfa4db405640578062268412c82050746015c3728a2f0df61514436405784b208ec02b884284b3258c31089631ffe010211dc04112c608ec3108ffe8477268402d82050746096402b86e504761bea02bc9a10746016c1ba89630c42015c03f91a502e20c6c102830e84b3268402d8a2907463aa4375823b90c2208c148403183320104140819900621d7ca0382ec8333052411d8031204625c44928927033219e417187251a2d08ee0a48ebb0343068448e4149803608ea081c2df011100c6018810300820a0402d410382061d7c018c2590112146401880f58e6a248431686bb123900c6044851902f6258c018895909761bac07a87ab0baa3b1477c809d125d00c6136884f054200940a4808912c603a40d883d10082220c66a86e50d32135c36682cd11b60b2c36e83ab00623f7c1a1868a84db213c044896301d2146465f425982f600340d889630196077c4ac41038602010408181b104b2)) (q (ReplayFast.packedGroup 6 0x2242e680f1008205fc0e282510e0e19b44f940fb87ca09d4789407b811201ec2ef8a0480f702241f19259023626fc8d58c9b13f9014e78083e501120f144fe91ab008209d40448f091e3e014c03d89be81b301140a040bb9ec61d7c6bf80bb20ae343206bc8c71ec502ce0598d2481a705c473b409b81ae39ac04d8c88802f028400b40d19c161d8c70840bb8ebe4662031c2c50111007600e829a809b1bb4044400d809a003403140b3923a019611f892e80c704b4026c0d30e6a0464026910103950136069860f009a3ab43fd916501a21a5a026c0d30232018c311860f074e0eac1139375044a013424d80d9276a068c0a384cd0262062405685270d8d013631183a7044e034c08c860f03f24314087804d0a5204c40328007017602cc095830905c6419c093406581a6188c08c83a7218a043c026852926ea0eac11381090c464dd407d82e8809b0efc06990c5074e043c11383ab0232018c307873500ca49942bd838f0202013208cc52d02c1034e09781370c46182410681591e723ab406980cd023208ba09bc12f0e6a0b241cf8088825f04bc09b800d013904de0ec812e82631cd416e412f80821cd4370839902ca35aa096c31901110366304862301b2126c2648411028a068c31887e4825745941d386230c12378c79c81fb043a08da093c2210259043e2a7831480cb139427184b110624b9405682dd11a5018e031806510b64dbc79c40638c4642e41128063074e4dca07cc77700b903861b48357066e30646aa8f431a9902ce05d80b309d1035e06b83690032397a06bcc7d066e31c204dc3451cf902462cd91a4808f30841a28d84805302bc32182f08037006c37686210016011c29680d7247a51448f98141029e16b40f180790052143c048815f00a6295a048c05315ad011e37080338016355a00dc39f03b21bb400d8029968e41e4586401b8a1e0bf2005c01b0c4249ac0058033040a0fc43fb88670121002e00d804703b600a40708b710a5a1884005809b1e3612649358b470b5a08145e9409b8052011c0ed80e116e2006c5558f0f26aa4c5c444814f0182219c878809b16190386014804703b6142c58691c5074a218a05cc2051b3d011e00d8605008d02d62f0855f0ca6043c0078f7e808f006c30f80470c8e006c297800b005a08140bb8d9e816302d405883a1073a317a05ace2f18ba0f6c71d404d983601346b240b198b60cac718404d87423582024c3a11af5011e2de801a80670e0c0054029806600a40ed801b0092011c53d862124d60132023c0490066002c1c180471e2600a453f80878bfe259a023c049010e006c3108033005214b4005838324d60814048886d0ef23ee40238a7481230ee437e408782ce002a024c00b25da01240ba40678772092a024c00b0092060430d8067010d0136102804c810f076c787888111123afc433821723d2228458540498066076c00585b50036188402483c3079e2a3c0338a8715521aec1c291ff110e22243b9886709861cfa024c1db0066002c0248a8f00ce2aa48ff93c31101019e00d852d008f0f8400d86210ade49ac0234049801606040ef40338066002c00d86090b6a2f4c102852f0ad900ce0058f1b03b6059478d800b003615bc0dc862100662f3406b923d188a0e9c935818d040a0b8c2fe844310fe05c471a40339e36002c01992ed03b6006c5a291ff1112219c935806680673c6c024801b0052002c1c186210372076c0198399157a1aec93586c7010e04dc1dc8e3a8093076c0148f1b15a200ce00d800b0b6a18845e9926b0409002e00d800b0b9200ca023c0710171002e0ed800b147e1aec019801b20f2294414a8a1d0c5a171c1dc400b8016124c1e480330036012414a80471431012600583c91e0200cc00d8a3b008f0fb402387f68017002c0148049078a0f1c5168a29144e02c483c8a2a8093012438a8029003618847808a2b052a285c7878ef711120db43978867145a118c37b40498052289c00d80330b5a0e0435d873f10ee011e2e38867013500f68b181ea8067006c0e1800b83b6006c020800b007a05a401980470a5e04dc09782d5122601240518f710121028e0519011037902468d290b122c63b72024c3d9000a3e0405187bd009206d41a181bd0d0a02441a7408d97762ecc00c80c4808f006c802804702b600cc09881f3008a038405a80ed27d6049c0ba83d921c23fac168404783b60b5400d833502b6076c046813b00060f04023408d806604ac0f980ed01fa03e4095801b200a0bac046876311ea2082023c3d902760adc12f88708067056c0c8803327d604c409381db0036193416a83d90d8e011c931819f10221d3418f40478d8e11f433f8045101e40b488780e08067076c0c882d50d8e028409d80f9057a03f4408803305d60082019c1db03220b540ad86c7014204ec07e82b107b2498c024804703b60f040198176832345bc00d4177803645bc7f1415b8e4e006a05fcd11182609bc689403d8016006c02081770b9200f204ac6c7015d00f604a8137026204ac00d841b066a00f4438815b032100f61c482e5017e0adc1d883ab007a075498041778082002c1c481691da104d68b1826a80b33a1c1d08c8a804f0e741ed8c828017010409a800b0036009c14a805880e342c48d2875c80b3076c1c840278016006c02081db033a187c013852f0142) (ReplayFast.packedGroup 6 0x520b2d18b00290586876801482bf3d8c00a415b921e00520accd230029055628e801482a72fa400a414da47600520a4d2330029051e8398014828b461c00a41439fc600520a0d005002904ee7ff8014826f3fcc00a41319faa0052097c6e3002904b665e801482573d4c00a41278c3e005208ec6390029046631b8014821f172400a41098b8a0052081c5c3002903fe302801481fb188c00a40fb8ebe005207cc52f002903d6296801481e714a400a40f18c9a0052073c64b00290386324801481b3191c00a40d78c86005206ac6410029033631e8014819718ec00a40c98c0e0052050c0a10016354a050c015019247cc0058d4f0142002c07040c9802a47cc050800b049a111a051c1ed000607aa032c0150a5a14bc00580cf014645d426f8009037e06d409c81ad00ca4e2205dc0bb1c160f6c62940bb865a0f5462740b38d9e08c203dc0b300f6002c0aa40b3802a010402a81c2813b188400a40898466005203dc0150082070c02ec6c700ab171c00a404f802a00b410281a91b3d012e2de80148087359c67f85731ac500ee1d181dd003900e63478014805f005430f85bd0095008e3768014802f3dfc005806911d500560178039002a0224065804300ba3c3c4408ebf0076005c011861d1c462432011c02300762442021c015011200e400b81b9004600bc06592050dc2010c4b881b11a11010e00a8089005e481401c83d300162eb402180cd103a183442380fd04ad010e9fe802e807300e401d8914807300e401dc0bb002a02240059336807300e40118911060a017201cc0150072022490286e10176002c710803b0d76245201dc039002a022490286e101760054044800b1c421bac12486bb115500e601c80150112002c3e887611c520d043ea403987ca00ba00bc015007600e401189630082005c0449451038d00ee00b801501122f940278039802a005c04492051eae010200bc02f0072005c0d0403987ae0eec00b81990082005402e808900160ffc48e86bb0c5a0c5c1dc4017802a02240058039201200e402183d3002a0224065805d0176002c01d894d1e1e222443389170d760dbc8e286f71c4237fc28386e505c61f6400b813f259e0afc617403b8072010c00a8089019600ec83c890c80770b841b3805d0c061c34181823d1e1e22043f08703029e008c4548ee7016618942e0853d00761cac8f4819307ee0152021c05d00f600540e780890176002c1449337122e010c486407b802a00e402e808900160e2c04e86bb122e01ec3868e02813b00540e780890176002c6ff807b013a1b1471082e304cd00e63b080bb00460054044800b244a00e205dcc17002a00cc044402f8ec200ba059c0150112002c48d93c11255027600a808900160534472862c80f70054044800b004624441eb83ff0776245c1b3819b121a032c48a4079801604fa021c1f511ed00ee00a808903da005c0f5402f802a02240058d5e804b002c01f80d88047005412c401f865a384a00ac023002a009400f896301d207dc28c932903320444386810311063c7c02186e51102221c44488110fbe1e244929209023a0b841e68296804b03e47ab93288047008c9c589290076005699480f90046009400a8735037225c40d88079072a33fa00ac0b300460052012c111013a007c01281b902224ca406a81f90402183442384ad27fa0304079893f099e00ba00fd3290e6a1ddc00f4025a65202ec01182130222204406480b3004a01ec95580f501ce0df465c40c98176008c07c8015802a4c6205dc0f90372008c05d932881671bb40a4406383aa0ad2021c1110e6a1bb4021811b03320204031802527fa244406083cf2679018e30687350086044408d806303620ef406b868327f9018e37681110086046c0cc805b0166018c2da8d0481671bb4088804302360664040805b0e6a25fa03cc37d06e22532031c6ed0222010c08d8f1b0c1a16b40cc8081077a069448b806301fe3ab2031c1110dda010c08d819901023c6c48b870d0c1a0ef403d8ead0ab6356a021c0430dda3d5c2df81428087018c04086ed02220274021406381921bb403c811100c605240208d2d0c1e0f44088809d0bda090405940d78dda01e475d80151b7d03267ab80c901770e54376814901750326376802281770f5c2f6407b87fa0aea032c347121d018e08d838b208d005600a8043922e1c340a49398802b052400a804300ca1aec0408d550d8e127460c4043877a10aa017c0c9008600ba029c32d003239ba026c2a91911007602989cd009a27cc00e8a05011248cc02083bb00c627f40bf86050175007600e89bf00a6124c4e6401d809a27cc044924100820efc30481f900a6273431080f113fa0b941ee92ed064a14f400e404d809a281402989cd011201ec4df85cd008203c44fe92ed04a220bc192407b80a62734026818f1409013603d8041009a44444df407b85e60222029c10913fa499419280fb13e601ec020808900a6281439a89bf06fa1c342da80d6821303ec4f9807b00820d941708053140a1cd44df81530e0503ee0448053140a390c3118063077627f465e875f233e3db415e89e713b61aec1298df9054a1b1a029c089021227f48d5804100a627cc0ec80fb137d0426084807b0081042607d8089137e04244e681d900a627ca084c9bf01e303c402d811b25da0102078c3e50652))) (q (q (ReplayFast.packedGroup 6 0x17d4264805100de00443f193fd009607cc07980cf1ee200240a292ef074e0eac3a682d105b20062028c04b02aa0d2c067404982aa1c3c29e804b01fe058c0b78751116a049c00480f3014a1b1c0678049011a17d2024c4b1096601842208020808b03fc0b188ca802b21ec86e401380ba012c0098015021e015405581e9040a309402280d7033d01160248106804f03fc0fc905d0bea0114199401580aa081400a80550d8e035c06d4015831e015408c801516ce009636382051779005600980550a65004e0138015001201540058025027a004c951805900120252012c00b175a0054004805500b2043c363807b00a20094057407b804e002409292a30159016600480550016012c0f340338012002c09f813d00d2105200ac0550012063c00a803280a300240058202804f002403d401380162eb2002c0050026309c1aa8d96800b00146c54013800a004c3638d8b06e636a2009c00503de035c6494005800a107436380bd0026035c64983db01ae3a7a009c6c7000a009c02c4005800a08140598f71011e02d4028914900250146048804b0122163c6d98f711bea504469080510f861e045e0809b1d0e36642ac8ce119ee045c83d40919ee237d40648bc1009a3a3c1bd8e87098a02446d980b722c6016c2ba8d20816f2f042b781270bea165c690832f00a21f043ca90510e5233dc2b08e9c816b023c0028bc127e2037c2628140811f08143638e6c800b2f040028d7c800f002429940058ec6049c05a81a1000e00147bf88c90ca6153404740b3840a31b47fd8c8a8123032426280908137131405b407b823a063a027c32306f6323a026c0090335011e064814280770e643b68396803f00240a14017803e02ca004c04d01ea03e400580090076005c47680632026012c04d8e1a807700ec07c80f500123d0c023807b0016013a01dc0f9007606d4014403b81f21b1c07c81d0801303e4363804d001604e405d80090076033a05dc04d01ea03e4005801711da134c32e878300a500ee01d800981f2002c00486530cfe1a1400b80cd03790026026800b027203d407c85e10866001c0048005175a031402980b70ec61b1c05d40c58f062324925865d018a033606b8e28818b4f9c77081bc817703d412e80ff01f2011c0d780fd01c200540de40b781fe04647e4409b805a01ea00fc09b06d2007a04dcc5106ae3152039cbbb06ae2ed200bc04d01f2005a01dc04d001603e402588ed01ae00ea029c12701fe3e32026c0f900a6046405d8133024e01349f880cb0135013602980cb02320132032c0c500ca0f6c1968d7880a701cc07c86c7019a0354026c0bb026603e402680531d2e0f6c735407381f206cc03980d70d8e02ec09980f91b5e069c6154073826602ec07c826b034a073432e865501ea02dc07c88c9088601cc9298f3d01f204cc05d8174836706d40d985f1017604cc07c81bb01ae07a42c6819e837702ec09980f90016006201dcd9100760ce41b98c70836b03e436341b38bea06cc05d813301f21b1c04641b38bea035c07c86c717f203e410241a787b6360a05dc0f501f22174022865501fe073405d81190a8e17d40fc93eb253902ee89e80f901ea002c42e8655039a194c09980ba81a330946cf83691b1102ee07f80bb17b6315470c836901a2384a05dc0ff083a02ec6298b8106ae3144068cf7f0ec601cc093859b202902ee07f832d06e62f640688e11024e166c0e9404781ea03e408781da807732441a28e6e802b011c00a80d70076087480986c7089202ba01dc047002a504400a80d70076043c0558d8518420dcc9f74047834e00ec05d801501ae340c02387bf0129011e0238c211aee156467681bb037d069e36380bb002a035c10e80ae817702ec80984428177012c00ac015033502ce70c8c5306e63842032c21f0189005606b80cb0d8e088c03285330016404c0ed8bad0166110c29e8014803302ec7068e1900323152032c22301ae01940d3806503f6088c06b80cb22ea40440da825d00120014299800b2026515c059903b002a14f464c81b2834f1b1c0679013064e110c7bf81a7217d0196299804104461b1c06b80cb0016404c0598065175a0054221859503a5088e06b86c70f7e404c110c44705e105d6062821f065a0f6c0ba421f9b3e00646bd40f781ee0cb41b98d86843b0094808417f824e03fc05240a7824e1b9c2cc8218814305040a2853d0a6613140bf4063843a049c08480a101fe050429e87ff2502071c03180a6843b049c08480a10752050210dc03f00d211fc0534219819207fc27a42158a16146400e4209824e08220adc43502b5083629e81c6841303fc1fd420180160b720f1c09d0eb9077e74083691919077607d8165813a05920edc1d70dc206f20ecc37502e20c8473b41d7813a028200ac8e90029073e33880148037006c00a4029805200520c5c18b0029071e86f801481bf037c00a41c59afe005203ac075002901de03b80148387173400a41bf854e00520dbc57b002906b6131801483573d4400a41a98ace00520d2c2430029068e26c8014834306ac00a4037806e0052047c08f0029067e1cd8014833b106c00a419b9fca00520ccc335002906561528014832746f400a419183b200520c7c613002906368f9801483130c4400a417f8cee00520bbc62b002905d6116801482d3124400a4167a372) (ReplayFast.packedGroup 6 0x12c0dc8083005a081405286c7190901b637284af0d2501a604e812e80c31b1c139403183ba00c202ec09d0d8500fe01f939680a3049c08181a2809b1b1c0234027813a41740fc84dd004d011e00982f08067131c370400b821e011a001c0330d8e002c001801301da033c262804d0642014402e80df17da0da45f8405d809a076402d4051971231dc06f82f8809f004c04c403b813a3712019c003001600e2001c003001200ae00980468013002407980aa800702bc00180f30d8d000e021800b005600a4001810f01220bc2015c1dd021e03b40798201021e005a005c00b01e600ac23d80468057002c019812b0bd600ec01580f301920144027848905a6018402e8c2e80a306dc7f5404f81e60664095403b8d4611f40498136806700ec019802b00160804028804f02063fac617404f801600cc015803b009d01861008c2e80a31224027c20102d201d47d8403b8066002c07981dd007601a423f848926de06340db8407102500ee0058033005600ec07d81031fd601b201dc0330056002c0ac816900ea30b41fe8c2e8067002c35186c1090e11f4079867b102605a2015c02b001611ec056402b801600ac329803b01e600cc7bd403ba29e04da015c00b019203cc01d802b0066018434381371026036408190831eb612247229055062601e47eb93e880670324019403b81e60324351847d0d020184019c4b10c6a0ecc0d5402b801603cc0158199031500ae015800b0912040c7f58201187900ae00580f30199002e00580c901360712005c07b00161b1c0278f711b8600ac019810f0b1e50441ac81010162035c0e44033809e1b1c0058dc300c900ae0058dc30d8e013c01591a52162004c04480188057002c6e186c7009e00ac08780648057002c6e186c7009e00aca0880648057002c1cc830d060e0e5c6e186c7009e00ac04682c1003100ae1cc8307072e3dc42c7835c80171b1c0278f7100560144087858f282202a4005808b032e0e5c01d82d5185d002e2c49411021e049c7b8800b02460e5c1cc9265043200cc193806f018502a6028809b8b1e057a028c04f0d8e00ac02680510117018c0554051809e1b1c01581f3024e03240ba80e08077244c1ec803a80330b5400c402b9ee242dc8d291630026013402d8051186600ac2ba83d5065a31ba027cffb009e01ee009804c80bb0ff4073404f80ba3dc4027914917ae026c619807b234a458c02d802b065a0c2c1388277187101ee7b8805d17ae131406f404f809e01ec346914f0026059a03dcf7100ba2ffa027c01300ba3dc408284fd0116137c61980cb015236648d2807b009e0c92054c05d0196132c064859b0151032e13d91628153013c0a0805a80bb01a410d847f007e017405440bf8c3603a49d587670f5e17748f740bda71a044416e83fd21ca0ff404080bd253630aa05ec3fd01e241b461540a7813a00240ca853280b3029c087805901d5029e363849d1aa20174021821480e70b3c000402983aa00a202ec10f00990086010816d024e029a015cc33017e15d46478df704de376a014c0290056010e04e81768057018c068810f0052027c039805d00061b24141802b258e007c7f3402b82ca0344014810f0006027c039805d0d9207b40fe82830ac2018c04e87010aa2016c38f80bd01aa12142fa804301ba00ac39c8da0817b00a4087909c80bb1274882819d1a062efc02e805a80e7034410a403d829626ca014c02900c642da014c165021e034405e80cb0a66018c02d80db01ba00a403982e70079036e94d80bd821e06b436380bc8177032405d40d1821e075a066c0c9028d031600f937a817b42dc10540b5842a032406c40b386ea387204cc0c9038901fe04e819480ef19949d840458cae4e82010c109024e083421880a6803f052408780ff003e0084022403d800607b2010c16f007a01dc08780ff024e064c0b0814d0a7a08347b2872b0e2210b423c80210cc207fc1048292808b01fc02282dd1a95011603f816f007a01dc022801d042a2f741c48099010e1cf44dd409993aa26d420789d680ff043c07f809d01b200f41af8ed1093a0b7402c4045821e03fc04e80d9007a01141c48ed1093a0804a16405980fe354a022c10f01fe027406c803d02de016476881ed02d60264886849d008a07940e082d5285901fe39c8d5480b300f4087805b02de01dc5ee835f000607ac03f800100b21c94809831c80ff01fc38b8b0526ca2a1203fc71502f6027410a86bb0e2e02cc1f887f10fee3afc43386fb0dca49cc3ae807f07860b5408592112262356456340b3953e4d945ac403d816a043c0b7803d0006024201ec16f021e07ac01e86c7016602d421880ff0286032c05e80a7814e0b1a05ed163016f03dc068403d8d8e043c0b780ff032602dc001803d1b4e36bc1ab8d908177027407040b7816a05bc0878090816b1b1c0b7810f041a02d485b80ff038e17a401480e0816b043c0b7820d026a07aa059c10f009a14cc057c0ff021e050a03bc0f300ed006e00d805a815b02740b440a5809605fa04ac0c901c10046363801080a330cc028832d017d013e1bd804f064615d4609407b89fa01ec13e4091809a07c401f91f4811f0884032407b822a045c1554037806e046a02ec2ff1b09016629f8701035101466088c0f07aa304a008c04b03e603cc04680cf041a012429e80ff024e)) (q (ReplayFast.packedGroup 6 0x12ec03382f502f6016c21a80aa800b02fc011801b0072012c020808d004e0012025c0bf0062008c00d804b00fa2872025c03900620f8405f8205003601140ee810f0176013402e80990a86012a02ec0cd00b5013608786c70112338c748870906ea01e4031805a807300c436380bf040a008c00d86e5025a022450e810f0072012e54380bf02ae000c04640398cbe1c6404b805a806302fc011801b0062077401c808d02ae2a1a01cc01b0046010c0184037943607745474031808228740db8030805f010c04640238046009e09686e5008a0202011c07b0046006c30e804b006e06dc55480050dca204454f8e230f5e219c048402380b606e42da8181004e00ac0114027830201140dc82131a1a027c6654023808a084c017809f00d5006e013801b0136008c1ee80390146010201cc01b0136084c2da804d013e01741dc80c101620954479803880bb011402e806b9982035c65f404d803606042da8d0d005600be68280d71a05008e013801b0046026c10981b1005e026c78d833c805f06040c380bf14b5009e29e80a5005e009c057402f83f2032c029804502e633141098071009a01ac01740a5836e012c0fc800e8147036c05180cc81430254050407b808a187432d4005808a1874002917680bb3e3c0a9805d00361c5437285b500f5028661080d7184502761028daf040a367c06b829080ff03ec03f8060806b1fdc43380db006901660818018809f1b1c148402981b6004c008c6c7009e02e2007c0c90286027406f80a1098e239c00780290021013e064814306ea016c052800f016e135426280df009e01645bd40a580c60292049c02b0e42204437280b51d9221842ea85d11046056c27d400581260012048c091000902fe76a800480df01bc002407b817e0012013c07b004d00fe03d803e817b02f400240a580f60292050c07b0141030603d8214816b47040024035806a001202bc07b00ad02ce03d817c813b0274143409f80f6213a042c0850009020e041800481330274399409580f6083a045c07b11f1021e3f6800480b701ec02d40819106001203bc11f000901c603d8fc680db02743f240658eee001202cc1130009013e03d8b86809b01ec7a5404982420012022c0e9000900f6063800480770204002402b8a320012010c185000900760e082d4803301ec04e85070169005e04f80c2801f09ac2ae8064800b005c002809d01f603fc0ca8007028d001603d8019002e007401080050056208c007880900f60c9400b80410b6a186400c801d2046064486e824713de03940e7828d22ee1c54372803a805701ec00b801d110247fa007c07b003227240fb8017000a010401083250c3200742ff84af042a208c3f0883b001e3c6c4f78ee705ae27e438a857700da00ea007c07b002e00742ff8019139207dc30c84af107614e44dd8f4d26aa10740a78013038d001604e807b003200841928619002e00742ff84af042a043c08d89bb03ea47fc7a68881083a20ec07f85390132071c0b7815d011601dc3789173178200142fa84b7001e3d6c0628480804301ec00b801d003212bc10a802113763d349aa841d029e02ba010c07b003214f402580170386010400e85ff23fe222440f89991136030420e821102aa071c4f782790e0e053c8f189f9106e092200cc07b002e00640208383010e007200cc07b002e007400c860103ea008497b810f00560f0c1e287eb24b2070419288fd095e033430c816d085a220441d8539038d00ae03d801700424bdc01588fd111a1de400f89ed23e22752015c36d1dee006603d802125ee0f940e189b9078a0062010c07b07ca070c010807b07ca005c01e801c804b1c1c0b0402180f6005c3d1801c803301ec00b801d0bfe1e9200bc09d027600841f28013002e00ac00c81550d8e0124378808e8033011400c401180f6004200bc09d0192005c00980d8802f027403d8431002600841f280c9098a1354026802501420b9c2fa905d0a82013c2cf82350d8e0b6400b8059272d013e03d832500420f94009804f07c21d4c16c80b30dd626dc07789c4809f01ec00980cd0649013604e801301290066363809d019e00641f08070808b42dc02640218042013c02280d1077201ec48989a9005a1b1c1028f8f1b3e035c6ca40d1836e0112066c09d040a1b1c1ba807101a5028e04e8055040a1b1c03881710772011c5f68b671ce50116009807b009e275c00180450cbe1aec192809701e616ba04bc3750886034a010c04f004101f607d8060804301ec051832513f21c5c01089a906e2060c04e813b00fa20d404b40a980aa0332051c1b70096008403d89a9006f00b410288ee8043027403d80c9004227241f180a924fe3b3407983251b321b1c103402180f627e401b80f301a20274079820500c6043c01086c701462ef4173806481a301ec192811b02e226ec08783cd030e44c43d580d10a720dd43be403780f627e41e6803713760504192818704d244c206ec05100c10046052801081b7027409d40d582ea07ca068c0ff02f1033607983488197012c1044049809202ba061c0550f8902c602a8420811b077404640af80960832055c04b0ccd02a60878130813701ec5ee81dd0395026607f85628127208c430809185b62a1a046c07b003a06243bb8aa8811700a49b8407983be0d5c1968c7a80eb01ec085406f80f6) (q (ReplayFast.packedGroup 5 0x12000c003002601fc02d83e321ba091c000871503c6438403982bd05a900060008029000e00249639039000601fc002800b01c6005c00e400b801200a496892c71005002600292f700050016001800d00bd000e03f800d000a000c005800907c228bc0878043040a1b1c02e8bbd001d002e006807f000a000c0054009801a01fc00280030012002e517809b01650026006807f000a000c5648a2f013629ec08780430032081404386eb0df6218443188231d8a019c7838edf00b600945684003801a0014001809b0082015c0498a2d078a0db401a83e880070014004800311ba0432001c00d000a002453f80c9142e043c00883e1000621b43bc8143001a00140048a17021e03cc02e8913281229e2001c00d000a00441f080090056285c087800b01e6081402e86fb0dca022453987190005002e00680050012002c50b4011801a00140048a17021e29d40458011015a0782008c00d000a00240158a1710c2218c4118ec502523be400f8a7680130014008800923d23c2400f8ad4802300240218009021e0042004c005001a010402b81b7040a013c3638a2700120214612400d80fe006c00680230dc2006c00a926500b616d401080551b41008e06d8020802b008406d801b01fe06e401183e321ba01b43c192d10029008e00d81fb0196008c6b581b9072d008e03281508043006c0dc802d01061b1c0378021040a0ee46428c8101ae3242010c6c7007e4ad4023909906b649ca00dc02101b6001400d806514f600b41028f1b17a62b42010c0050042006e002806507060fc400d87f31d8a008c06d91ff14fd008e78d802300b616d400d8055004e03cc428402780d2006a011c38300360fc43fb88670046204437280590df1008e0fc8053070606e41c98141006635aa00dc02d0d8e0272002c02b000a06e402282130036008c013802b000a06e40228213005a020c050806a804f03cc0db8cbf00b6027ca264023803603ec0118007800e013a011c00500f6008c0348b0b070a00ec05e86bb1ad2127460d401b80563674053802b000a06e4022861d0426006c10b8d0d0f5e1e24024808301e6014404f8cdc803700140c080dd00b50016022861d1d86008c002802f0036008c002808d040a032408782130286009c03a83e100ba1b1c03182ad01aa123c05b4027808a4da2002c01b008a084c0028205009e035c013807526d1009e1028213008a0f8402e86c7055a330c047848f012a02da002c0050152010200dc02b003601046ce80f300c1006e011801b0119008e002803d00ee375c3c3401b821e02ea002c0bf0062081401580230036011400280370dd61bec4308ebf1046) (ReplayFast.packedGroup 0 0x800324fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29545 : (runProg 6 (evenMask 217) (s29545,get4 s29545 0) p29545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h39 h56 h60 h62 h64 h80 h84 h86 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u22 Z1509 22) 29) 62)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u22 Z2749 22) 56) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s29545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z671,Z4844,Z671,Z671⟩,⟨Z1654,Z6734,Z1654,Z1654⟩,⟨(R u45 Z2338 45),(R (R Z7638 u24 24) u54 54),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z158,Z3873,Z158,Z158⟩,⟨(R Z1011 u24 24),Z5067,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1849,Z6857,Z1849,Z1849⟩,⟨(R u113 Z2552 113),Z7783,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,Z4148,Z340,Z340⟩,⟨(R Z1328 u30 30),(R Z5352 u84 84),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u39 Z2001 39),(R (R Z7298 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u113 Z2921 113)⟩,⟨⟨Z519,Z4535,Z519,Z519⟩,⟨(R u60 Z1431 60),(R Z5982 u24 24),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2212,(R (R Z7451 u16 16) u80 80),Z2212,Z2212⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z771 u80 80),Z4912,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1735,(R (R Z6785 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7673 u24 24) u54 54),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z185,(R Z3986 u84 84),Z185,Z185⟩,⟨Z1148,Z5128,Z1148,Z1148⟩,⟨Z1865,(R (R Z6944 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u113 Z2603 113),Z7840,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4203,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1356,Z5522,Z1356,Z1356⟩,⟨(R u56 Z2046 56),(R Z7383 u54 54),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u127 Z3044 127)⟩,⟨⟨Z550,Z4734,Z550,Z550⟩,⟨(R u29 Z1477 29),Z6210,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2236,(R (R (R Z7469 u16 16) u54 54) u80 80),Z2236,Z2236⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3738,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z900 22),(R Z4942 u84 84),(R u22 Z900 22),(R u22 Z900 22)⟩,⟨Z1811,Z6810,Z1811,Z1811⟩,⟨Z2475,(R Z7713 u54 54),Z2475,Z2475⟩⟩,⟨⟨Z247,Z4051,Z247,Z247⟩,⟨Z1187,(R Z5202 u84 84),Z1187,Z1187⟩,⟨(R Z1948 u54 54),(R (R Z7075 u16 16) u80 80),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨(R Z405 u80 80),(R Z4276 u84 84),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1393,Z5593,Z1393,Z1393⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z7416 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z573,Z4762,Z573,Z573⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R (R Z6330 u16 16) u54 54) u80 80),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u106 Z2272 106),Z7490,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,Z4997,Z980,Z980⟩,⟨Z1828,(R Z6834 u54 54),Z1828,Z1828⟩,⟨(R u113 Z2513 113),Z7741,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4099,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u29 Z1255 29),Z5253,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R Z7158 u54 54),Z1971,Z1971⟩,(R (R (R Z2784 u86 86) u120 120) u126 126)⟩,⟨⟨(R u106 Z492 106),Z4447,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1414,Z5666,Z1414,Z1414⟩,⟨(R u106 Z2182 106),(R (R Z7434 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z605,Z4814,Z605,Z605⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6506,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2313 109),(R Z7567 u24 24),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z718 u80 80),Z4854,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1658 u80 80),(R (R Z6764 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2359 109),(R Z7643 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z162,Z3877,Z162,Z162⟩,⟨(R u29 (R u22 Z1044 22) 29),(R Z5078 u84 84),(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨Z1853,(R Z6868 u64 64),Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z7809 u54 54),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4154,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1336,(R Z5363 u84 84),Z1336,Z1336⟩,⟨(R u39 Z2032 39),(R (R (R Z7302 u16 16) u54 54) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z532,Z4567,Z532,Z532⟩,⟨Z1442,Z6006,Z1442,Z1442⟩,⟨Z2217,(R (R Z7455 u16 16) u80 80),Z2217,Z2217⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,Z4923,Z776,Z776⟩,⟨Z1751,(R (R Z6791 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R (R Z7681 u24 24) u54 54) u64 64),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R Z191 u84 84),Z4002,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1171 u24 24),Z5139,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1869,(R Z6987 u54 54),Z1869,Z1869⟩,(R u113 Z2613 113)⟩,⟨⟨Z383,Z4211,Z383,Z383⟩,⟨Z1360,Z5532,Z1360,Z1360⟩,⟨Z2067,(R (R Z7402 u16 16) u80 80),Z2067,Z2067⟩,(R u60 Z3055 60)⟩,⟨⟨Z557,Z4740,Z557,Z557⟩,⟨(R u93 Z1485 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2240,(R (R (R Z7474 u16 16) u54 54) u80 80),Z2240,Z2240⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z931 u84 84) u86 86),Z4970,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1815,Z6816,Z1815,Z1815⟩,⟨(R Z2484 u80 80),Z7720,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u22 Z263 22),Z4056,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1196,Z5224,Z1196,Z1196⟩,⟨Z1954,(R (R Z7080 u16 16) u80 80),Z1954,Z1954⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨(R u65 Z446 65),Z4387,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5603,Z1400,Z1400⟩,⟨(R u106 Z2165 106),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z581,Z4773,Z581,Z581⟩,⟨(R u29 Z1556 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u106 Z2281 106),(R Z7500 u64 64),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z986 u84 84),Z5007,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1832,Z6841,Z1832,Z1832⟩,⟨(R u113 Z2517 113),(R Z7749 u54 54),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4104,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1287 93),Z5268,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,(R (R Z7191 u16 16) u80 80),Z1975,Z1975⟩,(R u56 (R u39 Z2793 39) 56)⟩,⟨⟨(R u106 Z498 106),Z4471,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1418,Z5693,Z1418,Z1418⟩,⟨(R u106 Z2186 106),(R (R Z7438 u16 16) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3323⟩,⟨⟨(R Z612 u80 80),Z4820,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u64 64),Z6542,(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2318 109),Z7582,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z722,Z4870,Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6772,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2382,(R Z7653 u24 24),Z2382,Z2382⟩⟩,⟨⟨Z166,Z3902,Z166,Z166⟩,⟨(R u93 Z1083 93),Z5105,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1857,(R Z6873 u64 64),Z1857,Z1857⟩,⟨(R u49 Z2578 49),Z7819,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z353,Z4167,Z353,Z353⟩,⟨Z1346,(R Z5373 u84 84),Z1346,Z1346⟩,⟨(R u56 (R u39 Z2036 39) 56),Z7314,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u106 Z2992 106)⟩,⟨⟨Z541,Z4572,Z541,Z541⟩,⟨(R (R Z1461 u84 84) u124 124),Z6058,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2224,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2224,Z2224⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4927,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u106 Z1756 106),Z6795,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7691,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4012,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1177,Z5151,Z1177,Z1177⟩,⟨(R u109 Z1905 109),(R (R Z7053 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2617 113)⟩,⟨⟨Z391,Z4219,Z391,Z391⟩,⟨Z1381,Z5542,Z1381,Z1381⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z7406 u16 16) u54 54) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u60 Z3062 60)⟩,⟨⟨Z561,Z4746,Z561,Z561⟩,⟨(R u93 Z1490 93),(R (R Z6309 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2250 60),(R (R (R Z7480 u16 16) u54 54) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,Z4980,Z936,Z936⟩,⟨Z1820,(R Z6820 u24 24),Z1820,Z1820⟩,⟨(R u49 Z2505 49),(R Z7724 u54 54),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z282,Z4074,Z282,Z282⟩,⟨Z1200,Z5236,Z1200,Z1200⟩,⟨Z1961,Z7101,Z1961,Z1961⟩,(R u113 Z2714 113)⟩,⟨⟨Z460,Z4422,Z460,Z460⟩,⟨Z1406,Z5619,Z1406,Z1406⟩,⟨(R u106 Z2172 106),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3245 127)⟩,⟨⟨(R Z590 u16 16),Z4779,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1580 93),Z6378,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2297 45),Z7516,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z993,Z5042,Z993,Z993⟩,⟨Z1836,(R Z6847 u64 64),Z1836,Z1836⟩,⟨(R u49 Z2525 49),Z7769,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 Z318 39),(R Z4126 u84 84),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1309,Z5280,Z1309,Z1309⟩,⟨(R u39 Z1984 39),(R (R Z7196 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z502,Z4494,Z502,Z502⟩,⟨(R u60 Z1423 60),Z5719,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2197,(R (R Z7442 u16 16) u80 80),Z2197,Z2197⟩,Z3331⟩,⟨⟨(R Z617 u80 80),Z4828,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z6630,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2324 109),(R Z7607 u54 54),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z747 u16 16),(R Z4905 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7667 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z176,Z3978,Z176,Z176⟩,⟨(R (R (R u22 Z1116 22) u24 24) u30 30),Z5118,(R (R (R u22 Z1116 22) u24 24) u30 30),(R (R (R u22 Z1116 22) u24 24) u30 30)⟩,⟨Z1861,(R (R Z6935 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u49 Z2589 49),(R Z7824 u54 54),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z366,Z4172,Z366,Z366⟩,⟨Z1352,(R Z5403 u84 84),Z1352,Z1352⟩,⟨(R u56 (R u39 Z2040 39) 56),Z7343,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,(R u127 Z3037 127)⟩,⟨⟨Z545,Z4604,Z545,Z545⟩,⟨(R (R Z1465 u84 84) u124 124),Z6126,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2231,(R (R Z7464 u16 16) u80 80),Z2231,Z2231⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3726,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4938 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1782 39),Z6804,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2467,(R Z7704 u64 64),Z2467,Z2467⟩⟩,⟨⟨(R u65 Z232 65),Z4030,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z5178,Z1181,Z1181⟩,⟨Z1924,(R (R Z7071 u16 16) u80 80),Z1924,Z1924⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨(R Z400 u80 80),Z4235,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1389,Z5554,Z1389,Z1389⟩,⟨Z2083,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2083,Z2083⟩,(R u60 Z3072 60)⟩,⟨⟨Z565,Z4756,Z565,Z565⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6321 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 Z2262 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3773,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z959,Z4986,Z959,Z959⟩,⟨Z1824,(R (R Z6828 u24 24) u64 64),Z1824,Z1824⟩,⟨(R u113 Z2509 113),Z7734,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z291,Z4082,Z291,Z291⟩,⟨(R (R Z1251 u86 86) u120 120),Z5242,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z1966,Z7137,Z1966,Z1966⟩,(R Z2731 u125 125)⟩,⟨⟨Z486,Z4430,Z486,Z486⟩,⟨Z1410,Z5654,Z1410,Z1410⟩,⟨(R u106 Z2177 106),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z595,(R Z4789 u84 84),Z595,Z595⟩,⟨(R u93 Z1590 93),(R Z6466 u24 24),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2302 45),(R Z7552 u54 54),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3542⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨Z1003,Z5061,Z1003,Z1003⟩,⟨Z1845,(R Z6851 u54 54),Z1845,Z1845⟩,⟨(R u49 Z2532 49),(R Z7777 u54 54),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z329,Z4139,Z329,Z329⟩,⟨Z1321,(R Z5335 u84 84),Z1321,Z1321⟩,⟨(R u39 Z1996 39),(R (R Z7286 u54 54) u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R u56 (R (R Z2864 u24 24) u54 54) 56) u64 64)⟩,⟨⟨Z506,Z4515,Z506,Z506⟩,⟨Z1427,Z5774,Z1427,Z1427⟩,⟨Z2204,(R (R Z7446 u16 16) u80 80),Z2204,Z2204⟩,Z3339⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4838,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1645,(R Z6670 u64 64),Z1645,Z1645⟩,⟨(R u45 Z2331 45),(R Z7622 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z4849,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1655 u80 80),Z6735,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7640 u24 24),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z159,Z3874,Z159,Z159⟩,⟨(R Z1014 u24 24),Z5068,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1850,(R Z6858 u54 54),Z1850,Z1850⟩,⟨(R u113 Z2553 113),(R Z7788 u54 54),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z343,Z4150,Z343,Z343⟩,⟨(R Z1329 u30 30),(R Z5353 u84 84),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u39 Z2002 39),(R (R Z7299 u16 16) u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z522,Z4536,Z522,Z522⟩,⟨(R u60 Z1432 60),Z5986,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2213,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2213,Z2213⟩,Z3359⟩⟩,⟨⟨⟨Z35,Z3680,Z35,Z35⟩,⟨(R Z772 u80 80),Z4915,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1736 u42 42),(R (R Z6786 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u109 Z2412 109),(R Z7676 u24 24),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3994,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1167,Z5132,Z1167,Z1167⟩,⟨Z1866,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1866,Z1866⟩,⟨(R u113 Z2604 113),(R (R Z7845 u54 54) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4206,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1357,Z5523,Z1357,Z1357⟩,⟨(R u56 Z2047 56),(R (R Z7398 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3045⟩,⟨⟨Z551,Z4737,Z551,Z551⟩,⟨(R u29 Z1478 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2237,(R (R Z7471 u16 16) u80 80),Z2237,Z2237⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,(R Z4946 u84 84),Z907,Z907⟩,⟨(R Z1812 u103 103),Z6811,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2478,Z7715,Z2478,Z2478⟩⟩,⟨⟨(R u22 Z255 22),Z4052,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1190,(R Z5203 u84 84),Z1190,Z1190⟩,⟨(R Z1949 u54 54),(R (R Z7076 u16 16) u80 80),(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨(R u1 Z408 1),(R Z4294 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,Z5598,Z1394,Z1394⟩,⟨(R u109 Z2121 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z574,Z4763,Z574,Z574⟩,⟨Z1553,(R (R Z6334 u16 16) u80 80),Z1553,Z1553⟩,⟨Z2273,Z7494,Z2273,Z2273⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z983 u84 84),Z5002,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1829,(R Z6838 u64 64),Z1829,Z1829⟩,⟨(R u113 Z2514 113),Z7742,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z299 u86 86),Z4100,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u29 Z1260 29),Z5258,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1972,Z7159,Z1972,Z1972⟩,(R (R (R Z2786 u86 86) u120 120) u126 126)⟩,⟨⟨(R u106 Z495 106),Z4451,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1415,Z5667,Z1415,Z1415⟩,⟨(R u106 Z2183 106),(R (R Z7435 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3317⟩,⟨⟨Z606,Z4815,Z606,Z606⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6510,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2314 109),(R Z7572 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z719 u80 80),Z4859,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1659,Z6765,Z1659,Z1659⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7645 u24 24),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z163,Z3878,Z163,Z163⟩,⟨(R u29 (R u22 Z1050 22) 29),(R Z5079 u84 84),(R u29 (R u22 Z1050 22) 29),(R u29 (R u22 Z1050 22) 29)⟩,⟨Z1854,(R Z6869 u54 54),Z1854,Z1854⟩,⟨(R u113 Z2557 113),(R (R Z7811 u54 54) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4155,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1337,(R Z5364 u84 84),Z1337,Z1337⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z7305 u16 16) u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z534,Z4568,Z534,Z534⟩,⟨Z1445,Z6014,Z1445,Z1445⟩,⟨Z2218,(R (R (R Z7456 u16 16) u54 54) u80 80),Z2218,Z2218⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z830,Z4924,Z830,Z830⟩,⟨(R u106 Z1752 106),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2435,(R (R Z7684 u24 24) u64 64),Z2435,Z2435⟩⟩,⟨⟨(R Z192 u84 84),Z4006,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1172 u24 24),Z5142,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1870,(R Z7011 u54 54),Z1870,Z1870⟩,(R u113 Z2614 113)⟩,⟨⟨Z385,Z4215,Z385,Z385⟩,⟨Z1368,Z5533,Z1368,Z1368⟩,⟨Z2069,(R (R Z7403 u16 16) u80 80),Z2069,Z2069⟩,(R u60 Z3056 60)⟩,⟨⟨Z558,Z4741,Z558,Z558⟩,⟨(R u93 Z1486 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,(R (R Z7476 u16 16) u80 80),Z2241,Z2241⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z932 u84 84) u86 86),Z4973,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R Z1817 u103 103),(R Z6817 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2485 u80 80),Z7721,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u22 Z267 22),Z4066,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1197,Z5225,Z1197,Z1197⟩,⟨Z1956,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1956,Z1956⟩,(R (R Z2705 u54 54) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4398,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z5608,Z1401,Z1401⟩,⟨(R u106 Z2166 106),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62)⟩,⟨⟨Z585,Z4774,Z585,Z585⟩,⟨(R u29 Z1564 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u106 Z2283 106),(R Z7501 u24 24),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3831,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z988,Z5015,Z988,Z988⟩,⟨Z1833,Z6842,Z1833,Z1833⟩,⟨(R u113 Z2518 113),(R Z7753 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4122,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1292 93),Z5271,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R (R Z7192 u16 16) u80 80),Z1976,Z1976⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨Z499,Z4474,Z499,Z499⟩,⟨Z1419,Z5708,Z1419,Z1419⟩,⟨(R u106 Z2187 106),(R (R (R Z7439 u16 16) u54 54) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3325⟩,⟨⟨(R Z613 u80 80),Z4821,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z6546,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2319 109),(R Z7583 u54 54),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3652,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z724,Z4871,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6773,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2383 45),(R Z7654 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z167,Z3903,Z167,Z167⟩,⟨(R u93 Z1088 93),Z5109,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1858,(R (R Z6877 u54 54) u64 64),Z1858,Z1858⟩,⟨(R u49 Z2579 49),Z7820,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z354,Z4168,Z354,Z354⟩,⟨Z1347,(R Z5376 u84 84),Z1347,Z1347⟩,⟨(R u39 Z2037 39),Z7326,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z542,Z4599,Z542,Z542⟩,⟨(R Z1462 u124 124),Z6078,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2225,(R (R Z7461 u16 16) u80 80),Z2225,Z2225⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4928,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1761,Z6799,Z1761,Z1761⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7696 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4015,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1178,Z5152,Z1178,Z1178⟩,⟨(R u109 Z1906 109),(R (R Z7068 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2628⟩,⟨⟨Z392,Z4231,Z392,Z392⟩,⟨Z1382,Z5545,Z1382,Z1382⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7407 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u60 Z3066 60)⟩,⟨⟨Z562,Z4751,Z562,Z562⟩,⟨(R u93 Z1491 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2251,(R (R (R Z7481 u16 16) u54 54) u80 80),Z2251,Z2251⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z941,Z4981,Z941,Z941⟩,⟨Z1821,(R Z6822 u24 24),Z1821,Z1821⟩,⟨(R u113 Z2506 113),(R (R Z7726 u54 54) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z284,Z4075,Z284,Z284⟩,⟨Z1235,Z5237,Z1235,Z1235⟩,⟨Z1962,(R Z7110 u24 24),Z1962,Z1962⟩,(R u113 Z2719 113)⟩,⟨⟨Z471,Z4423,Z471,Z471⟩,⟨Z1407,Z5620,Z1407,Z1407⟩,⟨(R u106 Z2174 106),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u127 Z3246 127)⟩,⟨⟨(R Z591 u16 16),(R Z4785 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1581 93),Z6386,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2298 45),(R Z7517 u54 54),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z997,(R Z5057 u84 84),Z997,Z997⟩,⟨Z1837,Z6848,Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z7770,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u39 Z319 39),(R Z4127 u84 84),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1311,Z5298,Z1311,Z1311⟩,⟨(R u39 Z1987 39),(R (R (R Z7197 u16 16) u54 54) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u56 Z2846 56)⟩,⟨⟨(R u106 Z503 106),Z4495,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1424,Z5720,Z1424,Z1424⟩,⟨Z2198,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2198,Z2198⟩,Z3333⟩,⟨⟨Z618,Z4829,Z618,Z618⟩,⟨Z1637,Z6658,Z1637,Z1637⟩,⟨(R u109 Z2326 109),Z7612,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3660,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z748 u16 16),Z4907,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6782 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2395 45),(R (R Z7668 u24 24) u54 54),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z178,Z3979,Z178,Z178⟩,⟨(R (R (R (R u22 Z1117 22) u24 24) u30 30) u54 54),Z5121,(R (R (R (R u22 Z1117 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1117 22) u24 24) u30 30) u54 54)⟩,⟨Z1862,(R (R Z6939 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u49 Z2590 49),Z7830,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4190 u84 84),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1353,Z5510,Z1353,Z1353⟩,⟨(R u56 Z2042 56),Z7370,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u127 Z3038 127)⟩,⟨⟨Z546,Z4674,Z546,Z546⟩,⟨(R u29 Z1473 29),Z6146,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2232,(R (R Z7466 u16 16) u80 80),Z2232,Z2232⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4939 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1783 39),(R Z6805 u64 64),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2469,Z7706,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z233 65),Z4031,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1182,(R Z5194 u84 84),Z1182,Z1182⟩,⟨Z1937,(R (R Z7072 u16 16) u80 80),Z1937,Z1937⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨(R Z401 u80 80),(R Z4258 u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1390,Z5572,Z1390,Z1390⟩,⟨(R u45 Z2095 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z567,Z4757,Z567,Z567⟩,⟨(R u93 Z1527 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2264 u42 42),(R (R Z7486 u16 16) u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z960,Z4991,Z960,Z960⟩,⟨Z1825,Z6829,Z1825,Z1825⟩,⟨(R u113 Z2510 113),Z7735,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4083,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1252 u84 84) u120 120),Z5247,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1967,Z7138,Z1967,Z1967⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z488,Z4431,Z488,Z488⟩,⟨Z1411,Z5657,Z1411,Z1411⟩,⟨(R u106 Z2178 106),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z599,(R Z4790 u84 84),Z599,Z599⟩,⟨(R u93 Z1591 93),(R Z6470 u24 24),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2303 45),Z7555,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3563⟩⟩,⟨⟨⟨Z146,Z3864,Z146,Z146⟩,⟨Z1004,Z5062,Z1004,Z1004⟩,⟨Z1846,Z6852,Z1846,Z1846⟩,⟨(R u113 Z2549 113),Z7780,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z331,Z4142,Z331,Z331⟩,⟨Z1322,(R Z5341 u84 84),Z1322,Z1322⟩,⟨(R u39 Z1998 39),(R (R Z7294 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z512,Z4516,Z512,Z512⟩,⟨(R u60 Z1428 60),(R (R Z5970 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2209,(R (R Z7447 u16 16) u80 80),Z2209,Z2209⟩,Z3341⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4839,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1647,Z6724,Z1647,Z1647⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7626 u54 54) u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4850,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1656 u80 80),Z6742,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z7641 u24 24),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z160,Z3875,Z160,Z160⟩,⟨(R Z1015 u24 24),(R Z5076 u84 84),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1851,Z6863,Z1851,Z1851⟩,⟨(R u113 Z2554 113),Z7797,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z347,Z4151,Z347,Z347⟩,⟨(R Z1330 u30 30),(R Z5354 u84 84),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u39 Z2003 39),(R (R Z7300 u16 16) u80 80),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R Z2942 u125 125)⟩,⟨⟨Z528,Z4555,Z528,Z528⟩,⟨(R u60 Z1433 60),Z5998,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2214,(R (R Z7453 u16 16) u80 80),Z2214,Z2214⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z773 u80 80),Z4916,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1737 u42 42),(R (R Z6787 u16 16) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7677 u24 24) u64 64),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z189,Z3998,Z189,Z189⟩,⟨(R Z1169 u24 24),Z5133,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1867,(R Z6954 u54 54),Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R (R Z7847 u54 54) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z380,Z4207,Z380,Z380⟩,⟨Z1358,Z5526,Z1358,Z1358⟩,⟨(R u56 Z2049 56),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R Z3049 u124 124)⟩,⟨⟨Z555,Z4738,Z555,Z555⟩,⟨(R (R (R u29 Z1483 29) u30 30) u61 61),Z6238,(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R (R u29 Z1483 29) u30 30) u61 61)⟩,⟨Z2238,(R (R Z7472 u16 16) u80 80),Z2238,Z2238⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z929,(R Z4947 u84 84),Z929,Z929⟩,⟨(R Z1813 u103 103),Z6812,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2482,Z7716,Z2482,Z2482⟩⟩,⟨⟨(R u22 Z261 22),Z4054,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1193,Z5222,Z1193,Z1193⟩,⟨Z1951,(R (R (R Z7077 u16 16) u54 54) u80 80),Z1951,Z1951⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z4296 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,Z5599,Z1395,Z1395⟩,⟨(R u109 Z2122 109),(R (R (R Z7418 u16 16) u54 54) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z579,Z4770,Z579,Z579⟩,⟨(R u29 Z1554 29),(R (R Z6338 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2275,Z7495,Z2275,Z2275⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z984 u84 84),Z5003,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1830,Z6839,Z1830,Z1830⟩,⟨(R u113 Z2515 113),(R Z7743 u54 54),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z4102,Z300,Z300⟩,⟨(R u93 Z1281 93),Z5259,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,(R (R Z7166 u54 54) u64 64),Z1973,Z1973⟩,Z2787⟩,⟨⟨Z496,Z4452,Z496,Z496⟩,⟨Z1416,Z5674,Z1416,Z1416⟩,⟨(R u106 Z2184 106),(R (R Z7436 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3319⟩,⟨⟨Z607,Z4816,Z607,Z607⟩,⟨Z1606,Z6518,Z1606,Z1606⟩,⟨(R u109 Z2315 109),(R (R Z7573 u24 24) u54 54),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z720 u80 80),Z4862,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6766,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z7646 u24 24),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z164,Z3879,Z164,Z164⟩,⟨(R u29 (R u22 Z1051 22) 29),(R Z5083 u84 84),(R u29 (R u22 Z1051 22) 29),(R u29 (R u22 Z1051 22) 29)⟩,⟨Z1855,Z6870,Z1855,Z1855⟩,⟨(R u113 Z2558 113),(R Z7816 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4156,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1344,(R Z5367 u84 84),Z1344,Z1344⟩,⟨(R u39 Z2034 39),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z536,Z4569,Z536,Z536⟩,⟨Z1451,Z6018,Z1451,Z1451⟩,⟨Z2220,(R (R Z7458 u16 16) u80 80),Z2220,Z2220⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4925,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 Z1753 106),Z6793,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2456 u64 64),(R (R Z7687 u24 24) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z193 u84 84),Z4007,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1173 u24 24),Z5143,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1871,(R (R Z7030 u54 54) u64 64),Z1871,Z1871⟩,(R u113 Z2615 113)⟩,⟨⟨Z386,Z4216,Z386,Z386⟩,⟨Z1374,Z5536,Z1374,Z1374⟩,⟨Z2071,(R (R Z7404 u16 16) u80 80),Z2071,Z2071⟩,(R u60 Z3060 60)⟩,⟨⟨Z559,Z4742,Z559,Z559⟩,⟨(R u93 Z1487 93),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2242,(R (R Z7477 u16 16) u80 80),Z2242,Z2242⟩,Z3463⟩⟩,⟨⟨⟨Z87,Z3760,Z87,Z87⟩,⟨(R Z933 u84 84),Z4974,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1818,(R Z6818 u24 24),Z1818,Z1818⟩,⟨(R Z2486 u80 80),(R Z7722 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z275,Z4070,Z275,Z275⟩,⟨Z1198,Z5229,Z1198,Z1198⟩,⟨Z1957,Z7082,Z1957,Z1957⟩,(R u113 Z2708 113)⟩,⟨⟨Z455,Z4402,Z455,Z455⟩,⟨Z1402,Z5611,Z1402,Z1402⟩,⟨(R u106 Z2170 106),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3242 127)⟩,⟨⟨(R Z586 u16 16),Z4775,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1565 29),Z6350,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2286,(R Z7506 u24 24),Z2286,Z2286⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z991,Z5016,Z991,Z991⟩,⟨Z1834,(R Z6843 u54 54),Z1834,Z1834⟩,⟨(R u113 Z2519 113),(R Z7754 u54 54),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u39 Z315 39),Z4123,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1304,Z5272,Z1304,Z1304⟩,⟨(R u39 Z1980 39),(R (R Z7194 u16 16) u80 80),(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R u127 Z2828 127)⟩,⟨⟨(R u106 Z500 106),Z4476,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u60 Z1420 60),Z5711,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2188 106),(R (R Z7440 u16 16) u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3327⟩,⟨⟨(R Z614 u80 80),Z4826,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z6578,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2321 109),(R Z7587 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z745 u16 16),Z4889,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6779 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7659 u24 24) u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z172,Z3974,Z172,Z172⟩,⟨(R Z1091 u86 86),Z5110,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1859,(R (R Z6932 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u49 Z2587 49),Z7821,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z357,Z4170,Z357,Z357⟩,⟨Z1348,(R Z5377 u84 84),Z1348,Z1348⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z7338 u24 24) u54 54),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,Z2999⟩,⟨⟨Z543,Z4602,Z543,Z543⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z6110 u16 16) u80 80),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2229,(R (R Z7462 u16 16) u80 80),Z2229,Z2229⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4931,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z6800,Z1765,Z1765⟩,⟨(R (R Z2461 u16 16) u64 64),Z7699,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z4027,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1179,Z5159,Z1179,Z1179⟩,⟨(R u109 Z1917 109),(R (R Z7069 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨Z395,Z4232,Z395,Z395⟩,⟨Z1383,Z5546,Z1383,Z1383⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7409 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u60 Z3067 60)⟩,⟨⟨Z563,(R Z4752 u84 84),Z563,Z563⟩,⟨(R u93 Z1493 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2252 60),(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z957,Z4982,Z957,Z957⟩,⟨Z1822,(R Z6823 u24 24),Z1822,Z1822⟩,⟨(R u113 Z2507 113),Z7730,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z286,Z4078,Z286,Z286⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),Z5238,(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R (R Z1249 u84 84) u86 86) u120 120)⟩,⟨Z1963,(R (R Z7113 u24 24) u54 54),Z1963,Z1963⟩,(R u113 Z2720 113)⟩,⟨⟨Z480,Z4426,Z480,Z480⟩,⟨Z1408,Z5638,Z1408,Z1408⟩,⟨(R u106 Z2175 106),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z593,(R Z4787 u84 84),Z593,Z593⟩,⟨(R u93 Z1582 93),Z6406,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2299 45),(R Z7526 u54 54),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z998,Z5059,Z998,Z998⟩,⟨Z1838,Z6849,Z1838,Z1838⟩,⟨(R u49 Z2530 49),(R Z7771 u54 54),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u39 Z320 39),Z4134,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1315,(R Z5329 u84 84),Z1315,Z1315⟩,⟨(R u39 Z1989 39),(R (R Z7200 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩,⟨⟨(R u106 Z504 106),Z4513,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1425,Z5755,Z1425,Z1425⟩,⟨Z2199,(R (R Z7444 u16 16) u80 80),Z2199,Z2199⟩,Z3335⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4832,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1641,Z6662,Z1641,Z1641⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7618 u54 54),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z750,Z4910,Z750,Z750⟩,⟨Z1712,(R (R Z6783 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7669 u24 24),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z180,Z3982,Z180,Z180⟩,⟨(R (R (R (R u22 Z1119 22) u24 24) u30 30) u54 54),Z5122,(R (R (R (R u22 Z1119 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1119 22) u24 24) u30 30) u54 54)⟩,⟨Z1863,(R (R Z6940 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u49 Z2591 49),(R Z7834 u54 54),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4191 u84 84),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1354,Z5511,Z1354,Z1354⟩,⟨(R u56 Z2044 56),(R Z7372 u54 54),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u127 Z3042 127)⟩,⟨⟨Z547,Z4675,Z547,Z547⟩,⟨(R u29 Z1474 29),(R (R Z6173 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2233,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2233,Z2233⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,(R Z4940 u84 84),Z883,Z883⟩,⟨Z1789,(R Z6806 u24 24),Z1789,Z1789⟩,⟨Z2472,(R Z7707 u54 54),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z239 65),Z4032,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1184,(R Z5195 u84 84),Z1184,Z1184⟩,⟨(R Z1945 u54 54),(R (R Z7073 u16 16) u80 80),(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u60 Z2648 60)⟩,⟨⟨(R Z403 u80 80),(R Z4270 u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1391,Z5587,Z1391,Z1391⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z7414 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z568,Z4758,Z568,Z568⟩,⟨(R u93 Z1529 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u106 Z2269 106),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3801,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z962,Z4992,Z962,Z962⟩,⟨Z1826,Z6831,Z1826,Z1826⟩,⟨(R u113 Z2511 113),(R Z7736 u54 54),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4084,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R (R Z1253 u84 84) u86 86) u120 120),Z5248,(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R (R Z1253 u84 84) u86 86) u120 120)⟩,⟨Z1968,(R Z7151 u64 64),Z1968,Z1968⟩,(R (R (R Z2782 u86 86) u120 120) u126 126)⟩,⟨⟨(R u106 Z489 106),Z4435,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1412,Z5658,Z1412,Z1412⟩,⟨(R u106 Z2179 106),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z600,(R Z4794 u84 84),Z600,Z600⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6494,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2306 45),(R Z7556 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3564⟩⟩,⟨⟨⟨Z147,Z3866,Z147,Z147⟩,⟨Z1005,Z5063,Z1005,Z1005⟩,⟨Z1847,(R Z6855 u64 64),Z1847,Z1847⟩,⟨(R u113 Z2550 113),(R Z7781 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z332,Z4143,Z332,Z332⟩,⟨Z1323,(R Z5342 u84 84),Z1323,Z1323⟩,⟨(R u39 Z1999 39),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R (R u56 (R (R Z2866 u24 24) u54 54) 56) u64 64)⟩,⟨⟨Z517,Z4519,Z517,Z517⟩,⟨(R u60 Z1429 60),Z5974,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2210,(R (R (R Z7448 u16 16) u54 54) u80 80),Z2210,Z2210⟩,Z3351⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4840,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1650,Z6725,Z1650,Z1650⟩,⟨(R u45 Z2333 45),(R Z7636 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z696 u30 30),Z4853,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1657 u80 80),(R (R Z6749 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2357 109),(R (R Z7642 u24 24) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z161,Z3876,Z161,Z161⟩,⟨Z1042,(R Z5077 u84 84),Z1042,Z1042⟩,⟨Z1852,(R Z6864 u54 54),Z1852,Z1852⟩,⟨(R u113 Z2555 113),(R Z7803 u54 54),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4152,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1335,(R Z5358 u84 84),Z1335,Z1335⟩,⟨Z2030,(R (R Z7301 u16 16) u80 80),Z2030,Z2030⟩,Z2946⟩,⟨⟨Z531,Z4556,Z531,Z531⟩,⟨Z1440,Z6002,Z1440,Z1440⟩,⟨Z2215,(R (R Z7454 u16 16) u80 80),Z2215,Z2215⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z774 u80 80),(R Z4921 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u106 Z1749 106),(R (R (R Z6788 u16 16) u54 54) u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u109 Z2421 109),(R (R Z7679 u24 24) u54 54),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3999,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1170 u24 24),Z5138,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1868,(R (R Z6977 u24 24) u54 54),Z1868,Z1868⟩,(R u113 Z2612 113)⟩,⟨⟨Z382,Z4209,Z382,Z382⟩,⟨Z1359,Z5527,Z1359,Z1359⟩,⟨(R u56 Z2050 56),(R (R Z7400 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u60 Z3054 60)⟩,⟨⟨Z556,Z4739,Z556,Z556⟩,⟨(R u93 Z1484 93),Z6270,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2239,(R (R (R Z7473 u16 16) u64 64) u80 80),Z2239,Z2239⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z930 u84 84) u86 86),Z4969,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R Z1814 u103 103),(R Z6813 u54 54),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2483 u80 80),(R Z7718 u54 54),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z262,Z4055,Z262,Z262⟩,⟨Z1195,Z5223,Z1195,Z1195⟩,⟨Z1953,(R (R Z7078 u16 16) u80 80),Z1953,Z1953⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨(R u65 Z441 65),Z4374,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,Z5602,Z1396,Z1396⟩,⟨(R u106 Z2164 106),(R (R Z7421 u16 16) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z580,Z4771,Z580,Z580⟩,⟨(R u29 Z1555 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u106 Z2279 106),(R Z7496 u54 54),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z985 u84 84),Z5006,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1831,Z6840,Z1831,Z1831⟩,⟨(R u113 Z2516 113),Z7748,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z308,Z4103,Z308,Z308⟩,⟨(R u93 Z1286 93),Z5262,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,(R (R Z7173 u16 16) u80 80),Z1974,Z1974⟩,(R u56 (R u39 Z2790 39) 56)⟩,⟨⟨Z497,Z4470,Z497,Z497⟩,⟨(R u60 Z1417 60),Z5675,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2185 106),(R (R Z7437 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3320⟩,⟨⟨Z611,Z4817,Z611,Z611⟩,⟨(R (R (R Z1627 u16 16) u24 24) u30 30),Z6522,(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,⟨(R u109 Z2317 109),(R (R Z7577 u24 24) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z721 u80 80),Z4863,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6769,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2364 109),(R (R Z7651 u24 24) u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z165,Z3881,Z165,Z165⟩,⟨(R u93 Z1082 93),Z5104,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,Z6872,Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R Z7818 u54 54),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4166,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1345,(R Z5368 u84 84),Z1345,Z1345⟩,⟨(R u39 Z2035 39),Z7307,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u106 Z2982 106)⟩,⟨⟨Z539,Z4571,Z539,Z539⟩,⟨(R Z1460 u84 84),(R (R Z6042 u16 16) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2223,(R (R Z7459 u16 16) u80 80),Z2223,Z2223⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4926,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u106 Z1755 106),(R Z6794 u24 24),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7689,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z4008,Z194,Z194⟩,⟨Z1175,Z5148,Z1175,Z1175⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7038 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2616 113)⟩,⟨⟨Z389,Z4218,Z389,Z389⟩,⟨Z1380,Z5537,Z1380,Z1380⟩,⟨Z2074,(R (R Z7405 u16 16) u80 80),Z2074,Z2074⟩,(R u60 Z3061 60)⟩,⟨⟨Z560,Z4745,Z560,Z560⟩,⟨(R u93 Z1489 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2248 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3464⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,⟨(R Z934 u86 86),Z4979,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1819,(R Z6819 u24 24),Z1819,Z1819⟩,⟨(R Z2487 u80 80),(R Z7723 u54 54),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z277,Z4071,Z277,Z277⟩,⟨Z1199,Z5230,Z1199,Z1199⟩,⟨Z1960,Z7089,Z1960,Z1960⟩,(R u113 Z2713 113)⟩,⟨⟨Z459,Z4403,Z459,Z459⟩,⟨Z1403,Z5612,Z1403,Z1403⟩,⟨(R u106 Z2171 106),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3243 127)⟩,⟨⟨(R Z588 u16 16),Z4778,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1567 29),Z6358,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2293 u124 124),(R (R Z7507 u24 24) u54 54),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z992,Z5024,Z992,Z992⟩,⟨Z1835,Z6846,Z1835,Z1835⟩,⟨(R u113 Z2521 113),(R Z7758 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 Z316 39),Z4124,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1307,Z5279,Z1307,Z1307⟩,⟨(R u39 Z1983 39),(R (R Z7195 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u127 Z2831 127)⟩,⟨⟨(R u106 Z501 106),Z4479,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u60 Z1422 60),Z5712,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2189,(R (R Z7441 u16 16) u80 80),Z2189,Z2189⟩,Z3328⟩,⟨⟨(R Z616 u80 80),Z4827,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6606,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2322 109),Z7606,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),Z4904,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6780 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2386 45),(R (R Z7662 u24 24) u54 54),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z174,Z3975,Z174,Z174⟩,⟨(R u22 Z1101 22),Z5117,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1860,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1860,Z1860⟩,⟨(R u49 Z2588 49),(R Z7822 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z360,Z4171,Z360,Z360⟩,⟨Z1349,(R Z5385 u84 84),Z1349,Z1349⟩,⟨(R u39 Z2039 39),(R Z7341 u24 24),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u60 Z3009 60)⟩,⟨⟨Z544,Z4603,Z544,Z544⟩,⟨(R (R Z1464 u84 84) u124 124),Z6114,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2230,(R (R (R Z7463 u16 16) u54 54) u80 80),Z2230,Z2230⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4932,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 Z1770 39),(R Z6801 u54 54),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2466,(R Z7700 u54 54),Z2466,Z2466⟩⟩,⟨⟨(R u65 Z227 65),Z4028,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1180,Z5160,Z1180,Z1180⟩,⟨(R Z1920 u103 103),(R (R (R Z7070 u16 16) u24 24) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨Z398,Z4234,Z398,Z398⟩,⟨Z1388,Z5553,Z1388,Z1388⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u60 Z3068 60)⟩,⟨⟨Z564,Z4754,Z564,Z564⟩,⟨(R u93 Z1496 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2261 60),(R (R Z7484 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z958,Z4985,Z958,Z958⟩,⟨Z1823,(R (R Z6824 u24 24) u54 54),Z1823,Z1823⟩,⟨(R u113 Z2508 113),Z7733,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z288,Z4079,Z288,Z288⟩,⟨(R (R (R Z1250 u84 84) u86 86) u120 120),Z5241,(R (R (R Z1250 u84 84) u86 86) u120 120),(R (R (R Z1250 u84 84) u86 86) u120 120)⟩,⟨Z1964,(R (R Z7117 u24 24) u64 64),Z1964,Z1964⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z483 u42 42),Z4427,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1409,Z5653,Z1409,Z1409⟩,⟨(R u106 Z2176 106),(R (R (R (R Z7429 u16 16) u24 24) u54 54) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z594,(R Z4788 u84 84),Z594,Z594⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6426,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2301 45),Z7546,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3540⟩⟩,⟨⟨⟨Z139,Z3862,Z139,Z139⟩,⟨Z999,Z5060,Z999,Z999⟩,⟨Z1839,Z6850,Z1839,Z1839⟩,⟨(R u49 Z2531 49),Z7776,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z328,Z4138,Z328,Z328⟩,⟨Z1316,(R Z5331 u84 84),Z1316,Z1316⟩,⟨(R u39 Z1990 39),(R Z7278 u54 54),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R (R u56 (R (R Z2862 u24 24) u54 54) 56) u64 64)⟩,⟨⟨(R u106 Z505 106),Z4514,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u60 Z1426 60),Z5756,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2203,(R (R Z7445 u16 16) u80 80),Z2203,Z2203⟩,Z3337⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4833,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1643,Z6666,Z1643,Z1643⟩,⟨Z2329,Z7621,Z2329,Z2329⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z768,Z4911,Z768,Z768⟩,⟨(R Z1734 u42 42),(R (R Z6784 u16 16) u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u109 Z2409 109),(R Z7671 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z182,Z3983,Z182,Z182⟩,⟨(R (R (R (R u22 Z1121 22) u24 24) u30 30) u54 54),Z5127,(R (R (R (R u22 Z1121 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1121 22) u24 24) u30 30) u54 54)⟩,⟨Z1864,(R (R (R Z6941 u16 16) u54 54) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2602 113),(R (R Z7836 u54 54) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4202,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1355,Z5516,Z1355,Z1355⟩,⟨Z2045,(R Z7382 u64 64),Z2045,Z2045⟩,(R u127 Z3043 127)⟩,⟨⟨Z548,Z4733,Z548,Z548⟩,⟨(R u29 Z1475 29),Z6190,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2235,(R (R Z7468 u16 16) u80 80),Z2235,Z2235⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z894 22),(R Z4941 u84 84),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1800,Z6807,Z1800,Z1800⟩,⟨Z2473,Z7712,Z2473,Z2473⟩⟩,⟨⟨Z244,Z4050,Z244,Z244⟩,⟨Z1186,(R Z5198 u84 84),Z1186,Z1186⟩,⟨Z1946,(R (R Z7074 u16 16) u80 80),Z1946,Z1946⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R Z404 u80 80),(R Z4275 u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1392,Z5588,Z1392,Z1392⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z7415 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z569,Z4759,Z569,Z569⟩,⟨(R u93 Z1532 93),(R (R (R Z6329 u16 16) u54 54) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u106 Z2270 106),(R Z7489 u24 24),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z979,Z4993,Z979,Z979⟩,⟨Z1827,Z6833,Z1827,Z1827⟩,⟨(R u113 Z2512 113),(R Z7740 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z297 u86 86),Z4087,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1254,Z5252,Z1254,Z1254⟩,⟨Z1969,(R Z7157 u64 64),Z1969,Z1969⟩,(R (R Z2783 u86 86) u120 120)⟩,⟨⟨Z491,Z4446,Z491,Z491⟩,⟨Z1413,Z5663,Z1413,Z1413⟩,⟨(R u106 Z2180 106),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u127 Z3300 127)⟩,⟨⟨Z601,Z4813,Z601,Z601⟩,⟨(R u93 Z1593 93),Z6502,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7560 u54 54) u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3566⟩⟩,⟨⟨⟨Z148,Z3868,Z148,Z148⟩,⟨Z1009,Z5064,Z1009,Z1009⟩,⟨Z1848,Z6856,Z1848,Z1848⟩,⟨(R u113 Z2551 113),(R Z7782 u54 54),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z334,Z4147,Z334,Z334⟩,⟨Z1327,(R Z5347 u84 84),Z1327,Z1327⟩,⟨(R u39 Z2000 39),(R (R Z7296 u16 16) u80 80),(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u49 Z2901 49)⟩,⟨⟨Z518,Z4531,Z518,Z518⟩,⟨Z1430,Z5978,Z1430,Z1430⟩,⟨Z2211,(R (R Z7450 u16 16) u80 80),Z2211,Z2211⟩,Z3352⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4843,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1653 u80 80),(R (R Z6733 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7637 u24 24),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29545 ok29545)
