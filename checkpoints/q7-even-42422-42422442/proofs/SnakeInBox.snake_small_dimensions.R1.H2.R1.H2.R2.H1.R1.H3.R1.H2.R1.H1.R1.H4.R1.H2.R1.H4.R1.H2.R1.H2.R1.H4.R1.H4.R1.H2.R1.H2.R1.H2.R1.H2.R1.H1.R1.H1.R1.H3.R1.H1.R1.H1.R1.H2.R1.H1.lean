import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s38531 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 1153051256106614792) (lf 57349)) (node (lf 855771350710796430) (lf 810740301567524880) (lf 9076770962947600744504) (lf 855771350710796430)) (node (lf 516143) (lf 95668786593838) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 10403086356) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13356032135) (lf 3309933) (lf 130851816718356) (lf 13356032135)) (node (lf 3154485291) (lf 86866250678296) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 7896026214343152943150) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 16846274670) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 25840603750407) (lf 963877533110681628) (lf 17181212708) (lf 25840603750407)) (node (lf 11216124826914795126800) (lf 1080987063388209176) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1513271053890715664) (lf 12885491776) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 140753663541480) (lf 138005084799024) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 98966516703364) (lf 12885426211) (lf 6789149506826970382372) (lf 98966516703364)) (node (lf 1515577) (lf 117658213859356) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 1130534357481406472) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 1099009161364930670) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3178821) (lf 17181016076) (lf 1204363)) (node (lf 10773348923200854310916) (lf 94567664025616) (lf 8560262135479863541828) (lf 10773348923200854310916)) (node (lf 141300197728441) (lf 117659019165768) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 1071941933398343700) (lf 1876069) (lf 1876069))) (node (node (lf 92368171745412) (lf 3416479) (lf 1153030366190682132) (lf 92368171745412)) (node (lf 95119232770189) (lf 94563637493784) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 117659421818926) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1130512369127571492) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 94569275613228) (lf 15570108464) (lf 96217938911367)) (node (lf 31339638464533) (lf 864783497901375516) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 123151745450056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443654324) (lf 140749837656120) (lf 16443654324) (lf 16443654324))) (node (node (lf 118209782210711) (lf 112163272949836) (lf 8781695104366632828964) (lf 118209782210711)) (node (lf 101717040857256) (lf 94568603549726) (lf 101717040857256) (lf 101717040857256)) (node (lf 2056413) (lf 1130494775330652172) (lf 2056413) (lf 2056413)) (node (lf 3490059) (lf 7305577260705321746440) (lf 3490059) (lf 3490059)))) (node (node (node (lf 4630814725) (lf 3342675) (lf 90169483231246) (lf 4630814725)) (node (lf 10847144912193109418018) (lf 7527136352371890192400) (lf 1153055658313941062) (lf 10847144912193109418018)) (node (lf 46734412161093) (lf 8264925065921484406828) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 1130512368188047382) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 1008895936393117712) (lf 738672805482364950) (lf 24740957921293)) (node (lf 61026184060943) (lf 98961684070424) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 112162266251316) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 1130504672680280102) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79724190736521) (lf 963864889196724268) (lf 118760409858116) (lf 79724190736521)) (node (lf 134702322458773) (lf 8264925057125391384604) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 15033172052) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928128694) (lf 140750642962500) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 48932092846089) (lf 16107724912) (lf 882806686598234160) (lf 48932092846089)) (node (lf 1564843) (lf 7527091324072197799966) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1130534357749841932) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 17180983304) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 9076626824669780443150) (lf 4764803079)) (node (lf 92919941079177) (lf 711654505045000216) (lf 1153056760912593012) (lf 92919941079177)) (node (lf 12027736542807803314182) (lf 8265006130714777223212) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 1269808) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293082253) (lf 5637693464) (lf 7305793441184017317910) (lf 95118293082253)) (node (lf 1071961176664260774) (lf 112155286896664) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130855441318030) (lf 1080963973643829302) (lf 130855441318030) (lf 130855441318030)) (node (lf 1974385) (lf 1130538757541249062) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465171) (lf 11678277678) (lf 134154915053656) (lf 29139004465171)) (node (lf 135802102669491) (lf 7527136358968959959068) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106603545) (lf 1130494775062216712) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693417238545760312) (lf 1130531064315183192) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10478164980977407000588) (lf 702640711539064848) (lf 140751984590896) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 8855401012569777553438) (lf 4094009373) (lf 4094009373)) (node (lf 1827031) (lf 1130504671069667342) (lf 1827031) (lf 1827031)) (node (lf 3211559) (lf 9076680864566774104072) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548871) (lf 3359035) (lf 6051207673089068548108) (lf 548871)) (node (lf 8191210140077751713934) (lf 918826692624613392) (lf 1153049060304551992) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 864790095776448564) (lf 12953575583) (lf 12953575583)) (node (lf 1876163) (lf 747682760227078164) (lf 1876163) (lf 1876163))) (node (node (lf 40133852274697) (lf 3309935) (lf 738671705970737172) (lf 40133852274697)) (node (lf 15772000427) (lf 10603446296) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 864786791604420654) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461608) (lf 16846340214) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 87420906365067) (lf 13087506460) (lf 108862791794726) (lf 87420906365067)) (node (lf 3691421747) (lf 6346391615862070296604) (lf 3691421747) (lf 3691421747)) (node (lf 7718215763) (lf 963875879145603136) (lf 7718215763) (lf 7718215763)) (node (lf 16577896691) (lf 1130511270958104632) (lf 16577896691) (lf 16577896691))) (node (node (lf 17044108140551) (lf 112155286896675) (lf 7305739405685070168100) (lf 17044108140551)) (node (lf 35737953558553) (lf 774711505488019486) (lf 35737953558553) (lf 35737953558553)) (node (lf 15034163414) (lf 1130538755527983112) (lf 15034163414) (lf 15034163414)) (node (lf 3227907) (lf 140753461534830) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3342661) (lf 828739301008605196) (lf 1597587)) (node (lf 95119098552453) (lf 7527055287578597376016) (lf 8707908145663846449220) (lf 95119098552453)) (node (lf 140750441922748) (lf 13691584588) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 10403102742) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3441023) (lf 9003056024455457079316) (lf 1006739467)) (node (lf 130304812884133) (lf 810743593928343576) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996997) (lf 100067638165556) (lf 5167996997) (lf 5167996997)) (node (lf 110016382146554406048989228) (lf 1130531060825522212) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6420178585566483398790) (lf 1376419) (lf 16509747248) (lf 6420178585566483398790)) (node (lf 93091568025198314593337364) (lf 963862689703706652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 1080981565829988424) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 972885282054144068) (lf 2023543) (lf 2023543))) (node (node (lf 963870386419851410) (lf 13690830915) (lf 7231952430489609371686) (lf 963870386419851410)) (node (lf 499763) (lf 783713201413275678) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 1130504670935449612) (lf 2056415) (lf 2056415)) (node (lf 3211535) (lf 7231799291609604079624) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 107761669537806) (lf 13221568645)) (node (lf 100617059377319) (lf 918813493921644560) (lf 9076843038133824847960) (lf 100617059377319)) (node (lf 97926681079912863791333380) (lf 7084360466799689891884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1130533258909286422) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932933) (lf 9664225296) (lf 7969732112650693017622) (lf 42333143932933)) (node (lf 61026049777679) (lf 12080021528) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062962225558880396) (lf 12080283700) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584210991) (lf 1130512369261789222) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731948680) (lf 11543273516) (lf 135253084520516) (lf 9731948680)) (node (lf 9002839869819446395028) (lf 810733699665920028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 131956428636256) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913385) (lf 1130531063107223622) (lf 7986913385) (lf 7986913385))) (node (node (lf 10330573028832560971784) (lf 774698303697911824) (lf 140749836845104) (lf 10330573028832560971784)) (node (lf 1466523) (lf 7527136360068471586846) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 1130538755796418572) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 972852292208689160) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3162467) (lf 1153040261392826382) (lf 2617434119)) (node (lf 128104447402121) (lf 819740897712504856) (lf 128104447402121) (lf 128104447402121)) (node (lf 14430036103) (lf 963864884029227052) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 13153894427) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093893) (lf 548888) (lf 1153056754604359702) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 131948912115736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510190665) (lf 8855355989767643299894) (lf 6510190665) (lf 6510190665)) (node (lf 62129856913457) (lf 138001863180336) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46731190542357) (lf 98961684193332) (lf 134155988795496) (lf 46731190542357)) (node (lf 135802102669479) (lf 85767544700956) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 1130504670667014152) (lf 5973401673) (lf 5973401673)) (node (lf 210014640652382) (lf 1130537661385048152) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 103914386137229) (lf 756691608480759824) (lf 140753863868464) (lf 103914386137229)) (node (lf 12685058221) (lf 783720904437121068) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 1130522263255973902) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375405) (lf 8707754990291166740488) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 101164465455116) (lf 1138821)) (node (lf 417827) (lf 6420241635954756255760) (lf 1153055657374416952) (lf 417827)) (node (lf 1581121) (lf 864791195288076342) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 828747553519894548) (lf 1892547) (lf 1892547))) (node (node (lf 9740205143286557491204) (lf 3375481) (lf 7305739396888977145876) (lf 9740205143286557491204)) (node (lf 1417261) (lf 11274879000) (lf 1417261) (lf 1417261)) (node (lf 5973286921) (lf 95663149350958) (lf 5973286921) (lf 5973286921)) (node (lf 131957033566376) (lf 1130494776941264932) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 96216999387271) (lf 864780749256523806) (lf 130853024677926) (lf 96216999387271)) (node (lf 12282405043) (lf 7084261378811794538524) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 8265105220901695832128) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 1130522266074546232) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327059) (lf 5637734467) (lf 7969876235535350530084) (lf 30238650327059)) (node (lf 4362543157) (lf 864783498035593246) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 698139315498287116) (lf 761931) (lf 761931)) (node (lf 3449251) (lf 140753998405750) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 8707691942095406694412) (lf 1409359877)) (node (lf 99517413499013) (lf 810727102596153360) (lf 1153056757691367492) (lf 99517413499013)) (node (lf 581699) (lf 14362673238) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 747682760361295894) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624254603) (lf 878288798419763216) (lf 90170020102166) (lf 13624254603)) (node (lf 1062944631225090188) (lf 963865983540641816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5167947789) (lf 8265006135112823734324) (lf 5167947789) (lf 5167947789)) (node (lf 132507057823949) (lf 1130534359360454692) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140973581) (lf 810742495423397932) (lf 118759604551736) (lf 1140973581)) (node (lf 101716973740181) (lf 774704902646890524) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 13690896460) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974903) (lf 1062957274601717828) (lf 974903) (lf 974903))) (node (node (lf 31337759301653) (lf 688195) (lf 7969876236634862157862) (lf 31337759301653)) (node (lf 417835) (lf 6715425577628246376478) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1130512367516958732) (lf 1728667) (lf 1728667)) (node (lf 3162391) (lf 101164197019656) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 130851414065166) (lf 11074183301)) (node (lf 100617059360903) (lf 918813494458548240) (lf 1153055659521900632) (lf 100617059360903)) (node (lf 125358017388738) (lf 8855247897879028072492) (lf 125358017388738) (lf 125358017388738)) (node (lf 7986815079) (lf 1130537656955863062) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743115) (lf 107212987154456) (lf 7305658333195195957270) (lf 95117487743115)) (node (lf 96218744414351) (lf 963870381587218456) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681671) (lf 131953475846196) (lf 16040681671) (lf 16040681671)) (node (lf 16175194347) (lf 1130531060959739942) (lf 16175194347) (lf 16175194347))) (node (node (lf 10134659219) (lf 819750794189783086) (lf 129755660517446) (lf 10134659219)) (node (lf 31339772698647) (lf 8855247889082935050268) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 698139315229851656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815033) (lf 1130534361642156102) (lf 7986815033) (lf 7986815033))) (node (node (lf 221203) (lf 918813493921251344) (lf 1071964470836232240) (lf 221203)) (node (lf 2056347) (lf 918821190503039006) (lf 2056347) (lf 2056347)) (node (lf 794719) (lf 10403037198) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 7969822176946659196936) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 91269397528596) (lf 10134560903)) (node (lf 128105521160329) (lf 85767544340504) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964805) (lf 112161729380396) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 16845946950) (lf 16577781959) (lf 16577781959))) (node (node (lf 7526974222789667537028) (lf 92369916755996) (lf 107763145932836) (lf 7526974222789667537028)) (node (lf 35737416622097) (lf 13690830872) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510190609) (lf 12214501430) (lf 6510190609) (lf 6510190609)) (node (lf 7584194609) (lf 138003205521456) (lf 7584194609) (lf 7584194609))) (node (node (lf 83417800140907063963435012) (lf 100060390514742) (lf 135255768875116) (lf 83417800140907063963435012)) (node (lf 135802505322663) (lf 7896125283639350624284) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 1130512367248523272) (lf 6510288981) (lf 6510288981)) (node (lf 1720439936224313406) (lf 1071984265065775208) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 990895282651873428) (lf 7084261372214724771856) (lf 9002893914660080746552) (lf 990895282651873428)) (node (lf 4362592311) (lf 94569274867756) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095064) (lf 1071941932995690510) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457327) (lf 8560262102494514708488) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 127552744914956) (lf 1138823)) (node (lf 1466531) (lf 774698305577123856) (lf 8707755023276515573828) (lf 1466531)) (node (lf 1441187619047702576) (lf 105564391145536) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925283) (lf 891797948303196180) (lf 1925283) (lf 1925283))) (node (node (lf 92918464454789) (lf 3506553) (lf 7969876226739257507860) (lf 92918464454789)) (node (lf 59926672416805) (lf 819749693805658136) (lf 59926672416805) (lf 59926672416805)) (node (lf 7181279307) (lf 112161863598126) (lf 7181279307) (lf 7181279307)) (node (lf 15906726091) (lf 1130504672546062372) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745239183) (lf 963877533244899358) (lf 12348489776) (lf 11745239183)) (node (lf 16308953267) (lf 8855148809891132719132) (lf 16308953267) (lf 16308953267)) (node (lf 48933972254741) (lf 131954281152576) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679253) (lf 1130534360702631992) (lf 7852679253) (lf 7852679253))) (node (node (lf 118208171532435) (lf 1335368) (lf 1153030367264423972) (lf 118208171532435)) (node (lf 101717107974313) (lf 6641602572536254922782) (lf 101717107974313) (lf 101717107974313)) (node (lf 12765570287955020955674) (lf 16845471756) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211529) (lf 78074452492296) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 8707836057283482812428) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 819734301850910736) (lf 8707908146763358076998) (lf 8412526037914533249156)) (node (lf 1630403) (lf 6641611587432091074604) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1130504671606538262) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 107212047974416) (lf 129752439291926) (lf 1155085)) (node (lf 1433647) (lf 819754091852234776) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1080962874132201524) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218402152652) (lf 1130538757407031332) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 26939175837705) (lf 94562832375852) (lf 134152767569976) (lf 26939175837705)) (node (lf 134702859493557) (lf 6641611578635998052380) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415315) (lf 1008923970718318676) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805995245751) (lf 1098986071620747332) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 48932092846103) (lf 15033172035) (lf 9076770953051996094502) (lf 48932092846103)) (node (lf 1548459) (lf 8855247890182446678046) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1130531059214909452) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 127552476479496) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3539291) (lf 6789140487533087719438) (lf 1105927)) (node (lf 8486285992611741450374) (lf 9664364560) (lf 9076897090125446414440) (lf 8486285992611741450374)) (node (lf 1026932878448541828) (lf 8855256905078282829868) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 11007123492) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835723) (lf 100066497314840) (lf 7231952421693516349462) (lf 112711552835723)) (node (lf 131404458746023) (lf 105558753935384) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040648847) (lf 8855301946572114755638) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 1130534359494672422) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 918829992434565166) (lf 17181491270) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 7527091322972686172188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 16845438984) (lf 1777753) (lf 1777753)) (node (lf 7852466233) (lf 1130538759688732742) (lf 7852466233) (lf 7852466233))) (node (node (lf 1269907) (lf 6346382602065745772560) (lf 1062958370958917680) (lf 1269907)) (node (lf 4362575917) (lf 10603790366) (lf 4362575917) (lf 4362575917)) (node (lf 778271) (lf 747682759824424974) (lf 778271) (lf 778271)) (node (lf 3227941) (lf 7969876220142187741192) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 108861583835156) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 92369580179480) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7047028807) (lf 7084369475098456277038) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 16846225512) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582788) (lf 819740898585133084) (lf 129753378816036) (lf 7527046286980976582788)) (node (lf 62126769446957) (lf 688152) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583899665) (lf 123157516910646) (lf 7583899665) (lf 7583899665)) (node (lf 141303419363561) (lf 138004547862576) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 85771907383428) (lf 12214362166) (lf 17181818990) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 1008892084881096732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 1130531058946473992) (lf 5973385241) (lf 5973385241)) (node (lf 17248813248) (lf 140753058881640) (lf 17248813248) (lf 17248813248))) (node (node (lf 10551960982613777399830) (lf 8855148803294062952464) (lf 9076689898154307928120) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 11544100908) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1107970730014720014) (lf 843877) (lf 843877)) (node (lf 3244337) (lf 8707908112678497615880) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 78074720927756) (lf 90117)) (node (lf 999886538786652302) (lf 819747500822282256) (lf 1153040264211398712) (lf 999886538786652302)) (node (lf 516127) (lf 1008901985317683246) (lf 516127) (lf 516127)) (node (lf 1892581) (lf 16845537300) (lf 1892581) (lf 1892581))) (node (node (lf 1122313) (lf 3162479) (lf 134150351650836) (lf 1122313)) (node (lf 3020251147) (lf 86867055984664) (lf 3020251147) (lf 3020251147)) (node (lf 5973286981) (lf 8855256906177794457646) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404841) (lf 16375832692) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81604190059559036492267526) (lf 1008892084880957468) (lf 11140464678) (lf 81604190059559036492267526)) (node (lf 11216124835161333678096) (lf 15033171992) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1513271053890682896) (lf 918839882737614912) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 140753663525096) (lf 135250333057072) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1237015) (lf 12886237248) (lf 828752495148138532) (lf 1237015)) (node (lf 35737953558581) (lf 8855446047466539712540) (lf 35737953558581) (lf 35737953558581)) (node (lf 15034163414) (lf 1098963530357309448) (lf 15034163414) (lf 15034163414)) (node (lf 3187075) (lf 1130537662861443182) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3195205) (lf 6789140486433576091660) (lf 1335435)) (node (lf 10773348927598900822020) (lf 6715398548333900709904) (lf 8707836088069808390212) (lf 10773348927598900822020)) (node (lf 106115624304824) (lf 123156577386568) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315726437) (lf 1130534358286712852) (lf 7315726437) (lf 7315726437))) (node (node (lf 92368641532038) (lf 3359103) (lf 8560262109091584475156) (lf 92368641532038)) (node (lf 130303739125925) (lf 963864884028997656) (lf 130303739125925) (lf 130303739125925)) (node (lf 1925323) (lf 123156980039726) (lf 1925323) (lf 1925323)) (node (lf 62129722712109) (lf 972867689868099620) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10671480967) (lf 107213927809068) (lf 15838576688) (lf 10671480967)) (node (lf 64325255864357) (lf 92369446305820) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974708232082422267924) (lf 131948912214088) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134706416615604) (lf 140754334187576) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118209782145159) (lf 1080976068271767619) (lf 1153049058962374692) (lf 118209782145159)) (node (lf 105565532897448) (lf 6641611579735509680158) (lf 105565532897448) (lf 105565532897448)) (node (lf 1810587) (lf 85221546786828) (lf 1810587) (lf 1810587)) (node (lf 3195149) (lf 8559955857719852957704) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 91268994875406) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 864770298930003984) (lf 8707908156658962727000) (lf 10847144907794593103878)) (node (lf 55531042086981) (lf 8855220876281263800364) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 1130522263792844822) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143965709) (lf 1080953530431176720) (lf 6789140491931134230550) (lf 42333143965709)) (node (lf 25841409253391) (lf 963869282075574296) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629901) (lf 963869282075836468) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994217999302828) (lf 882796796832153638) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 79724123619464) (lf 1008900885470511148) (lf 127556503011396) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 8855220867485170778140) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 16107044948) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 140754334285892) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330573028832560988180) (lf 702640708586242064) (lf 1062950674377408560) (lf 10330573028832560988180)) (node (lf 1564827) (lf 7896026205547059920926) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 1098963530625744908) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 7305658325498614562824) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3490145) (lf 9002893891570336563214) (lf 1543626759)) (node (lf 128104447402149) (lf 92369445945368) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217821732469624815622) (lf 8855301941074556616748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 2056240) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479126669) (lf 117653516083224) (lf 7969876227838769135638) (lf 112710479126669)) (node (lf 1071952929991475342) (lf 5637734424) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130856783528078) (lf 12214403126) (lf 130856783528078) (lf 130856783528078)) (node (lf 7584211053) (lf 140748629696550) (lf 7584211053) (lf 7584211053))) (node (node (lf 46731190509587) (lf 11677491246) (lf 135254426697816) (lf 46731190509587)) (node (lf 105015777091751) (lf 864776895999770652) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348809) (lf 85221278351368) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056435) (lf 1130533263338471512) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606868) (lf 7526974222785304559632) (lf 1071984262045827120) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 117658348077086) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 882790748645785614) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 1153029265873731592) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 90169349013516) (lf 548883)) (node (lf 303139) (lf 92368641097744) (lf 8781713129760258621496) (lf 303139)) (node (lf 12819292335) (lf 98967321378868) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 1130494775867523092) (lf 1876131) (lf 1876131))) (node (node (lf 9739988966106397196292) (lf 3342703) (lf 1062930883168043028) (lf 9739988966106397196292)) (node (lf 11745452171) (lf 98967321215000) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 8265006131814288850990) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461608) (lf 2097307) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 96216999387275) (lf 92369916772382) (lf 118758396592166) (lf 96216999387275)) (node (lf 3557187603) (lf 6420178592157042720796) (lf 3557187603) (lf 3557187603)) (node (lf 5704933395) (lf 1008911876090396736) (lf 5704933395) (lf 5704933395)) (node (lf 16443662547) (lf 891813891691561016) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650343447) (lf 112161125400648) (lf 7969822192339821985828) (lf 30238650343447)) (node (lf 4362543159) (lf 783718704742776862) (lf 4362543159) (lf 4362543159)) (node (lf 1835225) (lf 140747891343368) (lf 1835225) (lf 1835225)) (node (lf 3260675) (lf 1130538762775740532) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 972854491231944716) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 783705505637187600) (lf 9076843027138708570180) (lf 125905692598437)) (node (lf 140750441922744) (lf 117659019165780) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852630117) (lf 16845553686) (lf 7852630117) (lf 7852630117))) (node (node (lf 80396297311661228071944203) (lf 3506559) (lf 1153049057888632852) (lf 80396297311661228071944203)) (node (lf 130303739076749) (lf 864786790262095896) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996941) (lf 7527136372163099492404) (lf 5167996941) (lf 5167996941)) (node (lf 132507057873101) (lf 1062939682415673380) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1187857) (lf 783720904101576748) (lf 2097200) (lf 1187857)) (node (lf 93091568007182266614972436) (lf 1008898685977493532) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106488855) (lf 14362001480) (lf 48934106488855) (lf 48934106488855)) (node (lf 974963) (lf 1130522266879852612) (lf 974963) (lf 974963))) (node (node (lf 963870385950048390) (lf 117653516222531) (lf 7969822193439333613606) (lf 963870385950048390)) (node (lf 499739) (lf 783713202218582046) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 882790748511567884) (lf 1826971) (lf 1826971)) (node (lf 3244303) (lf 7305586267904576503816) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 118756785979406) (lf 10000375941)) (node (lf 96218610196615) (lf 79170474934288) (lf 1153049062452035672) (lf 96218610196615)) (node (lf 97926681115941660810297348) (lf 810742495758942252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 1071941933532561430) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217805837) (lf 13087408144) (lf 8560027923010472411158) (lf 42334217805837)) (node (lf 91276186993368266130636814) (lf 864791188308672536) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062970472097464460) (lf 8855401024664405458996) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449960495) (lf 972868789379727398) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731932296) (lf 13087637548) (lf 17181474884) (lf 9731932296)) (node (lf 9002857884217955877012) (lf 7527082315773431414812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 698134917183275016) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913369) (lf 1062958374113345606) (lf 7986913369) (lf 7986913369))) (node (node (lf 1269787) (lf 810727101253746704) (lf 972885277557686320) (lf 1269787)) (node (lf 2056371) (lf 7896071241543333707806) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 140747891376140) (lf 14832738461) (lf 14832738461)) (node (lf 3359007) (lf 1071931485487235080) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3195235) (lf 1153049057485979662) (lf 4764917767)) (node (lf 101716168319113) (lf 864776894657298456) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503777927) (lf 1080958476085690412) (lf 15503777927) (lf 15503777927)) (node (lf 16577847527) (lf 13154607172) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 711654507528044572) (lf 91270471270436) (lf 112711552835717)) (node (lf 35737416622125) (lf 589848) (lf 35737416622125) (lf 35737416622125)) (node (lf 7583932489) (lf 112162400469046) (lf 7583932489) (lf 7583932489)) (node (lf 7584210993) (lf 108862053597232) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801155093) (lf 12080930868) (lf 135255500439656) (lf 46732801155093)) (node (lf 135802102669463) (lf 1080949679992668188) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106505241) (lf 882790748243132424) (lf 48934106505241) (lf 48934106505241)) (node (lf 210014640652350) (lf 1130538760896692312) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 121506572181645) (lf 6420178585559972954128) (lf 8560172056890246201400) (lf 121506572181645)) (node (lf 12685058205) (lf 810742502201393196) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490649) (lf 1044920335231418382) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391789) (lf 9002902895471056437256) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 107761535320076) (lf 1204357)) (node (lf 1351843) (lf 6641602564839673528336) (lf 1153056756886061112) (lf 1351843)) (node (lf 11806208975238779568176) (lf 100066833006646) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 1130504671472320532) (lf 1892515) (lf 1892515))) (node (node (lf 9740205143287027277830) (lf 3408249) (lf 8707691946493453205524) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 123156577386520) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047028745) (lf 11677532206) (lf 7047028745) (lf 7047028745)) (node (lf 7449976939) (lf 90170355744804) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956871) (lf 89620801454110) (lf 134151559610406) (lf 9731956871)) (node (lf 12148170899) (lf 7526983236581629083676) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 8855401031261475225664) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 1130531062167699512) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 13086916680) (lf 8560172045895129923620) (lf 47832447049751)) (node (lf 3825639449) (lf 92369580523550) (lf 3825639449) (lf 3825639449)) (node (lf 778323) (lf 1130484879725854732) (lf 778323) (lf 778323)) (node (lf 3514795) (lf 140754334695542) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 7969876222341210996748) (lf 2483101701)) (node (lf 125906229502117) (lf 810727103401459728) (lf 8560262136579375169606) (lf 125906229502117)) (node (lf 614467) (lf 1080987067146436704) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1130494776001740822) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 774708755769425936) (lf 91269531746326) (lf 11476787339)) (node (lf 1062952877763674252) (lf 1008901980485435416) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7315496973) (lf 105565196386356) (lf 7315496973) (lf 7315496973)) (node (lf 132507057823917) (lf 1098968479434702884) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175854089) (lf 819749701120606252) (lf 127555697705016) (lf 26939175854089)) (node (lf 134702591025331) (lf 7527046286976412385308) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 117661435084876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1130533261996294212) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346069) (lf 1597524) (lf 8560172046994641551398) (lf 48929945346069)) (node (lf 11584834534455200006170) (lf 7084360459103108497438) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056395) (lf 972862741059141644) (lf 2056395) (lf 2056395)) (node (lf 3211543) (lf 107761266884616) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 134149948997646) (lf 13221666949)) (node (lf 127005875364007) (lf 8855355968876922372112) (lf 8781713156148537688168) (lf 127005875364007)) (node (lf 112163408068740) (lf 98967589650476) (lf 112163408068740) (lf 112163408068740)) (node (lf 7047274567) (lf 1107970730551590934) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787531) (lf 11275624472) (lf 9076545764274534137878) (lf 112709673787531)) (node (lf 131403384971431) (lf 12214255640) (lf 131403384971431) (lf 131403384971431)) (node (lf 13624729743) (lf 864791188845625398) (lf 13624729743) (lf 13624729743)) (node (lf 132507192090799) (lf 1062940781927301158) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013707411) (lf 864786796906020910) (lf 130855172161606) (lf 12013707411)) (node (lf 65424767508519) (lf 98966515908636) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076770979996205891734) (lf 698140414741495816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986683961) (lf 1098987171132375110) (lf 7986683961) (lf 7986683961))) (node (node (lf 221195) (lf 79170474541072) (lf 1098986069003108400) (lf 221195)) (node (lf 9224227824150015983770) (lf 86867056328734) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 16845488142) (lf 6510338079) (lf 6510338079)) (node (lf 3522847) (lf 8560117987306438590472) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 9932505108) (lf 11208302727)) (node (lf 828755251310133384) (lf 963856087935844376) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259987013) (lf 117659287601196) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 14496784472) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046280383705464964) (lf 783715955829489692) (lf 108862657576996) (lf 7527046280383705464964)) (node (lf 62126769446959) (lf 117653516222488) (lf 62126769446959) (lf 62126769446959)) (node (lf 7583932433) (lf 8265105215404137693238) (lf 7583932433) (lf 7583932433)) (node (lf 7584161841) (lf 127553751547952) (lf 7584161841) (lf 7584161841))) (node (node (lf 99516339626131) (lf 107214598111286) (lf 17181802604) (lf 99516339626131)) (node (lf 135801968320663) (lf 8855355975473992138780) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332377) (lf 972862740790706184) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303419248833) (lf 1130534363923857512) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 990895282651873420) (lf 711647910793822224) (lf 9076680890955053170744) (lf 990895282651873420)) (node (lf 4362592303) (lf 918828893258481708) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 1130534357884059662) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506479) (lf 8707836055084459556872) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 129751768203276) (lf 1204359)) (node (lf 1351717) (lf 7527046280379342618640) (lf 9002902928456405270596) (lf 1351717)) (node (lf 1441187619047669808) (lf 1008911880922333248) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990851) (lf 972862741596012564) (lf 1990851) (lf 1990851))) (node (node (lf 756683911430455428) (lf 3539321) (lf 9002893894868871446548) (lf 756683911430455428)) (node (lf 59926672416781) (lf 864785690750451736) (lf 59926672416781) (lf 59926672416781)) (node (lf 12175328511995280900106) (lf 1008901980485746734) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906726059) (lf 882795697320525860) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 10940039198) (lf 13153894448) (lf 96217938911371)) (node (lf 16308920467) (lf 86871887822876) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 112155823800392) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852433461) (lf 1098979474550980664) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145171) (lf 589891) (lf 8560262117887677497380) (lf 118209782145171)) (node (lf 106115288719529) (lf 7084324430306089467934) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827037) (lf 738675560435449868) (lf 1827037) (lf 1827037)) (node (lf 3227913) (lf 81372987424776) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 6124994650483552600078) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 7527091316375616405520) (lf 9003056051943247773766) (lf 8412526040113556504708)) (node (lf 1663171) (lf 783720897994670124) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 882790749182656534) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740152582155) (lf 918813493921341456) (lf 135249997512726) (lf 24740152582155)) (node (lf 26941189349415) (lf 864790088797028376) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871693) (lf 12080185396) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218402152620) (lf 140748495478820) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1140957193) (lf 107213927022636) (lf 135252279214136) (lf 1140957193)) (node (lf 101716973625493) (lf 6715398554930970476572) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1080981565829988436) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805189939383) (lf 1130537660042870852) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31337759285257) (lf 15033983072) (lf 1153040263003439142) (lf 31337759285257)) (node (lf 1548443) (lf 98966650126366) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 1062934733606715404) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 129751499767816) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 6789149494732342476814) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 117657408552976) (lf 1153055660595642472) (lf 8486322021408760414342)) (node (lf 1630279) (lf 100067101294636) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 16845668388) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720901) (lf 10939334680) (lf 7305739397988488773654) (lf 86321394720901)) (node (lf 131403384938639) (lf 1008911876090232856) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845455) (lf 105565330604086) (lf 16040845455) (lf 16040845455)) (node (lf 16040943791) (lf 1098969578946330662) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161436819) (lf 918841538044854318) (lf 127557845188696) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 7896026204447548293148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 738675560167014408) (lf 53332287348821) (lf 53332287348821)) (node (lf 7047159865) (lf 140750777180230) (lf 7047159865) (lf 7047159865))) (node (node (lf 1269899) (lf 6420169578360718196752) (lf 1071965570347876400) (lf 1269899)) (node (lf 4362575901) (lf 112160789856286) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 85221681004558) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 8560172030501967134728) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3342697) (lf 118757188632596) (lf 13355835527)) (node (lf 1044936279962468488) (lf 783713199668314136) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 4899528713) (lf 819750794525327406) (lf 4899528713) (lf 4899528713)) (node (lf 7584161895) (lf 15838961772) (lf 7584161895) (lf 7584161895))) (node (node (lf 1171471) (lf 85766739353628) (lf 130852890460196) (lf 1171471)) (node (lf 62125695672337) (lf 1008923970718318616) (lf 62125695672337) (lf 62125695672337)) (node (lf 7584096273) (lf 131953610063926) (lf 7584096273) (lf 7584096273)) (node (lf 141303419347177) (lf 130852286480432) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 98966516703378) (lf 105558753960000) (lf 135256305746036) (lf 98966516703378)) (node (lf 9076626847213796245654) (lf 1080949679992766492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 1062934733338279944) (lf 6510288969) (lf 6510288969)) (node (lf 141303352131776) (lf 1071986464089030764) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10551960982613777399822) (lf 86871082516496) (lf 1153030368606601272) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 819750800967778350) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 1130538755930636302) (lf 876645) (lf 876645)) (node (lf 3309873) (lf 9003056017858387312648) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 81373255860236) (lf 548869)) (node (lf 999903581552459926) (lf 864783497096069136) (lf 9003056044246666379320) (lf 999903581552459926)) (node (lf 12953575607) (lf 11678318638) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 738675560972320788) (lf 1925349) (lf 1925349))) (node (node (lf 13745036271623) (lf 3244399) (lf 135249863294996) (lf 13745036271623)) (node (lf 11745468587) (lf 963857187447488536) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 100067235512366) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388457) (lf 16846323828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961376916589078724614) (lf 10940022812) (lf 101166210285606) (lf 9961376916589078724614)) (node (lf 11216124835161333661712) (lf 16107044888) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728595) (lf 8265060184905422045248) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 138005219033136) (lf 1990771) (lf 1990771))) (node (node (lf 17044108140563) (lf 12885450816) (lf 972867685371478052) (lf 17044108140563)) (node (lf 31339772813337) (lf 123155772080156) (lf 31339772813337) (lf 31339772813337)) (node (lf 15034163414) (lf 1130537656016338952) (lf 15034163414) (lf 15034163414)) (node (lf 3195139) (lf 1108016360619688046) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3227973) (lf 7969732107153134878732) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 7084333429808762830864) (lf 8781623064364780814404) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 131952670539848) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 1130537656821645332) (lf 7852597349) (lf 7852597349))) (node (node (lf 92368641532036) (lf 3383707) (lf 9002983966861419020308) (lf 92368641532036)) (node (lf 130303739125901) (lf 1080958476085461016) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663115) (lf 131953073193006) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 1130522264732368932) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745222791) (lf 95668787241006) (lf 15972810800) (lf 11745222791)) (node (lf 64325255864341) (lf 918826693429919772) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400518164) (lf 688200) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134706416615604) (lf 891820488761327684) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 819742003734659206) (lf 1080976073842098252) (lf 828753594659766310) (lf 819742003734659206)) (node (lf 105565532881064) (lf 6715398556030482104350) (lf 105565532881064) (lf 105565532881064)) (node (lf 1827027) (lf 137998104920076) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 82472499068936) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 9529851918) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 8265006115321614434320) (lf 8781695132953935151192) (lf 10847144912192639614982)) (node (lf 97926681115943860034904130) (lf 95669054717996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 1044920335768289302) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 1080971122617221136) (lf 7231862349700968775702) (lf 42334217707533)) (node (lf 61026049810471) (lf 1008905279020367896) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097464516) (lf 1008905279020630068) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 1130511269750145062) (lf 1957999) (lf 1957999))) (node (node (lf 79724123619464) (lf 1080958479508570156) (lf 129755526299716) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 95667980976156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 123159664394326) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805122822326) (lf 1130522267014070342) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 84628054252196339615170568) (lf 711647907975200784) (lf 1098979471933243440) (lf 84628054252196339615170568)) (node (lf 2056383) (lf 8855256897381701435422) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 1130537656284774412) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 828737101985349640) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 1153029266276384782) (lf 2617368583)) (node (lf 101716168335497) (lf 774704900767711256) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027736550504384708614) (lf 105564659515436) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 12349300792) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552868493) (lf 286744) (lf 8707908120375079010326) (lf 112711552868493)) (node (lf 1071961176664260750) (lf 117653516124184) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130856783495310) (lf 918834385179476022) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946225) (lf 138001057775664) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801122323) (lf 13087653934) (lf 17181638744) (lf 46732801122323)) (node (lf 135802505339063) (lf 105563585773596) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288983) (lf 137997836484616) (lf 6510288983) (lf 6510288983)) (node (lf 2056427) (lf 1071975468972752984) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038606860) (lf 702640712344371216) (lf 140753058463792) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 123155906297886) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 891797947900542990) (lf 1826975) (lf 1826975)) (node (lf 3309863) (lf 7969885227341442498568) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 91268860657676) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1080956279210246160) (lf 9003074058645175894072) (lf 319523)) (node (lf 12819292319) (lf 98967321477172) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 85222083657748) (lf 1925351) (lf 1925351))) (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 1098959680723877908) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 100066832859160) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 105564793733166) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542568) (lf 2097403) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9731956875) (lf 774708756708950046) (lf 127554489745446) (lf 9731956875)) (node (lf 7717953587) (lf 6641539521041959993372) (lf 7717953587) (lf 7717953587)) (node (lf 102158438002440724053245970) (lf 1080969471202066496) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 1130512370469748792) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836387863) (lf 112155286896707) (lf 8707691955289546227748) (lf 47830836387863)) (node (lf 3825655833) (lf 810740302507048990) (lf 3825655833) (lf 3825655833)) (node (lf 778333) (lf 140754333794312) (lf 778333) (lf 778333)) (node (lf 3326211) (lf 140753864188020) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3211591) (lf 7231952416195958210572) (lf 1089541)) (node (lf 99517145063557) (lf 95667175669776) (lf 1153049061109858372) (lf 99517145063557)) (node (lf 140750441906360) (lf 131952670539860) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693637) (lf 738675561106538518) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3539327) (lf 9003074038853966594068) (lf 9597722763)) (node (lf 846771849111306380) (lf 95662343831576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6241755205) (lf 864790090139303988) (lf 6241755205) (lf 6241755205)) (node (lf 132507057873069) (lf 1130533259848810532) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9346855575561) (lf 878297596391964716) (lf 107764488110136) (lf 9346855575561)) (node (lf 93091568025198314593222676) (lf 11275567132) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254295) (lf 15033172040) (lf 65426915254295) (lf 65426915254295)) (node (lf 974951) (lf 1044942876092203076) (lf 974951) (lf 974951))) (node (node (lf 963870386419851398) (lf 117660831105108) (lf 9002839861568947552294) (lf 963870386419851398)) (node (lf 516139) (lf 8855220868584682405918) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1130511268005314572) (lf 1728715) (lf 1728715)) (node (lf 3293455) (lf 90169080578056) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 127552879132686) (lf 11074117765)) (node (lf 127005338443943) (lf 1080943082922901520) (lf 9003074076237361938520) (lf 127005338443943)) (node (lf 97926681115943859833552900) (lf 7527082324569524437036) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 85766403489816) (lf 8781388851895389683734) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 100060390408216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 117659824472116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 1130522264866586662) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 810743601377476654) (lf 118760544075846) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 7896017197248293535772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 1130480481410842632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913337) (lf 1130533262130511942) (lf 7986913337) (lf 7986913337))) (node (node (lf 237595) (lf 819734300642705424) (lf 1044942872669356080) (lf 237595)) (node (lf 1400987) (lf 8855301933377975222302) (lf 1400987) (lf 1400987)) (node (lf 123160135041180) (lf 698140415144149006) (lf 123160135041180) (lf 123160135041180)) (node (lf 3408159) (lf 140746615554056) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 82473304375316) (lf 4765048839)) (node (lf 128105521160357) (lf 85766739034136) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575395639430) (lf 11543314476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 16845930564) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 878288799225069596) (lf 11006246948) (lf 112711552966797)) (node (lf 26941189365777) (lf 112155823800344) (lf 26941189365777) (lf 26941189365777)) (node (lf 5167980561) (lf 963870381587464246) (lf 5167980561) (lf 5167980561)) (node (lf 7584194665) (lf 138001997414448) (lf 7584194665) (lf 7584194665))) (node (node (lf 29139004465157) (lf 12080144436) (lf 17181769832) (lf 29139004465157)) (node (lf 135801968418983) (lf 10469572636) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401625) (lf 1130511267736879112) (lf 5973401625) (lf 5973401625)) (node (lf 210014640521278) (lf 1062977065811017832) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 846763051944411276) (lf 6641539514444890226704) (lf 8707746009480191049784) (lf 846763051944411276)) (node (lf 12684992669) (lf 819749701456150572) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474265) (lf 1130531059349127182) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457325) (lf 9076689871766028861448) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 108861046964236) (lf 1335429)) (node (lf 1368227) (lf 6715389541134645952528) (lf 7969885260326791331908) (lf 1368227)) (node (lf 11806208975238779568176) (lf 1008906383364194358) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 882790749048438804) (lf 1990891) (lf 1990891))) (node (node (lf 9740205143287027277828) (lf 3424633) (lf 9002839851673342902292) (lf 9740205143287027277828)) (node (lf 26941055131661) (lf 1376280) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745161) (lf 918829987132964910) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960523) (lf 137999715532836) (lf 7449960523) (lf 7449960523))) (node (node (lf 96217938927759) (lf 107212987498526) (lf 135251071254566) (lf 96217938927759)) (node (lf 16308936883) (lf 711654508668895260) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771729391762) (lf 117660629778496) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9224480056519836713138) (lf 1130533261190987832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546404981246148614) (lf 117660831105096) (lf 7969885242734605287460) (lf 84023517546404981246148614)) (node (lf 4362543129) (lf 1008898686111711262) (lf 4362543129) (lf 4362543129)) (node (lf 778267) (lf 698140415009931276) (lf 778267) (lf 778267)) (node (lf 3547567) (lf 76974940848136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3375433) (lf 8560181039900245147660) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 98965710602256) (lf 8781623065464292442182) (lf 6641602578041397330052)) (node (lf 680003) (lf 15033761888) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 85222217875478) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 783715955024183312) (lf 101165136543766) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 1080959575597105176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 918833285130944564) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 1130537657895387172) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1140973577) (lf 864785697394393132) (lf 129754720993336) (lf 1140973577)) (node (lf 103916265447589) (lf 8855211860285916020764) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038389123694614) (lf 123158993305676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 1071964473856475204) (lf 7986798679) (lf 7986798679))) (node (node (lf 31337759301641) (lf 14362001475) (lf 1153029267886997542) (lf 31337759301641)) (node (lf 1564861) (lf 7527082316872943042590) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1130522263121756172) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 108860778528776) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 135249460641806) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 112159850332176) (lf 1153051262549065832) (lf 6715398561535624495238)) (node (lf 1026932878448541828) (lf 7084369473998944649260) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 1130538756467507222) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 94568939094040) (lf 828744798566744086) (lf 95118293049483)) (node (lf 131403384971407) (lf 105557948629016) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681615) (lf 7527136373262611120182) (lf 16040681615) (lf 16040681615)) (node (lf 16175194343) (lf 1130533259983028262) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 95668450951214) (lf 134153707094086) (lf 14161191059)) (node (lf 65424767508503) (lf 7084369465202851627036) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 1130485978969063432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852597337) (lf 1130537660177088582) (lf 7852597337) (lf 7852597337))) (node (node (lf 1286299) (lf 9663873040) (lf 140750642249776) (lf 1286299)) (node (lf 1548349) (lf 963857187447832606) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 738675560569667598) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 1153022668803866632) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3211625) (lf 101165002326036) (lf 13355786375)) (node (lf 1044936279962468516) (lf 1008892084880637976) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 40136939708425) (lf 123156845821996) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 16846094424) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980976582794) (lf 878297595318222876) (lf 118758262374436) (lf 7527046286980976582794)) (node (lf 62125695688721) (lf 123151745450008) (lf 62125695688721) (lf 62125695688721)) (node (lf 7584096329) (lf 8855401025763917086774) (lf 7584096329) (lf 7584096329)) (node (lf 132507192107241) (lf 138004279394352) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626117) (lf 963877534855512118) (lf 134156391448686) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 112160655638556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 1130522262853320712) (lf 5973385289) (lf 5973385289)) (node (lf 17248944352) (lf 1130537662458789992) (lf 17248944352) (lf 17248944352))) (node (node (lf 8117414155484147122316) (lf 7526983229984559317008) (lf 1153029269094957112) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 1008900885806055468) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668568) (lf 1098963530759962638) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178801) (lf 8781623031379431981064) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 134149814779916) (lf 1335431)) (node (lf 10773132750418740527108) (lf 774698306382430224) (lf 9076689904751377694788) (lf 10773132750418740527108)) (node (lf 1441187618913452080) (lf 12886278208) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990819) (lf 1130522263658627092) (lf 1990819) (lf 1990819))) (node (node (lf 79174032212100) (lf 3187075) (lf 9076680871163843870740) (lf 79174032212100)) (node (lf 59926403915789) (lf 94562832187416) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679563) (lf 1080959575597416494) (lf 1679563) (lf 1679563)) (node (lf 16040943787) (lf 1130511269615927332) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 10603749406) (lf 13288128560) (lf 10671480971)) (node (lf 8929043885775664726162) (lf 774711505353801756) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 1080976068271767624) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443654372) (lf 1130537659237564472) (lf 16443654372) (lf 16443654372))) (node (node (lf 100615985488007) (lf 1597512) (lf 8707836070477622345764) (lf 100615985488007)) (node (lf 106115288703145) (lf 774706002158518302) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810643) (lf 1130493675819008012) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 6789068426640514777096) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 6789077437138304417806) (lf 2483200005)) (node (lf 1368103) (lf 100065222246416) (lf 9076843028238220197958) (lf 1368103)) (node (lf 1728707) (lf 7527055302971760164908) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1130511268676403222) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888523) (lf 918841536031588368) (lf 17181098006) (lf 24740957888523)) (node (lf 26941189316623) (lf 98960878764056) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 918833285667848244) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855504637150434525356) (lf 91269867372582) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288473613) (lf 918828892922937388) (lf 17181376568) (lf 3288473613)) (node (lf 134702591025317) (lf 783712102706954268) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 14362001492) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805928259798) (lf 1107993270875504708) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48929945329673) (lf 16107462768) (lf 1153049059096592422) (lf 48929945329673)) (node (lf 2056381) (lf 7084369466302363254814) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 1130533258238197772) (lf 6510321741) (lf 6510321741)) (node (lf 3490073) (lf 134149546344456) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 9076545759876487626766) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 123154966773776) (lf 1153056760107286632) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 7527136367765052981292) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 11141341222) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 4832387096) (lf 7969822184643240591382) (lf 95117487743109)) (node (lf 131404458745999) (lf 1080969471201902616) (lf 131404458745999) (lf 131404458745999)) (node (lf 130856783528134) (lf 918834384642572342) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040911023) (lf 1130537658029604902) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 1008901984982138926) (lf 129756868477016) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 100066027552796) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603593) (lf 1130493675550572552) (lf 48934106603593) (lf 48934106603593)) (node (lf 1693418338862694456) (lf 140754334302278) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1286173) (lf 6641530507245635469328) (lf 140750776483888) (lf 1286173)) (node (lf 4094074925) (lf 1080950779504394270) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 137998239137806) (lf 1843423) (lf 1843423)) (node (lf 3326245) (lf 8707745983091911983112) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 127553281785876) (lf 11208417415)) (node (lf 1044936279962452104) (lf 810734797835190296) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57730333745223) (lf 7527091332868290822190) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258185) (lf 16846258284) (lf 7047258185) (lf 7047258185))) (node (node (lf 17043571204107) (lf 85767544659996) (lf 134151425392676) (lf 17043571204107)) (node (lf 62126769446929) (lf 1080981565829988376) (lf 62126769446929) (lf 62126769446929)) (node (lf 1513271053890715720) (lf 918839882200711232) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 132507124990184) (lf 138004682096688) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 98966046916740) (lf 1008911880586788928) (lf 17181868148) (lf 98966046916740)) (node (lf 9076653869361651826838) (lf 10469670940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287234073) (lf 1130533257969762312) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303352131776) (lf 1130534364192292972) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 86441664369572064459407374) (lf 774711504548495376) (lf 8560262128882793775160) (lf 86441664369572064459407374)) (node (lf 516151) (lf 864786797241565230) (lf 516151) (lf 516151)) (node (lf 876647) (lf 140747891392526) (lf 876647) (lf 876647)) (node (lf 3277107) (lf 9076842994153359736840) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 666609713886167052) (lf 90119)) (node (lf 999903581552459918) (lf 92368640999440) (lf 9076843020541638803512) (lf 999903581552459918)) (node (lf 12953575599) (lf 819754099502661684) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 1130493676355878932) (lf 1990885) (lf 1990885))) (node (node (lf 13745036271621) (lf 3285391) (lf 17181081620) (lf 13745036271621)) (node (lf 11611234443) (lf 1080950779503951896) (lf 11611234443) (lf 11611234443)) (node (lf 4899512329) (lf 7527136368864564609070) (lf 4899512329) (lf 4899512329)) (node (lf 131957033582820) (lf 16510050422) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9961448974183116652550) (lf 10469531676) (lf 107763280150566) (lf 9961448974183116652550)) (node (lf 1466419) (lf 756691609286066204) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 112163071557696) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 882806692436803640) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238247673875) (lf 13087801408) (lf 7231952429390097743908) (lf 30238247673875)) (node (lf 3825655861) (lf 131951865233436) (lf 3825655861) (lf 3825655861)) (node (lf 1777878) (lf 1107970729612066824) (lf 1777878) (lf 1777878)) (node (lf 3219847) (lf 1130538762373087342) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3293509) (lf 8560036924712169029644) (lf 1335443)) (node (lf 99517413531813) (lf 783705504831881232) (lf 1153040265016705092) (lf 99517413531813)) (node (lf 1153027620231151800) (lf 1376328) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1130538756333289492) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3408255) (lf 8707908119275567382548) (lf 1138699)) (node (lf 103915460010125) (lf 11543085080) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 7084369478396991160372) (lf 1679437) (lf 1679437)) (node (lf 59930162339885) (lf 1044925283906158628) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 11745353871) (lf 100066833752118) (lf 16375513136) (lf 11745353871)) (node (lf 64324987297813) (lf 92369446404124) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1008923970718318664) (lf 1761367) (lf 1761367)) (node (lf 16443539636) (lf 1130512371275055172) (lf 16443539636) (lf 16443539636))) (node (node (lf 963857191810515078) (lf 13691543628) (lf 1107976775717486630) (lf 963857191810515078)) (node (lf 516157) (lf 7084333437505344225310) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 828747552983023628) (lf 1827019) (lf 1827019)) (node (lf 3162383) (lf 6124994647185017716744) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 101164599672846) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 105562780467216) (lf 9003056061838852423768) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 6715425585324827770924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 1130531059885998102) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957888517) (lf 10939924496) (lf 7305649325995941199894) (lf 24740957888517)) (node (lf 34637770711055) (lf 1080962874132037656) (lf 34637770711055) (lf 34637770711055)) (node (lf 990904631520952460) (lf 1080962874132299828) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211051) (lf 891803996086911014) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731948684) (lf 11544059948) (lf 134153572876356) (lf 9731948684)) (node (lf 9002857885867424759956) (lf 7084360458003596869660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 131955757547606) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 1044943975603830854) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330573028832560988168) (lf 92368640606224) (lf 1107986671322202160) (lf 10330573028832560988168)) (node (lf 1466539) (lf 100066161770526) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 1107970729880502284) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 882780298319101960) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3539297) (lf 1153030365788028942) (lf 4764852231)) (node (lf 128105521160359) (lf 783712100156669976) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503909063) (lf 918828887084433452) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 16845832248) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 1335320) (lf 1153049058022850582) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 123151745351704) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071978770662473870) (lf 7896125297933001785398) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584211049) (lf 107762541953072) (lf 7584211049) (lf 7584211049))) (node (node (lf 29139004497941) (lf 98960878886964) (lf 129757942218856) (lf 29139004497941)) (node (lf 101717107859607) (lf 918820090991411228) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348761) (lf 828747552714588168) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986864191) (lf 1130534362850115672) (lf 7986864191) (lf 7986864191))) (node (node (lf 85837127663780156267462668) (lf 85771570872336) (lf 140753326932016) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 131951999451166) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 972862741193359374) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 8560181037701221892104) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 9395634188) (lf 1106053)) (node (lf 352291) (lf 11275468816) (lf 9076897063737167347768) (lf 352291)) (node (lf 12819226783) (lf 12080971828) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 137998641790996) (lf 1990887) (lf 1990887))) (node (node (lf 9740205138888510980100) (lf 3252619) (lf 7231952420594004721684) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 105564391079960) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047159881) (lf 918829986596061230) (lf 7047159881) (lf 7047159881)) (node (lf 131957033582760) (lf 747687708499165220) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 87420906365063) (lf 878297595452440606) (lf 129753513033766) (lf 87420906365063)) (node (lf 92487031301390908245950482) (lf 6715326497336932417564) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 12885590080) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 972878684984377400) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447000599) (lf 112163272884296) (lf 7305793448880598712356) (lf 47832447000599)) (node (lf 35737953542169) (lf 819747501761806366) (lf 35737953542169) (lf 35737953542169)) (node (lf 761939) (lf 698136016963354636) (lf 761939) (lf 761939)) (node (lf 3350935) (lf 140754334679156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3227975) (lf 7969822179145682452492) (lf 872488965)) (node (lf 125906229469349) (lf 7084360451406527102992) (lf 1153052359644790852) (lf 125906229469349)) (node (lf 565315) (lf 1376340) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1130493676490096662) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476770955) (lf 107212047581200) (lf 1153055654958497812) (lf 11476770955)) (node (lf 1062952877763674276) (lf 95663149137944) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7315497029) (lf 7896071253637961613364) (lf 7315497029) (lf 7315497029)) (node (lf 130307900154029) (lf 1071946881670430756) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854093) (lf 810742501865848876) (lf 108863999754296) (lf 26939175854093)) (node (lf 101716973740197) (lf 6715389547731715719196) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 16107044936) (lf 65426780905495) (lf 65426780905495)) (node (lf 974935) (lf 1130531062973005892) (lf 974935) (lf 974935))) (node (node (lf 13745439023113) (lf 1335380) (lf 9076626837863919976486) (lf 13745439023113)) (node (lf 516123) (lf 95668115193886) (lf 516123) (lf 516123)) (node (lf 2056403) (lf 891797947766325260) (lf 2056403) (lf 2056403)) (node (lf 3195157) (lf 9127198728) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 129751902421006) (lf 13221601413)) (node (lf 100616656707719) (lf 9664266256) (lf 9076897081329353392216) (lf 100616656707719)) (node (lf 125907840311429) (lf 810742496564248620) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449944167) (lf 1098963531296833558) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321394720907) (lf 107212852920344) (lf 747680004737122326) (lf 86321394720907)) (node (lf 91277957943850287122169870) (lf 100061195714584) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097415308) (lf 123157382692916) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503521126143666995246) (lf 1044926383417786406) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3422724115) (lf 819750800632234030) (lf 127556637229126) (lf 3422724115)) (node (lf 1499191) (lf 8264952078723155656732) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 698136016694919176) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986815065) (lf 1071965573368102982) (lf 7986815065) (lf 7986815065))) (node (node (lf 253979) (lf 864770297587499024) (lf 1062957271447273520) (lf 253979)) (node (lf 2056363) (lf 105563719991326) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 1130485979371716622) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 7231952413996934955016) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 90169885884436) (lf 9597689991)) (node (lf 128104447385737) (lf 918820090991050776) (lf 128104447385737) (lf 128104447385737)) (node (lf 4899528773) (lf 8855355984270085161004) (lf 4899528773) (lf 4899528773)) (node (lf 16040911015) (lf 13288824902) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 92369446002716) (lf 101166076067876) (lf 6346382602072256233604)) (node (lf 62125695688749) (lf 963882476215304216) (lf 62125695688749) (lf 62125695688749)) (node (lf 7584096333) (lf 1080963973643927606) (lf 7584096333) (lf 7584096333)) (node (lf 62129722695729) (lf 118757658394672) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 46732801187861) (lf 100066497462326) (lf 134156257230956) (lf 46732801187861)) (node (lf 135801968418967) (lf 918820091528314908) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287332425) (lf 891797947497889800) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014103650366) (lf 1130533264412213352) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 990878240020267148) (lf 6715326490739862650896) (lf 8781532985775163473976) (lf 990878240020267148)) (node (lf 1564735) (lf 864785697729937452) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 1130533258372415502) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359023) (lf 1153030365385375752) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 118756651761676) (lf 1597573)) (node (lf 1400995) (lf 7084324422609508073488) (lf 8560181070686570725444) (lf 1400995)) (node (lf 1441187619047702584) (lf 12215189558) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 1130511268542185492) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454791) (lf 3449251) (lf 7305793440084505690132) (lf 92918464454791)) (node (lf 26941055082509) (lf 810742494416699416) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527523827993837576) (lf 8265060175009817395246) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040960235) (lf 828752501791981604) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671497359) (lf 86867056287774) (lf 17181229094) (lf 10671497359)) (node (lf 12282388627) (lf 7895918118056491204636) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610181) (lf 123158187999296) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 1071957876786708536) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 131954482479176) (lf 8560181053094384680996) (lf 100615985488019)) (node (lf 106115288719541) (lf 11275583518) (lf 106115288719541) (lf 106115288719541)) (node (lf 680011) (lf 10403020812) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 7969624018563054534664) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 8560262104693537964044) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 7084369458605781860368) (lf 1153040265150922822) (lf 8412490009117514285188)) (node (lf 1614019) (lf 16107503728) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 137998776008726) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 864780748316999696) (lf 118757322850326) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 11677319192) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 98961684234292) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 1107975678689460260) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3288473615) (lf 94568939323436) (lf 130854232637496) (lf 3288473615)) (node (lf 103916265447573) (lf 94568469331996) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 131955086458956) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 1130534361507938372) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346057) (lf 15033720928) (lf 1153030367398641702) (lf 48929945346057)) (node (lf 1548467) (lf 810734799982854174) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 1044920335097200652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375385) (lf 118756383326216) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 17181032462) (lf 7231862348606289805445)) (node (lf 8486322024707362447522) (lf 1080943082922999824) (lf 1153052362060709992) (lf 8486322024707362447522)) (node (lf 125357547602052) (lf 7527091331768779194412) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986864231) (lf 140747891458070) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479093899) (lf 100059182293016) (lf 1107967979624464406) (lf 112710479093899)) (node (lf 105015105872015) (lf 918839882200645656) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966907023) (lf 7896071254737473241142) (lf 14966907023) (lf 14966907023)) (node (lf 132507192058031) (lf 1071947981182058534) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 107214061240366) (lf 135253218738246) (lf 12013723795)) (node (lf 65424633159703) (lf 819740898920677404) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 10402988040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852597305) (lf 1107994370387132486) (lf 7852597305) (lf 7852597305))) (node (node (lf 1302683) (lf 756690508969115664) (lf 1044943972181000240) (lf 1302683)) (node (lf 4362575925) (lf 1080950779504295966) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 1130493675953225742) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 7305793433487435923464) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3228009) (lf 107762072190996) (lf 10134610055)) (node (lf 1044928033423917192) (lf 10469212184) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5973286983) (lf 98967723868206) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266164902) (lf 15570526312) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7527046286980775231620) (lf 810737553593761820) (lf 127554355527716) (lf 7527046286980775231620)) (node (lf 35737416605713) (lf 131948912214040) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510157841) (lf 117659958689846) (lf 6510157841) (lf 6510157841)) (node (lf 141303419363565) (lf 129752774836272) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 810733704834072708) (lf 12215148598) (lf 135255903092846) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 963856087936303132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 1044920334828765192) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248944320) (lf 1130538761970434152) (lf 17248944320) (lf 17248944320))) (node (node (lf 1302559) (lf 711647911599128592) (lf 7969885253729721565240) (lf 1302559)) (node (lf 532543) (lf 1080958479844114476) (lf 532543) (lf 532543)) (node (lf 140752589652184) (lf 1130537656418992142) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211569) (lf 1153040260990173192) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 135249326424076) (lf 1597575)) (node (lf 10773348927599370608674) (lf 8855211853688846254096) (lf 1153030369411907652) (lf 10773348927599370608674)) (node (lf 141300197744825) (lf 112161460944968) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 1044920335634071572) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 756683911430455428) (lf 3219847) (lf 8560181044298291658772) (lf 756683911430455428)) (node (lf 90673421238059478307651596) (lf 918828887084204056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 11677630510) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 891802896575283236) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222795) (lf 13087522846) (lf 14496235568) (lf 11745222795)) (node (lf 1482805) (lf 810740302372831260) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 13690830920) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615604) (lf 1130538758749208632) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118208171532423) (lf 112155823800387) (lf 8707908128071660404772) (lf 118208171532423)) (node (lf 105565532897460) (lf 7527046288075924013086) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810635) (lf 747682759690207244) (lf 1810635) (lf 1810635)) (node (lf 3326217) (lf 7231790284410349322248) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 9076473702282449567758) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 864770298124697616) (lf 1153049061244076102) (lf 10846928735012479320070)) (node (lf 1613893) (lf 783720898799976492) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 891797948437413910) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 963877532305375248) (lf 6125057705276382412822) (lf 42333143932939)) (node (lf 61026184060967) (lf 918833285130780696) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793800333) (lf 8855355988668131672116) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218401956012) (lf 137999849750566) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3288473609) (lf 918841537910636588) (lf 108864805060676) (lf 3288473609)) (node (lf 134702591025301) (lf 7895990175650529263644) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 1080987063388209236) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805928259766) (lf 1130538759554515012) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48932092846101) (lf 16107044931) (lf 1153055656166457382) (lf 48932092846101)) (node (lf 1564851) (lf 819741998432305182) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 1071941932861472780) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 135249057988616) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 7231952417295469838350) (lf 2617319431)) (node (lf 101716168335525) (lf 131951059927056) (lf 9003083094431732973676) (lf 101716168335525)) (node (lf 12027664485213765386246) (lf 7896071249239915102252) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 16845684774) (lf 7986798631) (lf 7986798631))) (node (node (lf 112709673787525) (lf 13086818328) (lf 9076626829067826954262) (lf 112709673787525)) (node (lf 855780147877691534) (lf 12885426200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122059348295822) (lf 963870381587365942) (lf 122059348295822) (lf 122059348295822)) (node (lf 1080995317913796782) (lf 1107976778201088038) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220629) (lf 1080959579020197934) (lf 130856380121176) (lf 1220629)) (node (lf 101717107957911) (lf 864776895194464284) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401685) (lf 747682759421771784) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338057388088) (lf 1044953871208480856) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10478020865789331144716) (lf 6715317483540607893520) (lf 1062968266563715120) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 10603888670) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 828747553117241358) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 9002893888271801679880) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 129752305074196) (lf 13355901063)) (node (lf 1400875) (lf 819741997224149016) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 819750795330633774) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161865) (lf 15973179502) (lf 7584161865) (lf 7584161865))) (node (node (lf 25840603766799) (lf 963856087936163868) (lf 135250937036836) (lf 25840603766799)) (node (lf 11216124835161333678124) (lf 14362001432) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1513271052548505616) (lf 105558754000960) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 140753663541484) (lf 134150821412912) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 810733704834072708) (lf 1080969474624847936) (lf 17181884534) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 8855401011470265925660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 1071941932593037320) (lf 6510288921) (lf 6510288921)) (node (lf 141303352131776) (lf 1130537662727225452) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 105014031999119) (lf 783718703803252752) (lf 9002983986652628320312) (lf 105014031999119)) (node (lf 4228243487) (lf 95668786495534) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 698140415546802196) (lf 843843) (lf 843843)) (node (lf 3326259) (lf 1153049057083326472) (lf 3326259) (lf 3326259)))))))
set_option maxRecDepth 524288 in
private def p38531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x314a0d6c1ad20ea06f489841ad8376070483d41a9835a006c0d453cda2fa440419390869f5b3e6c7de83271f594f2e1fa85d32641223624e84de8e4f1c9c83d9131036242da393c72720ea06e48364727837e06cc85a47218e4e181c39046c38042035c94846bf8d86181435f47ed911a1fb29e4c71b1a1d02d627284dd016a04a29e3c281059d4f16324823aa7871a5c36f53c1815a03ba103c3bb076a177c10353bf823a00aa9dec34b073d0d861b2836107a50976206840f04b94eee2058374a77305440d353b78c06181436f53b58b52137a43dc81110f54ece3c188728443082c01c829d04414ec60a8817ca75f02b409453ad8bc216da3a2c0ad01e51d063a0860f0e894a7e0eb929f0b6d4eae21b864108b3130422c53a9842a4e9e339825ca74b171c99853a3880e4b8a9cfc59b273d4e862ee85f1273f167c26e45f7886e171c22c42058bca08122fac5f70b3617d29cec5c926614e6e1ad88a9100f225c40352e1881e4b829ccc36b0a9d07ce0ea81f2a72f101c36f53958bbe17c29c9c0ad01e14e460ed81d501e14e3e10b828700554d7e030935ea71b49dc0bb538b86a609129c4c407084520ae3cb87838f0620ac2305387803a187a927c66108c310c42304451886e1142907d20f0eae1d54900520fa41e1d6c9275385886201b4231538386220f4a9c0c74d0e9647f29bfc3bb079a0ab29bec05302f14dee10a866f0c3d4de61229377a5121e5a9bac1590a7614529b9c5dd09bd4dc6132866f00e609629b7ca350e3629629b6c08f0faf1f5c9b5c89f0f311fe644787f8a6d31a041219367a51221ca9b2c89d0fe94d8e09e901ca6c34d3441d535f88621184047882b113a1e5a9aec49308f235c29adc28505bd4d6678e83211c494ce603784de908f225c4235333886e4cbe0248456a65b187c3b1870f0b6d12f631f86f70d724ce425e84b709821aec9ac8777266617ac393871d265a0f0c1e6932ea6b31bdc3ba532f87ca4cbc95953578e1a1c729aac38b15a54d4e1c6839519a54d4642f85e8912b0f6c20b47918f222252224c42f08911176218845ca69f1f549a6c89d10554d2e2d185b5098d4d2600380cca68f0d4c6095345841608829a1c07101394d06037807509bd4cfe2ab8586a67b198c3435339a6721bdc31f86bb0d721dd42f585ed267a07640ed83c3079a16d426380eb0e3a183c30d861d0dbe00ac09282df0102137a99ec6f70eea17b42f592f50c7e12ec99dc71d265b1d8c99653398dee18fc35c87750b8e4cca99bc42f0c4e121422453358f4a1f62999c775266317742f8532f867a0ab2996c70b0b6d4cae1908629007a088a994c285016604a2993c13d026e400a07cc15102f103d607a801101f14c8699085e8a64b073c1fd818b03f14c8e3978768a643106498fc86310ca206a216c1d70409060629992cf0f9d05ee0bd8013030110ae10980470c8e0cf41358238814b10b41da842a8147029400780a2a63b01c4051478780a6114a3c2c00d0f0e1e1298dc76f2633228c42e47bb912e1eea98bc63b08a14c5610a836704ce096a989c62904414c462a0846ca61f02cc1688128a35f0c641e951aba3561d3c8d751b98eb61d448dc530d86220dda985c05302f94c260a881aaa60f10dc109805500554c1632084bd08a14c0e14282ac8f5f227c3d74883913a220a6f8cdf31be216da980d2fd10e94bfe324805508a9209e42d8826a5fb227c3eb47438e121d0a97dc31f073d4be61c18a8a82a7054c1e952f782a201441a0817c8fbb15043a1478f8f1e1f7205bc1db016d4bd62e392f3893a131a973c22900551f2e97387caa5e31b1417252ef842a0972976c15703494bae0a881a48f2717243c952e9824e0b92973c8a510b94b9630a871ea5c70a1417252e18bca075c0938206a59b075496652df842a19d412e52dd87ce10a23d2c88f0f494b2e0ea92ca90ff223c43f52db8e121c7296cc5c7098d4b5e44f8822a5ab19d412d52d38012000431686a9089221fc4478824909b229442652d18f82217a3f5c8a10fd521464328850a59f1e4442752cd8b964b2e1f381f2a593209c42d87daa58f0f94955526d8b9649b2401c803112e1f0a962c823113e21d2961c6970d754b0614282e0a57f199434352bd850a1adc11582aea57718e438f860f0d0d4ae6301873e8d231a443aa875722611a46899875922b51a3e34786030d214ade89c91610eb645a295ac66b0e7d4ace1f28422a5630dfc1e382e8a55f03a40f952ad842e08641e952ab850a0aca954c4a10b6d4a9e3a5874922b54a9640a87c191421f02951c22707d20ab2950c3d918d94a7e0ac820490032284400529d887610f42db529b8a0e14ca94cc0eb04620ad294bc31125254a561ed8b6ca5270a141f483d2a52307cc0f783eb02f94a3e1f983f118f54a363228456a5171f54944c89d0fbd4a1e937841a903b22b420a87958f2a2072434c78310d218023f8c88d0fe14a1620387768fdf22943f7528382a200aa940c1d7040d49fe409927d914a1f2a93dc8ab0fa321943e848a3914a228a93cc423076e0dda93bc39d24eb0f8c211527387d20aba938c41924df228c4528812a4db0754076879387da07ca20ec7930f8d07c60ea81f0883710741d3841aa4d707342df83db03c549a60e785d307ea07e2933c38907e2106a932c69f079a16da931c4a309b9) (ReplayFast.packedGroup 6 0x73c0fd48498b964aba10fc20b043d08961058224843b082c10e42238416088a0f2c1cd03c9079e0e681e683bf07340ef41e1839a0782222c42f0889111e2178446889b10bc22641fd839e07f20fcc1cf03f1091e1068246847f083411f44638862118a121c20d04850906106824088cb10c4232481f89124fc23e9c81f0fa51f2640f87c881572194055484190ca218a408c86510911ef643287bc861f2044187478d90221e323cfc8110f3d1ffe42d87fe9063216c41847ad90b61eb2405c8a110151e8645087a0901b22944064805914a20123c5c8870f1520fe447883e8f47227c3d14781913a1e02300c8710c0120e64378600906f21b4300459990b21662407c8570b3120364298598901721542cc450d9082143224dc83709351ffe41c849a8767203c1d947fd901a0eca3d0c80b07650c3e3ff830e8f171ff418740ab8f4202aa006c78b00191e263c4800c8f031e04006478d8f1a00329fcc63f27f10dc60338370a72b17249ca540f80da503a12ec21504b94f1610993c4a6e308549b842218c5e08829bac43d26e9493e036924e8f0f10dc3c354af880e4aca982c43726094c5e21b9316a61f01e4987479383aa1e4a0aec1d902b91c563b18714851f085c1474259842a096212bc21504ad07b60ea81ec83df07540f741f583aa07d211dc213047508e61098238846f084c11b4255842a0952229c43708a51a7e3b2869e88db10e4236431d84320c7228ac43d0a2908d610982348407075c101420983ae0822100c1d70401115621b8454a8d719c4a35531580fa4c5296fc08125bd4bfe21b92fe8bf70f1c1e08376856f17ec36742b185620ee415b54ad8b3e138aa55c6450aa952a636c86fca7e300fc9f854a78232051a1bec4390a820df29dec3bf076a4ef2a52c59b0b3e137a22cc64108b14a5e20592968f8f1f1c1d98865101d096e1328073042a4dc433782d305b2096a3f3c8110fcd528e25084ca84b7096ca50c35d07a5527e24e84caa93b19ac39e5369841a0afc3749368a9374d9c340549980924f9a997c653265d525e32993b2a7fb4ff434054958b5a155aa49c21506d219cc12b5491893a1372361c5cb0d85507e10a941ea91f150c2c3548d90be21164508844a7e310bc31393f0a9174a94209547d886251f23a1c67306d21d0aa44c20d0592090a225c42f089509161068244a883083432a94409057194c415412d825a023a9d3c07d042a0dcc9d354878c7e4b6aa42c65308c1520e2fd8680a5ab085496a5481806206f4048547f823e00aaa3ec52b08c54fee10693fa912f14c4427c599109e225c42b52d586ce4b52a3dc655281551e6313864f0dd21a02a3bc139011d508e38486452845507e339941ea8eb1a5c35c487b8f3e21ec340547390f61e7aa38c6ef0d0113962e384e4a8df4ddc04553dd80fe4f72a36c4d70b6d51ae21c807f0a9611b243ec89f10f9139624e85b689c313842d384e48f4f22743d34885911e2212a34c29b0c5a12d4a1e54678fbe0c02a31c66100da083415f9462a6cb08349b25465808a0282a31c6930486222e36787e71022222aa30c63b2821115e21b804f08ad517e14d84b50199517608c80a29013229440483b2a85f199ca17545b841a04cc15e809326ee08faa05c20d281551662ee85eea8af03b40bc54558c6e1a5c37a86bc88bf10c422f545386a2503aa28c045013950260369409281d513e10a92d4a80f01b4a035409a8121f9aa26c43708ad512e2309449820e1eac41754218b5a169c2a648239046227c0369420a6cb090c18187dfa6ca1f7aa23c66100da4cbaa22c40506ea0edc21154438cd209a4a1347b1913a1ec2a20c3510489116621b845886630cdc19883d2a80f501ca018094a87f12742714095841a0252a1ec6930d5150ee19f817aa873149c3a04205840a4ebaa1bc14d03294f76333843927b950d6308861300550d7e1af83d2a7d710c41ab93eb281e500ea018830a86710e431b8459809e1162a18c4bf097216daa17c63b0d0d4c4621c866526210dc632c846086db0db41b883d2a85b17e49af486b913e21ac300542b842a096aa14c667284f18ec34654258006041aa11c33f0e455086416924ea717083402f80958cbe4e2a049c09300020252a0fc36904b5507621780350895504621b9410a83719849af5419a7ee1ae2a0bc1190291505614683d2a82713640a4536ba6d6208aa08c05308ad503e106866104894c563349314a81b10dc31d8456a6f308340da835126f2024aa05c2bd048550264088833249d501e218865d0a52118a9dec40d2779501696b882ca65f4cbc3f3540390b61f923c1c7831041500630a86de8a7f14fc9ffc53b0b6d4ff69a68872a7f70afc12153f98d764fde30a871ca7eb10bc318851708954cbe408883308c1155621c932e8aa7154c2d28554a7e71c24322861ea7e3146422553ef8c8a4cca946c43725194fb61ab93d4a7d719742978462a7d321e4048879d90b61e729f3c07101410df6338807508d90dee1bd83bf06f94f9602181410e894f8e31c868ca657082c99553d5841a4f529f0c1ab0352004c08b809ca7bf1f8c3d5c88f0f554f762a1846ca7b7004c00781a4a7b3003c0d353d7841a090c9bb8090a7ab195403482448f6b221c3da434d84e2028a1a4c34d076e0d2296ac08125a94f4e2ee85f2a7a332cc9e7c3d707b2)) (q (ReplayFast.packedGroup 6 0x4d1425382910e895626029928cab0f0a5c18055858c66555aa36c4d328d94fee32d93faab0713fc41f879aab0309b431e833b047155e61919578aaff18e4343557d894e55ee31a8448aaf318cc11155778642302a8cac635232955d632c802f02764d7aab9c31106f1304e1a88c12aae3196c02f8135059255be047956da6ee090aab5c6690d1955a633a8258aacf01cc05055658de611e43405563907e13faab0c4b1183d557e032928b281550162538461280a1122aaec449258a1a02aadc06f2ab3050404e555780720a5c9a25555807e0c841115553808e09bc9f355518a4e1192aa7c06906a20912407c847101d55363238238aa97544c43a55498622102c1bc55478b361542aa2c3e92555550e31e95418cce1a32a91c26f008e01cca91553f8c7a08daa9ec40724ed54ee97e88750d0154e631d8554aa6f20a43c78222aa6b09c4050553380da19849fd55318a32112aa97d0410fa954b682c8680aa4b1224a92552b80ca0af432a9364aa531b8434354d58cc65352a93c0470561549631a93452592112aa91c6690c7a5486a15825904724a5c11b551f8c9208e2a8ec3e50846546e1e082b2aa33192411b55178092114aa8ac5e1287d544e97e8222aa231794216550f8092027aa86c3eb0b9607c285fc0410c521a0443a92d725fa11249a284a705224f92267c655217d1326264859f099d542e330806d057e4faa865c03f2195542633a811904b1541e35a86fcaa0b4bcc24e859b09b94326329847908c220bc9a6883f10e64322a81c2db2a0319bc977538185b64e028c7d18f17a951f6035947ca9630a9434d94b0a9ff129c35c54fd880a1092a7dc5e91016217aa24c06706e20b04a2454f982a24c2aa7bc311068553d6146861ea9e716942d684e2a9e316ac2da84dea9db50141b854e58c1a1ae2a68c69d296302bc147547197aa12c48c55459a0b25302a20c40908514ff62bf856515f94abe20492aea327198c8c95369895e4cda991d3372317534427f50cb8a32111a863d4a528b1430e3e0926aa18301a4a204427880e109a85fd47b0de6462a858c4610dce4ff282cc87320834d3492748858b8e13123c1d041110a01cc3c1826920b11e0e44280730f06416605180a115cb010c0a34783a0b251c4442878300e646e413290f329ca2b949b490ef037243d2572d4e515ca14ac9b490f497ab00eca58478380e646e45ea80a10092010c3c14bd5a19601cc8dc90c70ca6019c230882f107e099486190c1026e1bcc9914885a08243ac442905928e242c492788330fce198403390bf232e2f541a794eca9df18c422550bf95ca42fc0c994ed848e0af48764885910a532c8794bd5a9da2f540c58cdea9db063c0c68bbea96f0914a018462a907063c23150cda5120912442d041110a51c4a5b50c989fe1a0425390c8a17f465c5404c21952230840c68b92910b4164a388075297e11b43268885297a43ac03190ed21ee43ec87886271139221686590bf219a019416486e704861f8c944888510e6520c36754eb84d202823c4c789020d53a602494e78c761152a38c58728e1539609b90eca9c7169c2f9519b857a466aa70c603266552ee332868ca8e351c403a91ab2975537e1f381f0a9bb102410050c98c421152861d0c921861d6c86554db881a0802a6cc3512811535e189815c8f5f1ebc3d954d58df21a1aa69c31702b91eae2e581ee8f131eac3c450c5a80a118a804c5a70be11e0e80490cb218e4314329806700761e0ca5854d1907e2092a67c5df04055336320949ea97b012403a94bca99701d48d554c980925032a63c4a1016d51a674f8ea10b6d4ac620592b0a6cf0f1c1bf51978bca080a8cac4b10891464e31b86f50d154166038905900264ada8c7d2c52981462e9b394c0a313464c8cb8485231d4606a608627007e21d496b844aa0b301c40508071232a46aca34826904e2460482c9183231201949f9847708de462c8c3863b08aa22342c4c5dd0b1153162b2857f15c951ee032947aa987195412154c18c4e1a02a5fc66d08d946562c39194a97b11b4301944ca32b51a403894bd232a02829b0c6530de611849b08502a32b46548778265296d52f6a3590f721ea1d3c87f54bba1ee123c87a51a18de61bac8d054b9a806503aa58c4b1266d464e23c846f232551a603880a100e251a4a588269235652de82090f321d643b4a59c06727e54fae9f5924ea96351a403894b1013a04aca599368a96b190422a5369a08243dc87990ed00ce194c3799368a96751ac87b875121fd32e66708ae9070a32e28cfc6f30de2467aa58d0f50eb643daa34c587070201c4a3491ab28e343d423b90f2a8d309d48dc9194a8a7033c01553f3a49e198415e93eaa7e31dcc05253df8bbe4a02932c5c903dd466e08393df04854656932919508f2466a9f5c8330fce090a9f0c6f90d1d4f5e99885dd29594e063378258a6d31184417883f2647140c2f38588a627177444652b7834e06ac20692af8bca4a02948c6370d0d49962478477232d46e633a846ca357199c23648a580ee4f82450c05f27ad227e0ea9290913b19549b4488f8c4651c225ec6970979221e8dc91aa90e31d9493246918d224ada437c05b28f521b6372946890cb017ca054863886e4fca42dc06d27d52166036945290af1d249c0485584164c4a429c5d52645078e0e681e283f7) (q (ReplayFast.packedGroup 6 0x76cb5e829b2d5e24b40158437099a5b0649f84b52d7f3b0c15e8de2ad7b367c6c78d9b057a0a6449656afad420a6c1dd83cd05665a8430585b50b46132c49f96af2d455aee21c84dead6707640ed96b2ad6f5a841dd83cd056616d42d184cb2d6d5ae6259893ead6f07640ed96b705365ae2b5bc1d903b65adc6cd82992d7324fcb5184370056182c22a56b789b236bc0ec81db04264c1c0158dab2d465ad6237898ead6708dc109860900555ab61fa8416927f07640ed893d127e00aab50c1d903b65a8401596ad1e62182cb5756b18b6a168c26556af8b6a168c2658454ad5b0eec1e682b304263aac6dd82970b6a168c21f84cd096224f2b50c3bb079a0accb528dbb0b6a168c21b84cd1e625ab4b508eaaad5b3b4c21c8f4b0cc210dc798803b0c1208dcb568f6d04de35ec09c847526bd5ab676984391e9601b433084371e6211cc31396ad10621182b56c66110f25592b54d2d7296d5a962da81d90b46076c10a802b086e10e430484cd2d4a36ec7988f4b00765aa4755823704c2098c6bd8f6d02721234b55c65326bd5aa621b8f312d430a5c258893e924710dc7988635052e00ec21c8f4b124609a46bd84752d4124ee21c8f4b086e3cc4239893aad4b168c2da8437099a5a94b4f56a7aa762152b52c5a30b6a10dc2668299127e5a8e25984af1b555a8603095b2ad3f182421c84372d3e0a6c259893ead3f07640ea8dab1b5e366c316823704be09841318da71a9636dc01a848d00c21bbc329868110f21e7404881bb02f23642b4ecdbf1b76188c1dd83cd0566368c0ec83c303b6367c17082bf125a0a646cd8213260e00ac6d584391b5e01b4239889c925b07640ed892d125600aab4dc2991b355a6606581e494af15c452b46ab8d561ac430f5697842e085416f56958b7e579ab49c199033e00aab48c58b0aa55a3e14582e4ad1b10dc21d84c4ad171744b0f93190bd15a2620685e3034210b2b43c60f0c061c8ab42c40d033a0802b41c49d2cfe1312b40c5bf2cee4b442f4567f8c8a5624a26967d81d207d22d3c5ad0b4e1542b3dc1fb0f971f2c2f45679914649f4201964d03f61b1407d84e6a92b1784a4a84e6acef0f8406081e4aceb09241715673822611a427056718c06183436086fcacdf02e407d8146acdb025c0a4566bab1e137ab34d3770489599e28385610a4107f620181fcacc7205420a459787b20bacb3144a980f6155a173c5970952147a171c2e707820b8ab32c1190db20b92b31c281053d5986124837aacbf0924b2ec5fb05c157ee3b695db072257ea299c72f0a65596e3988cd283df038c0f756598ce6095ab2bc51102b95956234888caca701e412a5651a89e1382b27c6c92c9b100c2ec876eac97129405b52e5a5ca1af2a00c60f28015926125825107411c3e3878514ac8f15c4571564586ce01f497556438eba576c3b656418ee207f693d81fca5e303ec97847f38fa21fcab1fc5c927a558f6364876aac77038c96656398ae21482b1bc49d098958d636c811909c558ce0c185338a0e157c29956318bb617cab17c1830a6558562529614ac5b1acc356861eac071754b01562b8e5e58a61fb876cac4f046416f562590a214cab11c39b0845588611383130685587e2e895d0ac3b171c2f8561781ba585ab0dc22706855866364876eac2f03440155615821a02dab09c22704e558463bb85f4ac1f1904a26560d8bb25742b05c0e5029558263378256ac0f17240f855c987da5722425c25102220b7a3e4c7c9109558163ca889aac071cbc3b655c98b925722b00c57116d108e63218238abff089c1a255fd87ca5762afdc71b0eb957e6233861e99bf1cc466f55f78e363492afac59d266157ce03c802a8c2b181c30a55ed8b9257b2ae5c26b2b9557c635a80e5056557be19f8720abdb1dcc9e94ba98802100c5d455cf881e573aaf5c4030eda57a693d81faabcf059c0f155e58696578e1e382aeabc3108caefc3c1055d57763ae95db8f2222a2aecc4070851575e20382e4abab1724a6f55d38e6e1db2ae8c3fd0e621db20f3c3dd0b82032c0b781e6ab9f04549ef55cd822a0b92ae5c0470141214642888aaab9303840f955c78f821ee2ae2c2ad2b870a2435c55c18c7e1c7c30ac6150d7149d6202839724e956fe0c1872906f156f612482dea1a317249654fc38b9207ca7d3d0d11f8601b40358fa69f8743447e180691f55434602e805f00c24342addc6352aad56e631e8047046d56de02d813301151f5e0dd95550fae024a941c077250556d63308242ab67555c09c936cab6301e4a8155af806604e49b695a0ab5b178c21647fd8276024a3f8c65500be530c122830907f20b3c3f887fca9df195431486f30d01208e2798822a96f146ca7753818a4e0d3ca5b47e980f24e02163c1910f090b0e31480330caa016c3cc879725fa4a2442a822310de530c122830907ba0b0c16388090fd20a7aa98c031091654c2ad5c3210439208e4118448ab5318cc193808b0fae088aac0c0512b01569e2f19280ab4b12fcad1c04f08a556863149556ab3f194c24080332b3b18a443d469d8d3a0a3aacdc03501215666314864f0dd254ecaab412d805e016c096559784be4b52acac5432371564e017864f02761b9c43dc87b011d564632480552899563e29e85370b6d0a8615083d2a163193c858558d8c6a54c2ac5c6350892) (ReplayFast.packedGroup 6 0x1740d7808a844302a409780cc800f0eec1e682b311ea001c4ab8d570442012473585a30b6a0124266829b096a1c165f980990e09088601685b50776168c1e48d4b0092011c02284cd1b565a6c6cd8ed31b6e198c11096a327c609c454f8da706860e4c62642219b22366c6d583bb07920882769c8550fb6209c9b44eaba31611224abc9571b2d36ee03086ef0c461204329887a9667124c26c8f4692af16d42d184cb02720a6c04183bb079a0acc259814b143522069b5808e8f47220441384488e0b04f450d42219b860d2c28d8327189d001e1e68705057223d401683bb0566001c11087a30ff60a6431793450fb221fc4ab8d7f00923cd24abc7fb0c5e0a6434986e50d522ccc02496a28f470eec1e682b3057208842da85a3087e13343d18957166704f46a54957808e39623d1c62d005a075414c93450fb21f6c43f88270f4636fc6bf84b5008a2ccc4ab844c8f4718b421f86930dca36ea110c02d0f461b941108d4b0092011c6d5969b1b3618b418093451ac74bf43fb42218dca0a6c18087f710fa4bf443682210ff71fec02a80491ab51fee6b580471d351e8e2da85a31b7e35fc14d8049099a3cd425a8bf30132286a003c3cd07861c1417082b911ea00b4003969b1ac618bc9a287d90ff204fc3788300800f0f341e1870505c223d41dd82b30b6a07642d181db260e133409f805103b6076498382b9005a075c00387a30dca3aac769829b06021fdc3fd887d0f3a21b40458e15035e06ec7a5ce3b1e0e3cc61b393da9d571b940ed81d9260e023c3cc879b25ae1fe47a547a39b7e3cd414d84b517e608b4124825f189a315c1c38f16800f076c0ec9307000e3aac79880930f321e6c96b87a30ff23db46df945f1e693db63728f4b86020a6c6d5862d2d461122798c05d00c2076c0ec930703ae3cc47a581a7034a3db41b38e1903763c2a7b6c05d1e96565c7b685430376070470d4f4b8dca1a4c6ca8f4b1c753db637286931b4e3c1c7a5c29b096a4b4a798c05d00c238847a78e4b0376565c78b4eab800e3b4c7558ef7890e3cd2769c4871b553aae372829b06021fdc3d196a30199358e016969b1b363abc09c86e506021fdc3fd887d0f461e744368e9b00a6381461e808b000e12cc0664c3d83b2075c0dd81af1d2e38b4491c36703491c1649187051cb130e6a39808e8e0b1c144918e7f0d265a6c372862f04421f6443f84b30d5124fe19081bb152d21c62e9967a8e0b30f41dd83cd056623d44918e7f0dca5a6c2d185ab0b6a16c4438802d1b36352c31793450faa4a2449f87051b3e24c602f93fa8e0b1a4c3728d9b0c5e00b49a287d910fe1aa497e88750faa1ec46b18db70cd2099cb518da71b36082c00a801707760f24029863b1b220d0c30f83210e0a24c461c86cd10d1358e3278681091a120424a8dab1b5e36cc029959523724b7c6c88d950a4e0d3c02e81af286d24fe1dd83cd056624fc5fb8d631b3d30f66cb85a30b6a23d402484cd07760f3415989231cfe1b94349969b187a18bc11087d910fe36eeb5186a89af70b040978300987b01240ed81d71d3612d461e8bf3058202640948dd492af38840b48a9e9247248c73f493b8cd20962491c5a30b6a076c0ec9307099a23d4023802d07760f3415986930dca24ec4ab8dab1a9618b44918d9f04b219d43348daf1b6e11d403090b092af1b9414d8957096a18b44368c3d18de220415f88270892358c2438d5e9ac7096433486fc92af0a6c6b5893f1d86096433a86691e4a3cb403084810c46564a49fc2bf17d124ee3728051008e076c0ec9307005a08b449d829b127e35ac70a813912ae3b0c4adc2bf0cb6017c18087df0485255e0ed81d9260e097c1318f071e5a06ec3278493111e51cc3fe493f8536075425a862d10da30f45998c4d11020afc4138449089a05bc7048d5104c6123470f493b8dca1a4c02381db03b24c1c0168dab1a96248c6cf82631b6e1234327888f10ea4b5c9b44923857e196c02f888b048523d61dd83cd056616d40ec83c30b46076c9f989230426086c98396b31ac600ac2668439127623d414d969f1b7e36ac6d78d9f2d3a0b8415f8db704de352c23a895691eb10e42d185b5099a0f340ea83c31b763dec7988f4b127e0b8476982bf12b6032c47a493f8cb200ec13082631af63db409c847500c2023c3749473298124ee73d83bb079a0acc2d185b503b607644919307099a24fc109802b1ac6086c9f983c32d3e0b84b5c96a092474fcc1dd83cd056607641e181db1dee5ac4b4d893f12460b8410a802b086e5a8c21b8dbb09623cc2491d69b127e07640ed892d2d425ae47bd8eab057e3b4c10a802b1276248c7b656a1925a07640ed8dbb1b7e0afc6cf8215005610dcb51569bad425a6c6dd56a1852e0a6c7554df19be20b0415e8ed69be316d42d585a30b62376415f8df09def0eec1e682b30b6a168c77b96a11b454fce1dd83cd056616d42d193f31dee368c6b196a189963a4c14e96b89ac7368c77b83bb079a0acc2da81d90b46076c10993072d6600ac2668ee7087212d4775898f08e611d4779826f1ac54fce1dd83cd056616d40ec83c30b46076cb5296a12d6e0b7cb578213260e5acc01584cd08725af46cf8d8f1b5636bc03293f308e611d46db826f1a955af614d96c112595abe1e183bb079a0accb5296b705be5a842da81d90b46)))) (q (q (ReplayFast.packedGroup 6 0x561ab22c4871d8551be02f946f27f51a2e0038637079a07641dd81db0d2e1bd435e868b055a08a4109802a9273398409f8d7b000e18dc21c85b5079a07641dd85a303b624e426396452d3b1a5c37a86bd055a084c0158229232559160178667087207640ed9645042600ac028969d00be023c3cc87970f364b5c944883f27f63cd471084b1296e3e04abf86e109fd5a76b2281db03b210e4109802b00a200bc76b8ec31c121bac2589583012613340de8e3127ba3b2ab22c02f2c8a3b0c74795bb25924652b22c02f00be023c3cc879725fa4a249fd8eaf2b763cd249cce61027e35ec3338439000e0f340ec83bb03b64c1c156959f1272017cb22493983b6076498386371272591676b8e8f0dd60a5c63586fb1dc524e6017808f0f3620fc3cb92890f324bf40ed81d9260e075410693fb1d5e0a5c10e8939126e2cc401580531c421a1c0b086e10f0a02fc27f559f8dea50ba6bdc67b1cc20f340ec83bb03b636dc6bb8ecf0272567c7b88d7b1e5a4c1c1568ea704ee0a5c6c189fc9af7567c7b8805f027200bc2588487011e1e643cb92d7251211242fc88651af5567e02f8139005e07640ed86eb057e4fec3f187e50ff21e74180808f052e121c75393071e59540e0a189fea90f07640ea8051067605da78dcd9f1dae3b1c78d8dd8a89700bc01a8daaa66b19649af40cda66a0332a24c033005e366a6bdc4d91bd535be054944a9a9f0b7c36f467b800e35ec33d8e6103b2076c9728641260e51246a58d5b052e00e4ad084790fb235bc3d284d91a9e08842538450a893124c33d4d7b8cf607640ed8d7b260e4b9624984851ad535ee33d8e6103b6075c2498d4b1afe356c37482972b4204f43ec87f91af60c046a782b91c9f052c0944c399eca51e4794467b9cc2355c33d8007027e393c6d986f31871393e7308d572892393c379969c9c9f16d42d181db03b2512498384c7000e190c72794750b6a168c0ed81d928924c1c2638e611c9e19ec37992e51e5212c468e52e59cc2355c09f94490de6076c0ec8213087200ac02885b50b464c1c263821b1c9e001ca388e151e6a591432786810c4a3ce4972814b14194b96321822d04524b92a2fd4371c7551267308d57027e19eca2f95031cb2567ca434e4f9cc2355c33d80070dc204fc727802f28925a74b559502ab5f0b6c74755038cf216d42d585a30b6251a4ad7959900be016c02e8f4f1d8e379471f87e92a065a8e1b3827cad433c94a1d8e9aad3b00bc09f85b503b2168c0ed9307098e5a74b558f24ad3b084c0ec81d503b62f54258918f1052263c60f8b670ca61e7c015822d0ffa014465a81671c3151266ab80071cc219ec72785b503b207542d181db08725124a438ea304264c1c0158f29098e01445ea84b11c3620a45b38d1b02d21e7c3fe5487ab5e566402d8f6509b2379aa24c0071cc219ec6ab8e4f2b3e39640038e611aae19ec72794490dc204fcacf843903b2076c109930700560144a388f351c2a193cb2286810c4a3ce400381db03b24c1ca438f3d0ea23c1c19e8720ac8b00bc43a887925ae1e7426694372c89512609f959f03b2076c37b94490f324b5c75d930717aa3d02b22c1d903b638b49838bd51c755126017812d011e0174a1b9448ab3f56bcacc805b00ba50dc725944989b23732727c13f0dc236cc61ccc392892366c31480332b3e1e7443c86810c9e19446df8e4f0a8252faacfc08f00ba567aa24cc39087207640ed82130c864c1c0158dab005a01446c89449099a567ea1b8d94a8931e643ce92d710f252dca3c94c11b8636fc32886550d2e371c6cf870926f530e60ec81db1b5e51243298061260e36ac01a8c392981517e01796aaa893366c6d7943b80c2567a9fac08f00c239ba7c8c5b50b5613727c6c06d11393c6e054812f2891360e26c81448e8715043a1467b9cc2001c1e681d90776076c33d8d831a9635ac3209307055a356cacc8d7f0d2e362c37b86ba924700bc0ec81d70ffa023c0e081b700be3a5c71689231d1d360e730800703b2076c3ad87550e9e360c9838e4f290e370c78d8eb32b5e566402f805b1f023b6c6fa83692a05393e6e38eb72b5e5664030805b1f0a3d5c26c8df89b9704fc0494d839e72521c79e467b800e1d543a7867b1b06521c6c3467b800e39843ad8f8d1c9e4b5c43a867b14af1bcca60467b9cc2001c3ad8f8d1c9e4b5c43a9479104a20fc3a787550ca619ec730800727ea5a746e584d9027e051452b85029b971bdc7c8946b1b953e363a787550f321e7496b887928f24fd4a1d86f71f22521c7c6543b806a189c22484a72d422f546e153f59f0a521c7c04e5780c2118a6e5ce5728be372a727c035087e207c9fa8e652d4a04e40478e4f00be075476d943b1c11393eb528139011e01843fe81b703b2076c10a964504be393c70c80572d45393e0ea81d71c9d5a960ea8d912876370ab22c1d503ae04e43fe808f036e0184b528e4fac8a05ec19f8e4ead4b386496a8dfead4710e401556a18c7e521ca3a8f84ad3f1a5c9bd569d9eae521c7a9559383b207540bc545f836e1ff2a1bc1d903ae150c0d354358c4e18a477380551d254fce11882aca5a70704048518b83b2076ca1a460d8c1a1b027bdc6371edb1bd43434ed3a81e1f944188464989b0d4c60349578c7655aa003c0071cc123d609e84b11435001e0038e7a899b) (q (ReplayFast.packedGroup 6 0xf3416f8d5b0776357c156808d0b6a07640ea85a303b6131c6a98d7f0055372ea2a84e29aff36cc04c8bfe9aef0f346ad83bb1abe0ab40468e61000e16d40ec85ab0b46076c6d78d9f1b1e10e42718d7f005601242638dab1aee51542678db69aff0f0c1e682df1cc2367c6c78137057a051c45a4d778b6a168c2638dab28aa12146db4d5b9ab6116c1dd83cd1abe0ab40468e61000e16d42d18d771f222cc46c384c71afe11e42378f2c9aff04f40ea8d7f1b660264ab08e6a9b6729244f080cb143128264eb8a09019627f26bfc1d903b635fc0154d878092583a6bfc9371af70a5c72c4d7788b616d42d58d9f1b3635dc6db82b709b935de23c8d73a0b253ba6adc3bb079a357c1568e61000e16d42d184370c12185c26386bd0dc2356c6d58d9f08de1984a858dbf28aa51646db4d5b87760f346af82ad000e16d42d18437098e356a6b3c2971d35356e30b86090d7a10dc22d85b50b56137437b8d5b1e81357e0ed81d9260e16d42d184c704260234023802b1aa6365c0ed81d90426011c01593071cd6356e25896b49aa710e47374d4b879a0f0c0ed81d702521364170467b88b63e42149c32317d5023614985b50b5613741498e610cf60234598c2b7000d2a76a0d8ec2943f04640a242b78c6e0ada50bc08f0f324b5ca16844893133cd46f187e91d8524e63348688888f1bac27f42b78dea4cf2046c5b503b207542d181db1b6e35dc7a3802f027e11ec21880611272023414b8ea704264c1c2638f2d16ce26244c780bd0056014470f82b70f32023a15bd2d70f0a058c223408d9b6e35dc7a3813f1272018423d802f0b6a07640ea85a303b60adc7538213260e131c7968b6718ce263c01580510462387c65a816702de02349b58446856f018423d802f056d24e6030847b005e07640ed84b11e5a4c1c75382b7a85a56ca149c67b1cee0adc00383cd077618dc14986970dea464c13182ad0d7a50bc9a5492384ce464a149c0070c6e0adc149829584ce5502149c0070c6e0adc33a893905260a546c584871e81220e24884871e511a2e15686be852b16d42d18293098e398400382951a9635fc6b586eb09621a2c68e42958b5616d427182b71cc204fc14a8263142d0a5673085b5056e168c14984c7079a0eec156829527ba365c4418923052e319c2588f0703823ca2491ce9703823a8a441cdcb0f324bf473595bb1cb10a5609f85ab0b6a138c4418d97052e0a52441c0fb03ae0f0c1e48a19173a046496f83790e521fee2ec95ea852b04fc7578e971c5a3a6c37581b50962560c6e54293800e18dc0ed81d908720adc10a802b1cc216d41e683bb03aa16ac1e4930700a60ab48dc84e30ff604fc4418293052a0d0c50f8a9d052e3a8c4918eaf1c0a1e6c3758c3d107e29b406584fe953b07545988c4b153a059c61dce1b0382384250fc3bb07920d0c6cd8d911b4e06ec1908abc942f55a449fc119140d0a562d585b104ce4b54a5d85508527076c0ec8439042a00ac02993070cea0a4c133868c8527075c07d867503960eec0ea83c906862854977811913e6278450c8a3114720f7c18484030bb207ec3e687a105260a546cd48839cc2001c15b83bb079a076c0ec9307055a1fec09f91b90a4e10e410a802b00a600b433a88831b3636442488db326224f746e38d9500ba05340d784cd2b521e5c6e187b127c6065413383551b4d220e2d585b509c6076c0ec8439042a00ac029930707760f24248888325be55a41338343142a3a8c70d8f0f052e24fa50ac3c307924c449ee83789107076c0ec8439042a00ac02993070c6e19d408c8a151d5e0a5ca948882942b076c0ec8439042a00ac02993070c6e19d43758883052e3aec49cc6fb0d0d220e31b8a1f0df61a341dd83c30792099c1248343084a28545098a1707063c823fdc1db03b210e410a802b00a64c1c21f8d4b1afe1fec3758297285235441dd83c904ce359c1a1832118a21a2e37d8d8a856f39841e681d90786076c6bd89391a96357c09e8c3b0d160b846bf82bf0cb61bac6a993071ab600e414b83010fee1fd497e8883056e4d126a9cd5f1a9616d41e185a30792131c6b58483096235cc98893dd1b0e0dfc6a9835718f91a2e6bd866708721a2cb58934a987735ec33384390b6a07642d181db1876392c98384c70d15392e0038d7b18761bd434b86370b6a0f341dd85a3055a567c26386bc987724e46af8d4b1cc20f340ec83bb0786076c1708d7f057e392c98382ad1ab60a5c61d4e4b9a9616d42d184c71ad612c464749399cc204fc6bd80070c6e10e42da83cd03b20eec2d181db1272367c02f8e4b2892131ca25808f0f2e4a249fd969d1b7d512672589391b3e017c730813f03b2076c98396b1289236fc866c08f26ee4fea725c9391b3e398409f8d7b03b2076c24384911b5636cc98396b128c24f74a248dbf1b2236540d7946e9273398409f8d7b0cce10e40ec81db005e24e4b5293071c963a3c24882971d9651849ee8e091c6201740d784cd2b521e6476d92fd043a393e18f87209c97398409f8939087235ec33396a52d6200bc02f8e4f09223d94b57931127ba022c7c28e4b0f2e197c1ab90ccad6335ecacf8006ad5f3d94a3093dd1c4206bc7254e4f879a076c2da85ab0786075c3628e4ead4b16d41e685ab0786168c0ed81d7098e1a2c727c2e11c9e138aac3ce9b0dd6) (ReplayFast.packedGroup 6 0x39ec37b8f5b1bea11eca0d8ece9beb194c24088f526bd37ae31384489acf1a5c37b86de9aa711ec2498f4697ab37541b88eae90c753c4081c8f5000e020c73d83cd0786020403d82df02064dfc13b814510c6357c4ff8d6713fa0bbc506412d9d9e3b5ca3c8ec28207020c003808128ce09ec03d807f00b2003c47a8863025a040c2498dea8207020c73d81032c1e4b92081cdb71c8a3b3c6a9802f0152040c3cb9487099a387a096c07b00fe020402c812d1b6e39146f58ecf1aa63cb2096c07b0b6a16ac271801d1cf61a5c321801f0cda187c03d807f01020164379812d1bb237346c78655005e023c3cb879d251221e49f686811bf218943848df4825b02040968797251251ec72e412d825a365a431c3c3000e01ec1e6808105be01fc00e8e7b1d7a376c7798da31c6a195401784932ae204b477d87990f2e1e7434b866d25ae4a2443c8bd527da3b9c78188631dfe189434086e10dbd519e00388f50106519ca388ef2a8cf001c03d808111ea020ca338d5328e3124c03d8145140d519e1e1800700f60f3404082df11ea020ca814f1b9e363af2a2cc5f10ee9512631b868ca6db01349b647ad8c6e1eb2a16c0532b254dde3208450a6db190c1558236a6c30504003533d80860282991c00f0086001a96ac6372a8108860ec81db0441468603794f0a33716d42d59340a3034daca404f2d805e04b405481030f2d3c8613695409d4f0af40da83512b6e4ddc11f4e4b879a0eec0ea81db01e203d402682ae9c5b07640ed8215010200aa3c0c635008217fe9b69344832316d40ea85a303b603d4077804f0989040e10687a72512090c11f81030bfe06443c04e1189261954ace4dfd857a28a26d5c5d903f52cce23d8b329b37188c3404d7f8276365a6bdd27f082d35de040956890331fb440c4d6f88f24d826b3c6f71d15357e2da85ab09c52fde15e89fe96631764b06927b26492c8ead089d99ac60c024acc47b2ae924b615f946727f523d60038e611b2e04bc09c8dd100de355a382c0410c6a2564add42218c12182c015408d80ca466a003c5b50b46023411082151c22131c73083cd03b20eec0ea83c903b6365c09e800704d2099413082ad0e0a10e4015804501320d0c6d988f5090a24b470a89d91392059c50948f59e5a3a9c14b88f48e0b1c147968ea71e8e12c401d82970c6a4d142378959a5921122382c5b50b56168c2d886f313121c145ea918f1052194c3c795a128d11c167928e9b0ca65684314953a800f023411082151c22001c3828959131311e42428f2492b31c14003822112b219bc12c82b91cc2365c09e86c5011a0854708823d16463c944c4865300ce35ba591c1db03b2088410a8b23005639844ac87e91b2e04f42da85a3011a384426384b1028e22f2591ce61000e1bcc110808d042a38446cb813d079a0eec02382ad28e22c8a382ce61000e088404682151c22256433782591b2e0f340ec83bb03b610e40158047055a1c145918bd510521e3cad08e589647011c4968bf08e0b1bcc24286d9125a2fda003c007044216d42d1808d042a3844263895923261fa47308d97079a07641dd81db1e5a12c4a7884390056011c1568ea7052e1c12508d6bb005525660468221042a384473081d903aa2564508826504c22c8c6cd8db71b7e36ac6d380410c521214a3c887525fa088c995831f1b2201140bf4b239cc2023411082151c222564508826107760f3415685b50b46131c2d584dd027a098410a8e110b6a07640ea85ab03b6075c21c802b013236cc2718129057235dc47a8485166128460468221042a16d40ec85ab03b628440238d5e94233984046822112b22c8c2da85a3042a384426383cd07760f0c1568d67005a01147c8956905720b94508813d1aee046447a4d779e5a3a6c79a95871ac65682508cdb71b5612145084d678b6a07642d581db1abf00ac6adc43909b92c8e1488b23008e5aca591c2151c2224b459184851b6e2cc614b8ea696470854708892d03b2076c33d8d77087200ac0168045142204f414b84b11d4e46849914a1183aa366c6db8dbf1b2218d4379864f230251e443a92fd044605bc5914959811a0884003863704d255aa496cd671b551eb637d86888443023473083cd07760f0c0ed81d71abe0ab411089590f5a0b84094812b125a35ec6cb492d942224b23d6c221000e39840468d5f07760f341568d5b16621eb26bbc5b50b56168c2d88daf052e51a24acc2211ab60eec1e68d5f055a0234730800712b22cc44798e6092b31eb4479ce5d057e39fa3d6c5b50b56168c2d884d91b5e51a47a382972b421bcc3ed882717aa3c947ad8e110dee2512110c3bb079a357c156808d1cc2001c1e182df1aee1eb46f888f312b200e414b8d532b421f643ed87a5104e08845ea96be844319040248455094e0884024918b27861bdc6fe4d539bd60af476749599d1e0af46ea48f38b6a16aca2a86f5269650bc26f47ad9cc235dc09e83c3079a0b7c6ad83bb1abe0ab400385b503aa16ac6a9892b11e60a5c06580bd1d3e3a3c6ea895900ca4d2c27181070f5a1f94acf8e8f28f63a9a6a9ce611aee04f41e183cd05be356c1dd8d5f055a023400385b503b2168c0ed8e11098e35fc6a9802b1c5a284414b8e9b090a3a9a508ca1101322fa2716c5b50b56372a708c1d903b610dc024802a9aff39846bb813d0786))) (q (ReplayFast.packedGroup 6 0x3aec37d95c08f6339ec3d895ab2af20a4479c8f41103f1bec9fc47f19e523a8c78787d78c6a1f5a3d8c6352aa91e3e3c789cb02d227723c7c16f02d6270a3a1c00f1cf60f340ea83c304ce248c6bb82e52a12282c4eb8169138d1c8e00780070096380214ac667001e18dc2da83bb0b560f247bd829509c60d0c50a80fb25be046409f81d703aa27844f98a310bb2100c1ef81fb0f9a1f040f285c3149504b6243800f000e012c0278e151d860dcc09f812c86e706f41b98f28825b003c003804d009e3a6c0258e15020600b444191ab0a4e199c98893dd1e7a38ec02e84cd029a56a43cb8f390f624f8c0ca826706aa3c1a081c0831cf6040c096845925ca39da1b9c1af28bd0b0e109804d005504b60968e76839704cc047412d8e46040c431885b001e013c025804d025a072c73086f3058613641b986270fe251e4a608eaf1c4219443eb8f851e2e0da49d482b90e86209441487f90f1e0c0c111841125f51d0ea3c94b7103e3e043a18c388fe3003c0eb887510f24b5c97e879d0896023c049805d0fe237fc798943718751fc66cb8c3c86e7075c74d8e150c523cd4327868110ea21e497e879d265613347a542c38de6013c0e5804d009610e473d83731d3638546f1862900b6023c3cc879d25fa21e41118681064e19443278f391e7a0b0c79a43738de6013c0e5804d009610e40418e7b03aa0dcc99b84a7029203d41488da30f321e7497e887910aa51e4a608e050ca252dc3f84da3811e016c6e8437383ae20a496b879f10ea023ca60805b00ba19446e68df906e64f6a6cbc16b04451fc67578eb71d660b0e34b87090c7e4dea0e5ce7b03aa04ac09f81351dce376c26c8efb0c9e1b9ca60887525ae4bf46d18d9701e904b642d800f0e4604b4095813f026a352c6ed412d8206216c025800f10c61c8c096808f0126017c02e8e091c6250dc0de8eca825b040c42d804d0096013c00a88630e4602e43ce88791bea04b402f81ca825b1e7443c879925ae10e473d8ebd1d8604b470486f30d2e19b4a5b94c11db6194431f8edf0e12187a0e5c6290f324bf4111885507ba1e7443c87972512072ca778e1129861b9c14082c30fe137d674d8e931d1e36de313886f8de61954340485b90c61c8c21c81031cf607640ed8e2d1b6e129c2608e3f1bea387c04787990f2e4b5c9448da3266e3a6c761821310de00ac03d885a9c3f07640ed805900be00ac1098e8e9beb040c4318db71c7e1c8c21c8e2d1c3e37d271fce7b03aa076c095813f01de365c9648da29c3f39ec26084a70f321e7496b88791b464cdca778ec29b6f1c8c21c8e2d10c6040c0ea81db01ee4e44148812b1b6e21543ed879d1beb023c6f2c05f1cb936de9c8812b1cf6076c0ea80f705560a4421c8e2d1d263a3c379805f0caa24b40478eaf0f2e1e74944887910de53046db48638e4610e408180831cf600b401a8033006238b49d588629b6f136442d48639d363854321936d055608ec19d827a8e47040c73d8f9110c61c8c0168035006636dc6e3c4c11cd536de0ea81db01ee0aaca5a8e9a8e471c8c09f8db70f324fd26dbc13f1cf616d40ea85ab0b4616c40ed92d725fa36dc7359337094e03dc14882ab10aa5aaca344db7a75639ea6a9c4c108a91c8e73d8697001e013c0268db70e46129c06f8d5325ae37ac7928e9b027e370e379943a9b6f0134007829101ba354c97e88551cb1354e6a9882d290a39ba6a9c1db03ae018402f805b1d8e379416d81288e470134025804f03aa075c07a812b0e461e64047806100be01747928e191d3e3b1c71f86270fae3cc478547239cf64bf43918e152d423a6c370862904461af4193863f1e711c8e97e92d71cf6189c22596ab1c323a7ca5b82231ea60c7c0b5863f01261c8c35e879d0e121b8443c8f570ca25302431ce7b03aa076c77580610ca6354c431808f0f321e7496b92fd10f2365c6d180f7286a1a0437086be9b47129c26093371dcd365e73d829105562154749486383aa076c4314d5380c239ec0ea81db0256354c016803501e213047734d53825639ec0ea81db1aa603c407784a709820a441558ee7266e3a4c414878f10a9354e095865303aa01347498d53009e3b9ca1a86532809354e07a829110aa4d3c2304b33852203da42dc1d503b6378c42d8dd490c700b401a80331dce3a4c42dc4c1055603da081c0070206218c03c8b331aa6216c6cf8ec72aea3b5a42dc00710c601e459981031aa6365c03b805911ea19546db944b005e00c46d18daf1b2a216c6df8d911f1a4de43128da72846370a6dbc655000e016447a808f0f2e4a24a618db7057e4d7c7754db78caa23d49af8f4e9b2f001c02c88f51de636dc7678f71005e4332599c00710c601e408188f51666365c7a38db71d9e00bca0d4d9790c62ccc0038059001e23d46cb87e50f3a023c01780312b2636426cbc8631bea2ccc73d8697000e016447a8d970ca64d7c230944b005e20bc3208da3107e1bcca7f84fe9b2f040c4318df51666365c73d800700ee01e47638e3f27da3d5c3358d671eb5365e003807900b20ae40888dc71e8e3b1c6cb94c29b8f001c02c88f51b8e36dc767802f0cc255ba6e3c00700b223d46cb94c31d7a1bcc5264d97800e016447a87e50f3a365c047485b9b6e36546cf8dc70902216a6facdf51b2f00bc6cb4df591ea001c081886300f2) (q (ReplayFast.packedGroup 6 0x1bc9b0412d9cf604b422385ab00ea53c22d5d3230b6a07642d585a303b6001c22c85f10cf610e4716802b09c639ac1e183cd05be12142418f5f1dde379c76586f5057a257427a895e8cf739ac73984711cdd111e15b9323025a16d40ec85ab03b6111c5088e611ba20f0c10a969712aa0af472e4447879a16ac1e185b103ae01d40398071012e0b7c2a78bff184238d471882bd1b990ade991919b01390a5631a80410cf504b614a812d264601d404e812d052a01d421c93231c5a076c0ec802b000e39ec22c918b08da150c1be83c907860dfc22385b50b56050427182b71ced1a2607286b8888f39ac0eb8485122625bc46d82c7831638a214ac0171aae111c73d93232342001c22c8e610d1226240038e7b0b6a16ac26e84df02321b6416382948d13075c2da85ab03b6137c9b08128888f111c73b42c783aa076c15580ee852b07540ed80f1094e03bc14885b503b216ac2d185b103ae1e6c01582c70c4e1a24a3486532aca1bcc43988c5052a4ebc82095af09b90b1e2da85ab03ae3c9474d86530de618a434088c510e60b1c82093af1d860b6c26e479b83ae0854a7893af05721e6c31486891e4a1d0c761479b8b6a16ac2d185b128d23a3c3a1c06d0fe11a2602087428cf752dc1939536888f39ec15b8f90858f04dc6f14295826e3752096c0171aad040e02086352689016635a80f0802f39ec08182b71f22040c73d85b50b56005c003807b0f36138a00bc0591cf6116421c80171c5a040c73083cd03b20f0c1e481db025a01ec26c964511063bdc01582e1057e4f74988837f129e1cc4743412d9cf6040c33386371eda357a02cc0590cf639ba02cc2951cc2005c0818e7b087238b4a198059058e352c0958de51cd610e471681db03b200ac109812d006a023c3cb928927f61364344412d825a3b0a163c439002e38b4163805f00b63762163c439002e38b473081db03b201640158213052a040c73d9433058e1bd40818e7b0cce4a42096c1d503b63a3c223812d0f01016614a81031cf650cc21c80171c5a39840ea81db00b201fc03d813f0f3637c4163936d055609b407b84a710c600d404787990f2e4b5c944844910b617e440f82431dc5218e71d8ec31e6a3c1c32d937890b700d422485f90c62090c76d479b8cce3dea163c13f058e1a260ea81db1d5e3cd40198781011e0a443cc80f725ae55f2163c1d503b61bac163829101ee129c22393fb2ac61f8a223ce8f1d8600cc440957a858f24b474787811d850a5673d81030b6a16ac0038447052a01ec163937f1b950a56730867b000e23d402c8e7b020636bc017808f0f2e4a24a7880791d8e4fec14a8f4e858f005c730800711ea111c02c801f1cf6040c31b8083079a0f0c716807f00f6115416f81452896023c3cc8863058e367c6ca8d8f1d4e369a163c3c907860dd40eb86891d8638c46ec842f096202a445d89f5058e28ea344c85b0d1238ec3cd8dcc90c739ec13691931abd216e7838ddf0f3712c46fe468987860f241c083511d4e0dd46f184b11475111e9a584a7000e007c47a8e61002e39ec0818083079a0f0c2238e2d00f60b7c0a28a272b3e37c2223c00700b223d433d8e61020639ec6d782b7005e023c3cd883f088e3d3a33dc1030cf600bc0188689289651846c846899cf6040c00b867b006600d431b86891aa63a6a344ce7b002e19ec01a81d503b60aac6e380f68cf719ec344845b1cc239ec08186370b561a5c37a86b90d76129c26082910556039442d888d10c604fc03087811539218e0ed81d705b601e4094485b80c23a6c09f8a16904b007c9c3468988b639ec08180070d120a5634b86f50cc60a52344c06111ea023c3cb934d2512398473d81030c6e209442d866926be17e432c8dbf2b662f5413186890df63e2242dc45b1e3637c4ada482580c223d404787972512001c03c8e7f27f6397214ac5b50b560a5436f474388924b249a24295824a137a096c4a71665005e730812d1f22040c00b8669025a39ec2da85ab0e860b6c26f4017802e04b40078007009a013c0168e7b02060f340ea83c31d863a3c763806108ea3e44331874305be046409f808f0f021e6414892d72afa03d200bc05f025a00b473d8103052a3e4433187430572005c3f88f570cbe04fcab747f18cc24faa00bce7b025a040c14a8f910cc6005431b80170d2e187c00780070096013c0168709027e017c047941b0f323c9470c96a91ea50a560078007009e121c23d8f24825b003c003804f020639ec1e683c30cce04b411e829526224f747bd82e10fe2121c73547f187920f0c11e837f11e63a1c714835718f50a5602f8667009a012c027802d002a003c00b8e7b0c6e220c14a87f11c0a04fc04787810f321e5c14892d7251255ec9fd84a728aa38823f8c04f1106017c026802d1cf61ec43cc879725ae4a249fd813f0fe254c42248ea31eca129c3c0829128a91fc60268e7b0bf218d41218eaf05721d0a3d8c13f011d1d0e34b87238dea1b7a1b9c6b901d61aea14ac88300be39ec70a8e9b1e520dcc09f948128de56a43cb8f351e724a2434b861f0e123cf432f886509b2378a096c13f1cf6040c00780070172012c026812d1cba0a54027802d0e461d0c3f881bd01261e6496b92fd0f623c1cac68e968f63003c003804f009601341dd83c9068600b473d87b11d3652dc8658eb3094e) (ReplayFast.packedGroup 6 0x1bc04f94b7802204a20c9c5d7080636bc0c99292a9371004b01543587fe50d2a2bc0710355236e46d8d1728ae521e1ce8c34a8ff010c156530fa61e0f4aa2bd457186951c614282df258203ec36294331b5551a61198922a8cf004c0d5545f8812108aa2dc2e505be19bc039942aa8af236c68b927528ae2f9446d8d1719f2516c3ba87310ff603ec07f8ca3080e1b64971545b91b6029468b545791b6345c2049276a75309f413a80732751512e0399500a86f01141a448db8822236c6a482fd219950d63648eff286749ecb2654238d8a1daaa0fc5d51c753f362bb81c891b7236c0ea83e91f9a0a1458189b713763a8c61a822713120abc67c86ad1aa6103c5988be4a5d30a149744ea38d663a8a974c40f25d1506607382aca537158494d540b83420de2a02c18b06b53f36581839519460fcc178841b1026228c61a877923920e6467c87310ed650143628fcd04e21c02a02c0891a594fd60c1842ca7d702242c081c8a78b176499253bfa926582496f82552ca64eae03e9494a72303b49c3c5cb293d236e96982fd1a924b4c46d9391186a2626205828507d2089c1cc8249055e4b0437a827491b70fa49d58285160626dc4dd8b8519f230d44c483db07e2089c46d82af0f7e1a8435986ad24fa005c6a9840f270d4eee1f88389082d4eae969939185e2328a9c3cbe50bb2062c0fc537f8ef23a32974c6d925d14de61d89280a5cb1b1497253618efa44f29afc7312c790b16162876aa69f1ca43628770856b0fa415a8342a697089c1585337844e206635a82b0851b0a3434f44a18942153a2cbc8190b2d4c9e7b688daa6471ca4b1752fba85213224c4c3e91a6a30d435a8988a5e30f6c46d52e581f650fa969c77922553b1e76388aca593371c949d27b03f14a466e395bf03f1483e2f286d9234147fe3e082f72373205420c51a1824e50fa8cdc2191e79465612992c0a31f59349788daaa3171ad49c950cd8ef644aa865c76505120f4a77fc5d91dfd43166d18ec68763048c9df42c587620b141ac50b187fe07ea189c12528fd04860ec83132525046e090811a8fdb05d4b3e47c58fda1f127c8c23127253e369d7800f0e893e2638e83449f0b1c741a34f8182e605d40154f718e3a0d227b6d2a508313d9693f84189ebf191c38e4f57a4fe07ea7a9d69308593d3e02594569e970f1c1dc83448237046c0154f47868a0d1c02882369e831ef440d469f89461a7a79ec3130055357e0398d5e9e7305cc01544a18b5a137224fc2e11e4a0b92147c49f09420a3a0c8c5a30b6a06442654f1b83e23c6c0f94f35a55a53d41e94f3185e20bdc6204f2d809a54fa794c079283d3c9603c942a9e37012c0794f1783e607c402587449e1f4a9420d4f0ba64e403c09890449e0f4ca49d792a29e070c541e94eff81fe07ea77dc2b506953bde1e992ad0512187a6adc43b1ab53b5e1f48ed69ddf08cc1584eeb9af64c92773c02103553b8e059828e9dbf08c41584edb9d164a5a76bc2af1d9f0cbc1e94ecb872a44f2763c795082d3b0e1f680ed05653af61ca841693c30fa411389e106953aee1888e30856b0f1c15a4eb78da21b5430f4eb387d607c2757c22704f93a9e2f084e29d470fa411986d7850a0aba369c6d30dae187a411c4f910453a7e2379496910311cc4404d9b80be3a9a6b7c1371add164632a8d9a85cf16441734e9b80be4b4a74bc5bb2c713a4e02095249d1f11e48584e5d8ca65592722c485231d133e24284ce9c7f017ca2d46c380221b0a6d3c6451b4d38ee20096189b1f12746c74a118b9e284215bc633056d133601884cc9c6b0f7caf34e3187d257fa716c039232938862bd94c48a1b0194a0541d3886a1432055c1d301550c3e108830e8f1708443c547ff88661ffa24dc433093537661f08dd89b8f17646e34daf87fa36ba70fc5dd287d30ee2ee8c3a9c33171ca4f4e11808255ea6b3c66b1acd382603695b49c0b01fca1b4dff807e52da6fec07f2b2937e620493de9beb483c3a487510e9e47fa424c1d51091367e2f28d9e8477190c11d485b8c8a216a6f8c4391c59379e02a95189bcb09bcadc4de3810246e26efc0552789376e201927d114617646e381f90e52060c2a84dd98b8a5a626eac5c5082e4a94b4c4dd18b7e0f7c2bf85e925a25a526e6d2ff08b20ab26e5c24f00de09da6e3c4030ed936fe12493ba9b5f1754ae94da788a2172cb3f4da38bb249f445181f906aa1db246dc5c511b5367e207812704113656338854708d936462e885e89b1f53342634d5f80de0b8a6a9cd4b0c3e1d8c18a92929a97093436b92c09a4f173c2df85e899ff0e5420d4c3d8342536a61dc5c70bdd06060c081f898730f045eac3b5055d2cce2eb818d03f12a762ef87730be528c62f28a17822e4a0250ac5e926321db2508c55b253527ce20595bc93c30f1c1db8989844e0aba4b7c2e105ca02b4af9492387d2578c1a248bb9176138a489c5cb03e523ceac884c891b7030c0f248c58ae233fa45dd3af00f6137211dc04d055608ea441c63f2d3d220601a86270ca6220404887990f2e4b5c9a6844b0abe395a440c653006a189c2bc856d218a112a12ec25d0859218e02f94c290b7014c22a47f180e24c223cdc5810afe15b469342c383b2076c161467b8a821d022d5c63f28310ade1938222825b526c1214017802e355c15b812d088f))))) (q (q (q (ReplayFast.packedGroup 6 0x1034518573d87fe2cca11cc2b300a208e2402c3a101491ee6202842886b7070c3db87b9100a1f041ad83a92b050ca638d83288f9f0ff43e7573b8bca102450b57398492589ab96c3092e590d761e9835d05bd5cde323871eae435c84667573587360e7418e4025ae46009430f54b780de52dc04e5419904a56d21b7c2292831055e1b78156ae67011c04d48258042006c0944025904a0094094415782ae1c4418e5731870e48427a9c12505c53bfe2f18f5296f31024a88477187fa1dc214fc4011dfd0a0e0b38b7881770a0c05d829eae5f06846cf4595895e3472162c8a3058a1654ae856678a1e16daa02d5f929994cb6338932ca78b05acb3347cfa78a1f3c4039404ae5b0a041ee87a0a80b1cc4a024ec38d6a3b0aa02c309070a5012adcc4032b72580a964c40b0492100c2ec8dbf25920dda961d2c30d2e5bbab95c3e728815c7e114971eae5305642db572782de420aa7ac68529e95c9615686970c861ae2194c3df06525b32b91c023003a04a2386c70d0e3d1f1e18487c6ae431c6c6a0571f81d60ab2b8ec7130a220c72b58c4032d615c6e18c8376ae3309242059470a95b166ca56571784925c5620592c0acff0fdcb3f57138a261c52b88d011027a4462b87d12b2e1b04dc82b570ba2565c2609f8fc0ae0f1d8c18d83d2ae0b008400980f0ae0700840785701a4fa228c8c756ff8306367ab7ec6c50ed15bee1eb96e6ac471014b1147718baa1dc2162c30905894c9e17883db264d5be63e096cc96f305ac5bc56f7871e564c71a56f58426085413a432982de0ca2b79c22901d60ac2b78c04301e15bbe30186dea737063c9cd56ed88125bae1f28428858b1cc416256e9adaa204ab73c3f705a95b9640996e39146580a0efc16703bd5b86202839b08495b7e333861eadbb059c0bd9072a5630924958565d881609241cd96dd0fa222ac6e3964d0e521b14b2e56dd8736100c2ec841303f203ec0c196db93e60f1c6df56d388165b4aaf5d5eb0f850b561c8841681670b5405952798492102493c539b87fa1cdc9cd8daeadb3094416f56d78d8a214ab6ad27d08255b4e93e88a325220f1c8c756d18c7a0ac2b67c6d90dfd5b361ef85c302de078ab65c3f1082d463e201918ead931f040f148038c721c7a194c80306515b1e009801b01355b1615982af2a9b0134aa656c3809a012c1a156c181ea4082b5fc53f223d33ce3988cf2ad7b04d47d755b7ab6e204ab5dc5790385519eafc946701e55ae60078178ad6f0d1c0288344ad5f011413955f98032003c07951838e82484a6d1c3fd1b461efa6d5c5d9080607e246dc4031b45104e2018daa85970b2c97088db08260e6461a48db8596104c20583112306345c5818be511b631d417b92912bf1104e8c18d1716062f941fa88db18ea0bdc1ec8cf907125abc2095183a4ea2f9467c83fb160617649e2873123053486948881295cf2b9c2c085791a412b9e57a857515cd5ad69ed9342ad674bac0f856b1882e5abe93f93c4ad570f8c9c456a98d7e45cab52c6d9287d5a8614580d7298d5a7631e86390691558e0939562ad331b1407d82e2aca35944171567f9d8e1dbab3ec28b2c95591610b821505c158be189962ea4f714440d25183a4f61db2814d1c323060a7481455e9ac9a100c2ec95e8846f0d0c79882368ee31cdc3b854158eca5052b1ec6db0dba187ab1cc19d032e00aab17c2e32d1e09440154f038ec63c0aa43c04b009a0d22630c59f0d3b129478d42cb91b60b2c630948725a502ce059869ca90f521c165559f81463eba630d59f073a318269cc5791a71165e2cb95fe8fdb172c1f587ec9a231c2495c871c95b72b6c2b68d10ac332144298560d8a2216daa05c311081a502a9bcc5e5253a4de2affc3d9083157e64098cfeabe71f3caf5c7bb03853ce61f581d50b9621243618f391d65579e27184e1094657e2ae9d2750ef1571e07d86c52a294a462ec840324fa228c9484f318686191c1a34c8b8e52155a630cf3118c2322a0c0c5d70ac20602adfc3450c863d1aadec27504fa01cc977428f851e0f4aaddc04502f1318617882ed18c156e645587d1166556de4518dc68f8b1f1414f55b580ee0692162c3f9114620141628808ab67013c9e055afa75e003c9e042cb85961de45818ecb1a2d56ae2578e10ab53102494055698bca50faa6dc6710e7d517e339873e85970f8ca2f82ca8fe7107445542cb994610043f994db080a56a4176828117ca55a477f823d059556a646d8c74a9b7328c67c87f329b62f923f9c0ff17c90b2e3f982caab3f300c1768bf4ab3b164c4228520ab2b0bf420d5593a54a105aac6d5c70391560e2e19582ab0f170c1ed958382d2078aabec7310eb94d7e1fc935eaaf7115497f804f055955d61f4823128fd55ae33786deaad31764201831106ee54ec964c72903064b22ab2c0d5016d558e36c82e2a0b70ec48cb503ba0b60d5481d55618d6a1bfaaaad62d0d3f1a7c30f41818a0e0602949c4030bb24a4cb264cf38e5e33caa9fc6d90ee951c62019470aa770c441ba55378f76071aa94d27d278954962f2951880b301641565519885a01dc940550987d205d407381ecaa07026ca7f804503d94496881904505924492a80cfaf0276403aa7fc043013553d6341861ea9e34ca49d782b2a9b71cc43fd54cd80860272250c5e109415316332873ea987) (q (ReplayFast.packedGroup 6 0xfa41578f91056502ce0598a2709b6135436c86f90dee03ecbd583e324ea108cad883bf0786102413d8129046e057c7c6978b2f1256bc5c495011e615e2ebd385cb1bce0d14322933a9f1b3e34be940b3afc2289c05986d90df21bdc37097ab083e0e5c1ce95b12f160644be5c5e72f955e2e07d8f8d2a025e2abf0c1d7144e02cc37c86f70dc2179cbd5841f072e0e74ad897cb8b165decbe557cd8b3a162c2a64b8fad162e3a5dfd7e12f9a5d54b458bbeafcb16a42d984dcafc716f461457e18b7e2db2befc4f109ee2d9aaf1c0f10462578cb615775ad1627baa43c4932b314bee04481c69e535a2c51c4dd587c23752783d39f2d1922f645e84e91171289e51383e92f563ca497d8f07024a5dd297dd5070d6a12742f2811d024610242168d5b09ba49dca4380eb25f55dd6a8386b5093a04a4a7897b900f64e7a150c3e9065e0cec75981ed0b420a82794d7751e0e01dc03d8f290ab212847104f29aeea3c1c03c97ab0dc210442f3858b2f7d3c1e51397ab24ea179c78394af080e4b041ce944f0b163ca471097bcafbb3e040f84f07944e3c1c9d797d3aa02283abbad7ab24ea1044093840924ee594cbe985e70b161b84bdf5487a356199cb49860b0d19292ea43977509d2292abedc3db03c95f3ebe7922108ea48cabecc217055d5f5e3e088152fab0fdc20b57d3a4f65d4abe8c4731fc95f3e240848d2429334eb458cd2af9b5a2c63d554b9f6e456c249954aaf970c7c7db915b1cea124c767954aaf9309ec37e860d25dd5f163508016a58b53049628deaaf5b0f641fb82eb08315e2eba897532eea13a4bc55775af4a27d2a43c4f709e25e945e84b898ba217a442e885f24fa1f04583841303c60f845c453bf8cea1aaa583c413160d3cc62b88a0a98434bfc22887870c8a0d22513d3bf0bce3084513849d0ef20f8c93a9277077e10242038129104a5eb4a4381792eea3cc413d860f00f24bbabd6c129259a172c9d797b900f209ea513c5e70ef20f8c93a92772f8a101c513807925de1a0cb384a278bce162ca809753144d30869df85e718421de41f18423077e10242038129104a5eb27a3c77907c63d1a610d3bf0bce162c1f597c90fda12742e597b903e61bf422c877924ea108c2048407117650642f084d718415f261f58f478ef2108c1df8f470dfa4fdcadf57c7a6ee1bf2a43d48727814fde31f93f70d815f16a4387449e8f5f0c3468f470c1e1c72be1c6390c7a0d12bddca3b2f762942525ca39149629242e0968aaf7716ecb4553bf8bce5eccbdd527b89e213dc68d857315c13ca62f080791e524efc2a68553024e49eabddd7bb0bc25eac20885e70b161b84be297c309ba16b424e854d01ea3ca4a8097532f7d5f16bdd85e12f560f8cbe184dd093a3182be1d7ab072e513c20885e70b161b84be0d77b2f7f447c7db915f221604fc02f9365857e196c9b257b1af62114abddce212f765ef62f3858b223e3edc8a6813f08f6293abddce210bce162c03d91ab1bc611b430786030e3a447c7db915f221645848ad805f0926189444e57b98df6503426257b78b76343aaa5d15b1f6e457488590f50c461644019954a9023204440d57b5880a101c96f57b3873a1de277dc0551df51c9e39397a514f126862de85bb134128562e88a14af630fac0ba804f03d95dde781871caa035ddca8057af8b7e16ec4f257ad82f208dabd5c5e70ef13aae257862d1d555ea61f5919b068e0d141098f80af4f172c26257a5880621c29d3d3a70a995e8e1ff87caaf4307941f0918484bb19cc9d3825caf0f084cbc3579f845a015a6d9c0f5223e3edc80b915b2eee124c6d9579d92a60bb449a579baf3622d417588b2af370bdc178892a97375b0c07b4b119736376458840df81be00aabccc5bf16595e5e30586190d811836301860caf2b5dec88f5793826e5af2bc8c5bf0b7a2dd2bc7c5bd14a904a6008800f02515e362788cfcaf17293c2788d1e9833281c5ff82f118313bde1f48ef6a5f74bec37e57898b7e16ec5be56018af65802bc3c21504e557961f495e4af0b01141a54b9197220e2c5c7578387b60f6459b5003a00604c409a8f94af0301d4b995003a00604ec7cc56bdad7a41123e5c5d30f9607e2bbfc3f51ead3b3e19a8eceaefb2a341c58a8eaef715fc2bd8a90aef3191438e4efb87d2013c0298efaaeef04f409f8f94aeeb1bec342944d099134262b285711a115dce236860f0a295dc697f834aaa7718f4a5d4a2980ee01e4a9d4a27a23e405c8af910b027a0afc51384e914515dbe2de8bdaae8b0f644a35741ae825d12bb6c5bd1a0d5dae27b8d1eaed30fac0ea8f3da55a3cf41e9576785820af488857538ae22962ba2cbfd2ea62fbaa43d6c3290e4d5c31f86390df95d06ba29740aecb183cbb1c6030e395d86109975f84325d62baec6b527215d6e2b88bde9227038c48957598c3a182c7c4518598da15f4553502ba0560a748c257579af607eabaac3ff10e123162bd88c4aea70bb450257518b7a5d3e2dd8d30ae9b03840a54c219c4242dc8a0915b229a11cc610574b8ba60fd4b3d57498b5a139a501c38914055d1e1a387091e615d06ba089feae8b0bdc1788be8939b0e2c4e64f8587b22882798cf311f095d0e1c68a369dcf0064773574185d627f28c7c8a324fa0a14205918ea54b376495295fe903b0fdc40e9602ae7f) (ReplayFast.packedGroup 6 0x4fa4a605349869e503a045d34901151f7ebb0921f090648da17fc7df05fd5d8623b846f244d5d3607184c8ae2701bc04e5477805e51dab83c033011d4e1602f808e90db19849c247a3896a00ec3d1886cadd3120c23b921ead7b196443456b9a69a1192112c04104493db67b6926a8b4b16942f74a53ad7229342748a52ad7313dc2788d1cad2b2bdc580856f15d15a0e27a84fb149159f600d96b8acf31a945fc4eff88123bfab35c18b07f61f2aafdc5c903e94e6e184939aabf35ba420d55bf85f257faad7c6830df9562e201960285ab0f5c16a55558b9e15942f454d187be078aa34c07912753e467c884e0a677100450a52798f2a106a059c0b32f55466e1cd9278910301844404d6f80ce35ba361c1d50d853d1e1ed95ae856f00f415b4f2d87be5a52757c11f2cf91b6e18d9712851b1b6c1464d5b879a005c35083bb056525be020958a89af59144b744a18bc259aa1a3c5d92cf108de1fb95fa8167128411b80b30dc258ec93a839d083e052c0a4974d019e036c08c81132ca6135c1a386f929a20754be5434782965d3406780db0292044c26b86fd1e5a0d1c30586130d190d1e1a3859b273e356c33393e31d5d0d1e1f58eb32fba0d1c304868c89af4db4bcb93f709ae3abe1f58f8123360d2a5fec3fd18f12e3e1ed95548943179c250877896530764b834b0790be3642250c237073a0e5c059814901f65cecbcc933a846f02cc11b974d0941264e53185671651128625097aa89b7045c0a444a1846e02cc25086f902965cec757977b1d5e0394bc8814924ea03ec5c744a1816608dcba685e70ef202cc11b89930232044c58384a10d06584c93a92ee894302cc11b83e9160e1bec7c684db1326044cb418bfd0ab21a3471086110cce19942f084a12c2e05642a64bfd846e02cc4c9968301ca5e4493a80fb2e765e94b458bc6960f02cc4c980fb2e7608dc75795072f2249d499d44db8c7251a211bc2370df2136c13d89930bce1de493a95b089b708dc36c86c501663d1c0a58149017203ec08b84d509b2136c58380e32ea25decb5e4b078ba257e4bcc85e917fa1dbc45388ab0f821f44bd08b0697fb0fdc2008bfca637174498d85e8a77f150c7944f4781665cec0a4927501f63d1c99dd77b171d3d1ebf1963b2f31158e01080f6846f08dcbd544d78c12185c36043478c22184c7c0423781660f8c4c98113021a158c35086fb002e0d1c21c84d309ae052c21183bf2f6a5b0c13d82372b7e18fc7a384c326753d1ebcb8f8117352efe21c8215277d0d1e2b186fb0166264c089811901f65cec12b85e7029649d422c8f472c76127426e85e11c420d1c5df57559fb212147f84f47af923d1a2b1c56307c6104412b86e108465ed4bdf97498af6552e2b88d248ac71bf49cf8563093a527cb1b804f2f714bae1a295890685158e059939f13260434089811901f65cec1f182572d06108c93a83bf07de5b0c5cd8eb302e64bacbb09751005612842b1954aacf75a2c5ae4021804205e25c7c5d1171e100cb3d574787c20792b5ec5d10bd22174b3c8b96ad07052c05955f990ba228cb268b968fe71fcc93555e3876a0de2ad7c3e118c9264e0a480b28ac7158c4ca855b132526b600c800f01ed158e2b1856f135931566ec8c54aaab564c0f2554b8ba217a4b3d885d1232243c451949aaa571fec58d551d8ba617a442e88a32c9942c607f9754a0970fd4599489587ea225277dcde309c11c9e07f90b08d3f5e1c34640b38166095e2f3858a816702cc34f87272f5649d4b558efb0df21b54757825720953bee393869f2f5654747579275082202cc3708efaaa3b1a7c1f487272f56108c1e083bf01661bec9bc97c3055e199c113868ca72316a42d984e2a097289cba9904b223e2fdc88553798df213827a5c5e10a9d216e42d8f4a9f331694ba44f2980fe11b26d9c019001e03ba630c6750c3d2e262e987bf24fa04dc0fd431584320c5234fc0b317121a7c36a86d90df21bdc39380b30bce31843bc83e324ea108c6d99789144e3edc8ad84931e5136ce24e85cb2f4e5a0cac8823298c3179c6108f9904f636cc1f5877924ea4b7c97794a52bf207ca34fc69f016638842f0943f09c25d4c233900301ea0fac6304f99a2b63edc825911f228212340998a0698c352b40f984e118c257e47c8cea708d93d3e5028395138d1a7e05984e10e4e1b84bd5841107c6108cbda97be862b0f1c18a869e9df71384a2797bf17135d4c513d6bd2f2604fc7cc47278e4e1b6437c80b30dc25eac2088397073a5824bca977b22b6412c88581372a551c9e05984e10dc25eac2088397073a513cbe0470b9df6114a368c61f051255521a3d7cf1fb25f447f8433f8c0611b2150c5d12c5108ce1df83b5068902ce05983e9144e136c36886d509b21b6437c86f701f61b84bd582a12f120cfc211951d077e0f0420480ad2bc60abc41294f1046601dc0128eaf07d23d3c1a397470e16155c2c38e210e4d292e0aa8178867f13641ce977b2f790a861f480fb27225d441508eaf24ea108c204977b14950a869c881d507d2136c26c84d5063e179c20f8397054256c415782b1079e0cfc5c495e503d616dc3c3858b0c9600942878f90867f0c7c2f3833f1a223acc2ce858b0a9a3e46710954a9f1b084cbec4b89aa1207541f482a1055e0ac4af283cf042e05cc0f593788787))) (q (ReplayFast.packedGroup 6 0x38e632487630e3938ce3ab8d849c171d24bb28f1c9b9f36dc79144b5896a112263dc48d2b35221e1e583c506ea08bc2d485af04f608fc443864d0d06198c333855718f636dc7c94c7b9f4e0f141e5837518f6373c1e783c505c23bb47648f5106a60afc6404dcf879e0f141708dcf1c663b641aa852f19021b2467a4dcf812a0d4c3f288312f2a393464082bf1c6d32063978c8098f70f3c1e282e107960dd47728ec11c723c3478c83570a5e31ea4bacf4308ea3632443c21307960f141ba822f04f618f411f87650ec618ac30f85a90b5e10e42ab83cb078a0dd44438dcf12ea36247ac84751e7d25d64ba835306ae38e26e7cd611d9211d476249758e5e25d26dbc3bd078a108c3bb48878b5216bc21c855707960f141ba8973132a1cdc78f8ee106a23952222c4451aea3d1423a8f2a888b11146b6847f1e4d1116238848b1ae108fe3b194c4845f1d8c1e283cb04c209ac117823f088a0dd444394db1b6e0f2c1e283750b5216bc2a787409b6f0df4ac883cb078a0dd46db84731e121d8c3ab873f2ec63cea6dbc3cb078a0dd43b18f0d0eae1cfcbb18f549acf359c78f87571f15359e3a897c098f70afc6404a578ea23c22443c23f04d6399c3a88e88888b09ac13083c5079601c4443946b06ee11142a188a5297e4e42222c26b110e51ac11f8445110e09aca3597c9047d221e117823f2b22152e23c84851e4d1116bdf8f10847f09bc73c422f84d6098413783c507964b6c944822f1e263b4477a84451c8e152c7a4823f06fa3ddc1bb8c7b277d152e117826f25b609848208ed0847f08bc13792db251209ac78982611da23bd42228e470ec6221c6f682bd00ca143411f80950c9a0d3c2a58f76910f09bc130826b045e3bd46b3843925b64a247898ed10eca0f3c2d983d10b520f142d0821309b20b847b9865b057e09044438353265a3dda443cf731e5e3d8477a86430c8e3dbc7ba85170dca1bf464e444580d221641a893fb1e9208fc6db8f72845f4b6c9a6928904d609841e283cb2692295c43a92d7045e0dd4443865528f6382c22280692a9e4fec6f08f191e2251f426c8f0c888b1d8c2d485af1c72373c7218f6b1caa1114720854f00da1d1c9fd866b1c9911163b285b307a216a42d08213087219c4996862b0c86191c71e8e49088a39427b5ce4306a6501c9f64e0ba8f619547058e391b9e3dac72a8353281e4fb61208e41057e13647264f6b86fa493c7204e0b8caa553c9f68f1f06fa493c786488784c2397a117c26104d64b6c9a48a5710ea4b5c443864d0caa08bcbe9488784c209ac96d934925121d8c4438e0b28f609141a78f6b2f7a19c42a5c54b0e8d5ef69a6928927f609141a797bd0ec65f2c3a3866b249e3d42be5c5270a8a118c3ad8f44af7b1d8c78c866b0e8e149c2a584631e193dae96d928927f609ac7b58de11e3213648208f0c9ed74b6c94493fb269a02546fd8f8709b2493c7ac4e0b910e098496d934d1c1611847644e0b84c209ac76092db2692295c43a92d71ed65f2a117c2610872011c3b28763042618ac30f8ec50c8e08bc76e8dff2762382a7b5c4390eca16cc1e885a90b42084c338837d265a18ac76686430c8e3b1476a84451db9221e443946b04c25ef2443c26104d6221c7b597cb00da1d447ac57bd9ce201b472f4f6b9e1a01b4760488784c209acbe797d1078a0f2c1bb88a5110e22947b597bd1e3d3dae45283530eb63daabe8d7cf04c209ac96d93492512397ca3d8dfb06a63782be7c26104d64b6c9a492892fa25f3ca3d8dfb0ea23782be8c26125b64a24be882411cbd5f46130826b25b64d24be88ee1057e13647c357d187960f14130826b06ee2294bdec7510e9e3c429a4d28926923afa452c54311495ed677287511e094d2677290c11c6e1d44782875b1de20df42a28eed26921d0296dc26b04de5ed477a8ee50eae3c04323875125b63c12bdcc6e71dda19b477e57b590e609ac130826f14ae39e2315c7650ec6084c21b86490c3d11163158517095e11126dbc2bd09b237b263dced106a60f3c1e2866d18f5359e21c8ed11e261d941e785b30ec60f442d483c50b420f2c1098649265a187c7bb83770cda0d4c63dc2e11ee60afc63d4a578eca16cc1e885a90b42084c52b84391ace192499697bc9acf359c7608db71e11359e21c87650b661d8c1e885a90b42084c6b3932d0c3e19b4bda87511e7d5ed6a3c87511f0d359e32186471ace19543ab8edc9acf223c3ab8f7e94af5ed4be897d31ace0ae452b8ec92f723b1252bc74314ae3c9a6b3d7d31ace3c34bdc8f08afa7194c32a8ec89acf1d9444797d30cd61b7c37094c11e66359c7a157d38ea23cfcbdc8f58afa31d943b18213086e192430f866b2f795f3e76097cb8ea23b82be4c75b0e9e3c7abded7bd1e3e4fbcbe0c7491e395ef63ab97bcaf7f1d447b557bda7de1d447c557b5af6a3c347a894790eae3c9c9f78f54af6b5ed478c87571f065ee49f78f36af73189c72e57b58ca61ba4a3c86810c4a5ed4a858ec4af6b542c9f78edcaf4f189c3128f3a813f01cc132809e825b01b409657a585324d12bd0c065057a04b2812c29920495e6652f86a514a95e5e1f381ecaf2b01ac2978464825b195409655eb82d257acac157938ae216ec6c856cb87165b2abc5c5df081210b2bb0c18b264a0e14af9554d867a55329f4c0350ca6) (q (ReplayFast.packedGroup 6 0x520c12245ff80c200cc2ff4d558c521a02640c033036a024263dc05f28ee4dac01d4c6187ce5762382c4b10e09308e37e82b118d500ee316803a983f18cc14b89d92aad2b5631797a4959b18a472e49758d2e5bbc35c4973986619fc611444b8082112a46fc5e70ee923466e487511b51109602f813f084921b602f8424889321b4224482b8caa04fc379882a914316cc2d49338911f0d5c74448879b0a1d563a487551b12061c6ba486f80e2026a431c2bf10c521b69b59384827304e402f956e8ffb16cc9da47dd80ce521225ac6f92fc90fe62578c1e807700ec25a4095812a0fe461347b180c200c40dd80908e971d8c33983690e7d1b96b63817c8b231d2c7804499857e2ffa1fcc4990b224bfc1fc864988f611bc6b643f98932164497f83f91ae2121c7934591ab2202542d985a1098e4db42624499893201bc2d483f90b66137a24cc047012a0282222cf4908de3cba1fcc3f90dca025432443f987f2111424c95911e5d0fe624c84952b221d8c795859107f23cfa2c8c7510e923c242c88f3a8dcb1264ac88d6c8933121424c4649808e18ae03a80a0848f083438383570c021f9c12344999cf21116109863d1c8508be3b186710fb90256117809504be098c10983410c8e39e474287571ccd08be1178e7086831d943b1843918c108be1a0822f012a098c6bc825f1ad21d8c22287570e3a3612222c09504c608bc1a08d7904be35a43238e3286830d0404a82631cf10d0604a83410c5619cc22287570ea238e47c544618de61b9c77e4445812a0d04315867304be382c78f43418902194c030809504be12641a08ee51e123c74230822d044e192422294c08c9300d443a887925ae1e746f5808f094e04ac09c81331b521d146f043418932025412f8341110219247b486e5036a39443a88f8b0e33151419d46e5890201849f486e11b6e3e3a324c7631ebd11863b197368683126479d8341037606d470b92f71c790d0624c8f3b1dd21204329806108c220cc418879f10f202443fe888f006236b47998e17068208ea24cc09504be12643ab8f088933025412f84810ca601849d9849886771d8c19d44998ca653043ab84458dc2373a19dc6730e79061e3b183f881571d2476e40959cbe061c4399289045e02540558d65088a16446c287490eaa36246ba833b069e0dac9ea8d5486771d8c33d92b51ae254cc6c04187845e02540558d65088a19543b285b307a216a42d08213030e35b421b86490de616446c286250e921a046c4932d26b9061e1178095015635942228655030e36143aa8d750ec61d246c48d8d067611cc6b883f98ce2150439e433b8ec65304a3c86e11b021ddc1cd92b4830f164404a40ab888a02ac0c3848100be4cba15dc627091a50720c3c0ab251221cc3f2879d088a195404a8591030e18ac15d805f0c4618947808f7f092651dc22c8dc48577124c34086f32f71061e04a859101564a2443987e50f3a1f8496b84452f4e124c32a8681030e1bcc77441878caa1a0402f80351bd613cc04740ab888a124c04a87630dca3a1404a84450676398c02f886d10f21e74a3b887525ae21ccbd3886305764feca3d8655048a0d3c1fc820d07021d243aa87b1085e00d46f5941d1bfe31ec38c8869093202ac455876a81571ef405581c3030e1e12436d7a710dd1ec63b18f3f256a3cda2c8c7630dc90cee731805f088a195404a93fb0f621bcc09f8591067a0cec7c18e230c4a00c4415c68128e64e122c8c05f27f651ec6f98649086e1954122834f0eca16cc1e885a90b42084c4438f87265a3d4445094770126370411d8f7d0b2221cc9a6886d031e393403b882a91431e5c9a6943910d9221e02f93fb0ec61d24443482b80be08ec0568f7d260e16440a888791c461e74018808e8f631114a3d862b0caa017c12280950ec619ac450882b28ee234446f87b10e9225cc4ba823b2e6e37124bac7632e6e3dfa4b9c6490eca0cf41138f7f1b8a130436048df888a025402f94971141234602f9477069e37ec6e486f3027e023c04980311c4e0cec11d91710b2221cc9a6886d0a4e063c72a807726112286315866b0cda1d8c7ac87490dca3d52443d7371f051ec637785908dcb0cf4b9b44638cda3d22222c09504da39e2212c6e5125902567208e791cce08bc1de83c507960254341866506ee11146db842526a62b341c58ad4888b084c31e8e432b2236dc4ba8f5c812b084c31e8e43012a399c443822f0eca1d8c315861f088a3c9c01a84871d923bb40c1876308c61ca439e873f0a8a06841a78f45038238fc46881fd9b8e17640fe44639d92017c7ac938b0fca1e743d84445878a0f2c222803508ea118c1bb88a107960f141bb873112e522867828ee10cc21a1c4b9838d11423e4c15f86f91f0d118e22284750ec61cf439f85270a8a0d3c2318ecd0382237a231d4b910d911163b18ec50cc2118c79f873d0e7e149c2a2834f088a503ca018e5688c73b14330938b0fca20c4030872f08f6118a04ace411cce221c11782131af218f47218d71012a18ac7238d6c812b3584330806d1aca0f3c1e283cb0cca198c1bb8d8905c2360404a8353057e1f9464088312aa1391e21f8e431ae235843b18e471b123b042228f0d8a8a1cf2760c66100da1d8c39e93810e7d391e6b88d6106a650242378d709c871d943b184392dbd3906117867904f5) (ReplayFast.packedGroup 6 0x3ae47178e9d1d6a0afc32d869300d210bc123488f8b4216cc26283cb078a0dfc4478ee11daa3b1414c84af0e62315a447cbed111e393485a8e4897db2fec5f682bf21d11d0e2d085b3098a0f2c1e2837f1d7e3be47828ee91c6e12bc1ab8cea8c9302547628f331ada3a7479b84258532109225ace8d242212d41388e710eca16cc2d484dd29aa198c31d86df0c920ae43a18e5ea42312d434750e9812a3ac414c8f7ca1871beca2c50b5857e0a645f44ed38cc201b4769504bad721f5281cc2bf188540ce09780de9e1b1d8c1e283cb06ee0dd43328f0c9f271d8c31c871c9f0701149a14f5d878a0f2c3948377268d3d463908e851e2357dc65d4f0782aa4a7c1da81f09dbb075c2e4939527fe10b25c4c3f507b616fc0f287c1171246e2760c38f1f2539560b481e09ca7007c15982af015a4b9a723c28513e6102c1e98dbf002e01dc35082c3055d379e00f840b050a0c4494b812103b6356cb61802b14525b62591c3c707720d0a02ac0551bce5514a8f40df852e2c8a069c01f01a6037a70bc01f01b6514a684d0b51f6206bc83a4b27964e2a3c1c88a8a964f0e4c1ca8c08963f2c9c58f4adb9a122b6a6f9c01f0c865a7a161c01f0586001a5d4c01327b12cce59984b3095e40ca599d0390962488a1d4c3a9082d27062e8962a9377032c80949b387b65b2a4d2c72f046d26861ca899d8b7e364498f891e932f430c42f498f87ae263a4cad27d114649a47889628931f0e3c20b4987881e57324b2d74b27960b0498d494b8bc61cf248fc3db2fa92466059877c919f03ec467443d880a10f248ac3972619243e2e88e3a921317446e84901880e4b02467d767224922f607082ac8fbf174421d46118afe5a2a2c1c3e12b0510f61cb95728873100c599443781824082014c11905c5007e00f802908723c1c00f84370d4210f44ce80170fbe007c46784c3253a17842c14437805210e421b9504887715fc2f4401f887a26ec45e89a10c22007c21d80291f2203ec21c84dd0bc204646f98f83175224544ca856510e123b62e89680919f00a421c97e4919702547528e9d0a2e3ad245fc3cf25ed00a601489bb087b10f44ce42e78a0e05a4173880c8b2f0fdc1ca8b8e8053165c4d0802884b70f9412d48bd917a13c427b898e91730f8c7a848b187ca22beaef96ea8c37189c020955c8b2f10ec21b85970c36131239ec1151d81186e2dc802980521b144d986d912ca10042b8931a8b2f165c30d89091eba00a439e88ab0fa2247c465829f0db2259239ec5d100521b14b26876f08021b6448745979be610dc21d80290d421ad430d89090b96131c05c86f72e56252c46586d912ca261c1fb82f70b2d186e30d899d09ee37cc465461b8b7e00a437b86c5087210dc48f840326365ba44ce4617896212bc80d46098c12185c92e874d2411185e3a487572425182690892610ea2496a16ec3f3083100a64e088b90c22185c36f904b0c1210e421d80290bba391c26f82dd05b61aeca38891e805300a427d89ba805322e430886170dbe3b74362904b0ab210e421d843700520464a5284df098e17842ee80e313761cf4201861b263616fc467473d91da246442993191a4d186e20195b9263616fc48040299162593445587d1116210e421d80290bc2137c07d8412805322bc45886110052007c30d873d117e069c397818d1ca643a472a8e170ee922e630886170dbe10e421d92db0bba137c08c88b9134a232a45cc997131e13cc45c49a589da13e44d252f7812a0aba96dc9bb1342184430b86df20963b742ac86c52a3a247a12dce3304b652ba90ac095079e0ef4157504b887210ec2f2812709bd3f5e1f384229f27412c93f96ac94a7294c27796829f1f560c0b4958c9f174c7c20b4f838b061f7a7bbc58522c93dd60b597609ed70254a9041c5830607127b0d7d703c53d7e38d90828f935b343e485209ebb10ec21b85cb01c6131a7aac39d01493cae1fb8f2a9ea30e5ca7e41ef8b9607ba7a2d12f1f6212048994f4388ea3ee2797cfb1225a11d48974f2b87ae5b94b734f2386220e5c20283749e3f100498d4f1d87ee2852788c1830e52154a76ec7df133939062ed854e9c731024ad34e33880e4d6a3efc7df08ee10dc7208439227d1f7e7198439086e3c747918f1104d23c7c79591b11c721f7c3708f110df21bec76e946324453cae2378f229c733cac71c915a9e573c8c239843722813c9e11992769e4710e48a64f1d88723c748a64f1f88de472a78ec6110c121a3421b8f109e270a5c81c4f1188f211bc9104edd88de4892719ce33087210dc76e8fd908de3f9276ec439086e11ec24392149d93536489d4ec1881e4a02723c5c72d1938fe2ee85b6887b10e47238e3f087a11bc7374e3f887211bc738443d9c7e391c21d843d1c8239ae2f585ed0b6d390621c8e409c8f10e421b8e6d229644fc73584771c2e4502720c48308de453271fc439086e452c23791589c7b05a483d4e398c2218243434e33892210e421b848308ee3f5a713c31107d2586a711c20f04221e8270bc5ed0bd64a726f9c439087617946f94e0b8f86211c28f4df3822e137a6f0c3e30851146e2599144889b146c226436386c6528234dc6970d360b92606c50d0bfa1aa2593c16b02ce2c9a58fcc0d163e05a45454dcf80e651926e4c05b026a124c0474c8180ba32026c6d289269a)))) (q (q (ReplayFast.packedGroup 6 0x4e401784251ab21bcc249813f18d62864a0986fc827304e401780951d523dbc6bc86f10c5e04fc01993450fb21fe441f83050822568c25397ab0a0104e601784250b661684265849902723dbc6bc8db90de212cc09f8c6f1436360c37e4139805e12642d085b30996109404a81391afa353425984b517e624f4322834104ed04e63798493027e04e225ac6f30932025409e81390926221a24cc095096a126475644b585320a5c6de41399846360c50c402f884a02543b287630c82116435d86c10dc21bdc5df8277096a0f3c1e282e1005e02546b08e911db2521c6d0402f812a195426386011aba3ac46ce8493057e00bc09c46018c520a5c3008d4c898f2fc45f48493057e360225ac0951d5235e46dc8f731da204fc14b895a884b02541e783bd055a116445f4247848a39e42128e8d012a0f3c2d983bd0b4239b432482470dee12d4263868a896b19341e783c5008612d433587fd05be0994315466b8086556225ac4b52585193603a88a0848f3a0432f864f090a1bcc3b287050c363554253887525fa040c14886c10c7e091c85f9390848f189c02082468c933a342128e6d090a189c37980950eca0f3c2d983bd0b42192426382ad0d821afc31f86f70c9a00d4335864f28f2391443a8d9d048f091c6e2466b812a3ac43828dc08c9b19ac6c04649803e3a3412284251cda121437987650b661d8c2d486490c9a19ac6c086f7110655ac6c282db0eaa137a335c0951aba010431387650c9e51e430d8875094e4b5c97e844b0206088c14886c10c7e1c6c6c2464d884a39b4326865f812a396a326c13f1d1a091432484850de61d943268a4d0cbe55ac16d81488cbf08542d985a909ba138c1a080fb022e18fc5eb8e850e921fea326c6f3027e00d424286270eca1bdc740864f28f2186c43a8879094e4b5c97e879d0896040c1118093011e0a440b5805d0d8218fc00f82150b6616a427180ad0c9a3894728804b2505193696b871b0895192604a82771cbe121431386f3012a0f3c1e28c250dee0b845ff82bf1d623604020882a8c03124c2c8c033105512d602187650b521b7c4ba866d111a0394b89446384ca0b7a212ce6d0b4216cc2628245012a109425a864b0b22007c23186ef012a1d943b184af090a347424f898b0dfa3ad430f866b0e923ae2231c01f012a0f3c1de82af0eca1d8c7548299095e1bc46338c6f127a11bc37e84630c3d164600f85a10b66131404a83cf077a0abc3b287630c9a187c2c88ea9053212bc49e4591890a12bc4c544b5848a10942d085b3098a02541e783bd055e164425a86510caa12142578c6705323ae43a58e908b231c5c04a83cf077a0abc12283810b520f147548299095e1bc46338c6f08de120c37e87611e921b1426c88912502228cb268b9e896b1214377862d093e12bc25a451780e64cf225ac0952aba00fcaf78e06893f1bbc316804105325a9a212c0951d5a3dbc37980410c6a1214212849f298221d497e8e4f0445127e328865522e21d2c76a4425803e3dbc04a87650ec6192c7bf84250c9a195430f82151da9109604a8ead0c6a0104a608875048f4b5c97e844b0e36088a122c01f1d1a02543b283cf0b661d8c1de85a1048a085433482670e96187c34787ad27c6188431d86f9055e13141239469084a127c7368e7d012a396c14c84af18cd127e2d085b3098a025425a8e9d1e660a6428b93e5093e12cc6d645178b6616a46b6813f2c6a27f225ac5a10b66131424384b528ba35f225ac4af1ab2127e04a93e518e20a6424cc29b1b39109604a8e951dfa3be47748f011e0a082c0208693095e10bc32b87071072209cad5844d090e383c6e78d64848f3a3412282670d1e1be49c842459d1a1d941e783c5096a091433384d90df2353a122c6670b661684123824528521eb49f184c5084a3bc477c8ee91e0212bc24185171a3510961e783c505c2199c3468621012a0ef4157868f0dc216842d99429098a109403a8f9127ca126424f8f7d21d23cdc2578bf2893f127c76a8ec51b42120c3d1449f857e2ffc2ba8c00893302547b38ea51d9a3da46da82bf027a307a212c3cf078a0b8404a83bd055e192421284990906121c6ba449997e2127c14c84991da9127e04a8e9111960afc6484425812a0f3c1de82af1b023d9c874849117e109161238095079e0ef42d483c50b4209c486182e1055e09142128d811ece3df487484910de224dc24f8c6a884b02542c88ea51d9a35d42128f628b23025437585911ac235746be82bf0532310c495849e8b230254248813f0b223b547568595857e196c02f956d2e0d164637585b30b421644721863b0d0a13142ca86488b23025449b895505320afc748424584e202547788ebf1d2a3bf46b28ef90cb6017c24880330d2618bcab88ddd00f646ac300946b1e0a1644398820d048a25c43f0872b10d516463b1839910061642300c0951d2a00cc02f8ef10b5216bc2a88e37047e06dc1a796690121091e1e783c5030e091c1708e6307960f149ee837f0e86397c32f86011d11197e9ee8e2a8c03082c740865f00d20d5c12287e7057e25444a78e430e56188434286010d8e320a3a1c3cb078a0dfc04a8eb11d223ae471782bf0dd60d5c4a78c83093f1a147214247830e0f2c1e293dd06fe199c04a83cf077a50a43d693e30d1a127c15786210e86223c7588e911d5a) (q (ReplayFast.packedGroup 6 0xdc45c988ab080617643e881f9030611121b8c02f040a0d042d483c51cbe399c9408f5d1b8e2e4a1a0c02f047e081433c8095068209e46134341805e08fc1028679012a0f3c2d98763077a16841e5806f04ea51941a18c0b064a4fbc38f863f055e2fc424c84c527c90816363874b0d8e1d0c746802f047e18041a08371040a02547388e5b1d0238ac314806b1d1d08161e285a900e61d0c746802f047e18041a085b307a2137c3358141040919ae00f8095079e0ef474687650e8655ac37b82af0ec64dec363802f0b42527c24c8c670cd636621b8c01f068202543b283cf0b661d8c1de85a90b421c641b8937b2ad61bdc15784df0f46527c24c8c6711a219ae04a83bd079612c4259866b1e2a3ab41a28f7f0646312a1b8c71906825ed41b8868b0f061ba43aa88750cbe4bf43d183bd0b4256646d4932b1b2601140f980f88f47010caad47839f0e1d4478c43718d165ed474086e90eaa0dc47384755812a35543aa437190e64d341b88dd28eab3a643a88eb88d8f3a34017823f0d8e18023a1ce8d005e08fc30083410e864d743a1874b847e19e4017809504fa309a3a1ce8d005e180411f8db70dc20d0404a83bd078a0f2c03986c708461de43a1945106863d423a1c5e7057202540958e631ce2396c06f8d6f1b3205046e946c7868211e473843418e86378c1e585410cf21d5410a83410e96190404a83bd068a1b1c7a84755842a0d0431f87430e971bf46db47438796378c2a083c50cea4efc1bc92df0db236da363c69f0ea21214784469f890a3cfa345c6510c9e3e1a02ec03300ba0242083c137020d19ae322863f1e65180611f802f1cea1d6c73345ff88221dda25ace6706463a121fcccc118a61a9466842939b1235a41e283cb1ac20ddc626423f9cf200bc74680950eca0f3c2d98763077a168411f85ff100636dc37d82af0c4612d41498601064a518426283f9184e121c78483231e750fe604a8e9d1d5a121c1fc4601812a0f3c1de82af18162fac243847b0c020a6474e94291d41180679994291e9912d630084b51ac9188e00f978729e912d6605848708f63ba4a148eec852702546b48d5d096a0a4c6c245ff803e02543b28763077a0f2cbe185ff1c86187c334862304e61a3a311c683242117fe309869e847f39e40178095077a0f2c11f8f93068908fe746802f1cf20f141de84230b6616a411f86230eee4f7437c84dc847f3a3401783c5077a108c2ff94c91d1a00bc11f83c5077a108c3bb86fb0b4216cc26286f90b5210b426e8095079e0ef474687770df60abc9e886f9005e16cc1e283cb0cce01d41be83791f224f9424c8a97188e31245cc864d87125ac211fc3c5077a108c04a83cf0b661d8c2d485a10b5e0c7c4018325008a18043119461098e1ddc78686f90df608fc17082af098a19243268019003601d403781770aae1e0c78d8097111d193600f831f064a01143b2876301421a0c342861f004e05f2324c0452761188e1e283bd084617fa300c0951dca3a541918f008bff16a42d085f10ef10c9604a85ff1d323ad41928e068bff4d6419183271c25152e31b84608933025424c8e951b4a0a7477c44c780e609a4a3244618df61aea222c375182510969a6845c860b412c15b4247873a1c82122c493090a35b20c3c7632ef100be0178e628157152c222402f848e00bc024960f015504b6ad0930129dd02ae123802f0092061c09680ab02730994050412d809216a41e28a17013902ae0558245048e197c21283cf078a04e415c82e105be1b1407d84d9060a0a647b78f4d1daa18a4379812c82730914123802f0cbe061c0558049084a1d9423084c7272204e4362866d0c521b7c37085ff053237bcbd08ed48bff18a45ce964d11561f4420997a11cbd131eaac849918d911860558187048e00bc02484250b6616a426e84df0d8a03ecaac8499060b57a45ce41878c9a00ba055c02f0b6616a49a08245048e00bc0558049013a16cc2d484df009216cc2d081410996114a055c0490142197c21283cf078a09940558f6f1da20a64378813909b21bf47b982e1207104e67b786f10c5e0a647688ded057a019409b83010fee1fd497e87a7284a4d12055c2650272123c766818727de02ac77041398cbe099402484250eca0f3c1e2813905be4e4433686df0dc20c1423082bd091e37a40c393ef1bf61d246fb4461803e1d943b1892b0c3e19142308df7091e37a40c387491bf51186a3d87e30ff204dc1804305853239f209cc3cf078a136437e82e12ab211842d985a1099612646378c43057e3df42598dc0805f091c21282451d1a02540178139060a131c8cf8ea91d5a3574750813f00c236ec01690c8898f0254263935d17e209dc2ff887510e64bf49a68855000200cca428d708bff1bcc5668d550e5a1d2c7ac44c79ede35e47a4813f0c5e11ec2ff4305884a1d9432086bb0dee5f9209cc425012a1d9409c864108b21aec37086f7060a35747508d9d12b23ac2182c2971b7235346d8813f287504e604a84b5027e04e47568f6f1b863d3209cc4b5027e1264027809505321bc47548ea100c24322017c247048a3a3404a802f027212d41828ea905323dba25ac0951aba0a646be43059d1a0914123802f027239f424986f3012a188c14c830504ee3a4461297a10dfa13646eb4305812a08541a086451d6a1d243a58eb88273) (ReplayFast.packedGroup 6 0x1c94b9389ae91b30e541c588d89b07182c00a80270c3a084c0bc8f709aeb239c1ca83f7120a23444d74d71842e086473f8e8107a535a61cc8d6892ff204c93e88a3128d25766ba901b1ae2360c805494d852e3a4a468c3db11a1251e20996992c99235646a8933166224324a1c94305d625724a2c5792bd5249e10a8217081e152a492c3d707b224ba485c5d10edd23de2b987828f6f062c0e195290f6d0a768449007053a422a465c4172c0a1d7a230c461128a22cc17c88c288c322dc4bf82fb1269069630e8461080a184c39f892711ee101c20483ef042a00740138947073a0694465890b0bb2249446987310316434c15e82bf2c81232e48588d30e62062c86b48a1929a232c45090d491970d5c46591a4929b471c46590d6928f084c23083b52ebe23da493c8f708c210141da82190426249c1ce975891ef1184204891b08c2101c4b081cf08c210141f788f712ee251cb96896a91ef085423085d9114e0fbc3e681fb07de1dbc36288ce88c300bc23048f18e6225da230c60b0c3a23c423083e307ce108438f88f71ade239c857896b02ce2412230c94708c2085c10c83d30426396414c8e6091ef0054013817691e3108c1f183e712d6241449496f511e24fc44db85d11ba2239a478c6130c161a1a2a5c11505bd118600b92ad08c2152a401c4852ab91aee8c691c3052e40c22a5c6bb12520f9c1f188f70c32085400a82170c3a084c01196f5014a23c4401854b01de0504891913521f2443c8b782df209e0c8c15e894c91ef0f9c1f18015004e10849c6896b0c16187438f821327991aee1f383e30c16085400a80270c3a084c494827304ee10849c6871f0d76084c9e688f68d771044473896b0c32182c10a82131f5a059c839907120fe017c35d86f50dc24d948404461802e4ab423083e7002a008c09580ef2a011186230892891e31864478446188c20f9c00a8023025603bc6da96f5084204f48104db587ce0054011812b01de0f8c30c827111e302942a5861d0426406c89a90f91aea200c497832322dd11868918461084244aa230c3e7002a008c09580ef08c223c48074db1842e08641f28f8d2f8a0f4a6d6c5731c7936a62e393d280b30f9400a82170426008c02c8f8c9b4b0fb40794da18c32182c93683ed0d723e324a2c2f705fa25126cec5d7031a253a6cccd9908f6121c84b4d999f4211bc7cf4d9781123f326c9c5050a3d1e863d096629b130f7cb7b4d838532403a6c0c12b003a360400a809c9b0324a4bc389290c1618741cc839b1b021c7c6c1812b224e4b84bcd979c9b0724a4305861d07321c7c6c0839b042a085c6c1840b05c21b643bb917c9b070854889812b2e46414c893979b057a254a5f4cbe90835360649483991add35eebbf841a88c3186430596f508c202926bcc8d50702182c30e8219042635e41c9892f07c63e226bcc8d5072a24d26bacd7121f20a5c8914d71853a0a6c8764d6f92d61c6c4d748f1924203044784d6d88160a1417281d507da0f4c18b831914320354073802a9ad309249864d6780ee01fca524d65af3228826b0c2e52c8a046a45fc3111bce1d8c04a88bf079e0d126aec019001e03c26a9cd7b03f1353e89d91310e9e44ca6a6c5df0e95349e1f982eb254934761fa82f11eca1c9a68dc40f27bd3246160964c98df06342b387ca98d7045c8cb4c4d881e04541004c49888215dc8a04c47881e2542621c51f02be3aca612c5710f05308e2c59164983f217421d4c0b8ace17a2600c3e70b923f0c5ea81f097f7173c3c14bed8e3614825f5c5671a4d2fa698f85e897af0fdc1ca960324de247a5ead78b111e37e25dfc5d30e4d2e761ed80c123fe5d1a5c9c3f7131d28661428a1894af0a149718a1985be4aac6f982ac942f0a1406a811f2c95262e42e89759146562a4b8c3db1ec1256e0e48f41082d25663bb85f292ab49f493449518bbe4f7c00f842c929f0fd449ed5f303f124de1ed839511a3564cac147c98b8605bc3e44181831a0602151c2a305520f4a465c35506a2469a450d0d706a6433a224c035090e1122447c0ad0096007a443d28111070ed40f94839850a2f54960444b80ca4fea0e5c03d25ae4bf46cb844a80b7016c0e5405d835e0172411c6970cda08fa3fed055026a3efa3c1c5bb0bd11d562ec840324fa228c209876f01f61b1470f474b8b8e17ca00fc01f25051d0e00f8efe8e33007cbee46d3803e5ea2368c01f1ded1b1e00f86d0862b007c18a46ab803e3cf234fc01f2ed11a2e00f8f808cd7007cb1c461f803e416a300c01f2c5d16a600f963c8b43007c79c44d7803e579a262c01f1d6d0c4e00f83128763007c1d8411b803e046a24cc01f1e69111600f84d687a3007c6a943cf803e220a1b8c01f2c590d0600f86d2864b007cb494293803e1aaa13cc01f2c2d091600f938e847f007c30f402b803e00aa117c4312d790816136953a830f4604a9840ab8cc201b44118e9f1aa900be017823f0c0208141a08679012a16cc1de85a9078a0f2c055822f28d64efc1bb86030cda138c4528279048a50441a18187064a124c149422f81560f141e58375045e0dc40c3869f090a061c52b437181560f141e58375045e359a055c09507964d7433c80ab27de1d8c1e2827529320dd46b394e10e7d0d06102823f0cf200bc04a8275068200bc10285a9078a0f2c72f8e672502))) (q (ReplayFast.packedGroup 6 0x906224905504863efc01c91570cb60afc4a093fb0482120c034834f22c6229485d4449826e090c7df8449203e010c03282bd0072455c03a84cf22d6199c2c8859502061f543ec87a70ff2041c18080a70dc21bc48b880590c6e55fc41186db0055165601c91570cce0a647bd91708b2300e48ab82431f7e01d4a6585e10cce019407d91771f2250fc37584a3125a0a4414c91710c6e1af437d917e889318d414b812f015212c4066424384864524243859122d6090c8a4863500be04fc2ca84490f0245dc25384af052251548b845918486452431a8033091a20aa121c05f0072455c121916b0b224feca3d917709b241522c8c0330fc24bf4ad08ad5203e11648b842438066017c2c8897720aa0af402d87990f2e4bf49448ad5048645c42fc84592aae407a4bbc03922ae13642ca91768b2300e48ab863b0cce017c2c8905509b245dc09f849127f6458c3f29411277e1e7484284cd217516462c8849122c51646099803922ae18ec333803328224efc84290bb099a06bc3cc946f25fa45dca178ad50dea45c201cc0390b2211ec7df4591807216444b7c46f22911646a648590807325bc01c8fbe92df00cc09f941a8b2345ac314896f12ee16447df4977807225be23c916a807300e46b9916a8647416472e4039a96641540378039203e010c82081410faa20844b7914908b2543c8b882710c5e2b5414c913b007a087c84283232b1245ea01cd50b22ee54bc01c866315aa56148b8917b0dea55fa4afc9352686455c1a68ec921752506a8591570b2a3efc03a812b027a533480f493580ea02722cac13f0b29112e13082ab225244549f2844b20a91b9e32786e7090a530443a92d70c4e200c7088001006a43fc7df82612252227488a49338eae44ea441c2030402166c441492b8026003c0d548bf808e559a25ac1d904f2356a1e7c40b2d2e0a1416f8251079e35b4971892b0d8a27cc25a8d5b07a60f9445f95cf187a24cc54a8c1d17ae30c2499cb2116560fdc40c8993263524be79692d117d522fe14289f3125e2e5c2059697050a0b7c128892b25c622fc4f98c0f1a425bea497c40b2d2e0a1416f825112560f3c25a8d5b07a60f944f98c1c896b102c97186d908165a5c14282df04a224ac1e7827903b20f4c1f280e5017235b497188bf13e612d45cb95cf185230dc2778c34896b30746148c0f165a0fd41c88dd2879f102c3b1921525c60a1416f83cf2d2e22fc4f984b5181d24ae20583b7062e0c6413c8a56917f0fa445f492187b6204c40a927d0f8249a40d981e28c03102c30042a3812a0a8a48ac3d71d81197e2e18e54896b12d432f444d807e1132486c385273521be022886e884f0f942134905880a245246cc2651b9d1f7623c87dc844b18d411248d5812a548a1e8cea307a10d76205835c8c03591430048d39dce519a26bc5e109ad1c2e9bb870a8e330fac38c46c7898a1b1a461c0951d9d22d62f096a4903316ec6174725850a3b0a174c36705d11a7e7c585e88933039440c4219876a28c20bfc6fb083e5bd202cc69f043205fc1f28f8d042e084c156805901c203b430c860b0d72258410a88d308125c8c24c86f7119e379a24cd117057a415a02cc8b512c2085c10983e5055a02e4482805901ca269c2e2849903c2057c392839d125122d64b088b500b3016446382f5137922d6482896b07be085c10983e5055a02e407289a70b8a079424cc7bf1146085c10983e5055a03944d386891f1a12644db877311a637a41f7840511e21daa24cc4e9133105fe34f8217042612647c6927307da05fa24cc2190d3e260c46183b507de22d410b8213055a02e435a88d5042e084c45e89a7120a12646e948c3916a23544b08217042622f446c88d2916b2434461895f1b7222d2461c2f105e6230a486c213042e22f434488d987d205fa46ac96105e2231a469c6a1002e4ab410a8e5f1d1a0afc37b8d70843308644c1869f005e370210cc2190d3d12661ca88e6843308640ee88d3002a085c109802309320ed47c682ad01e21ad446a449991a6085410b82e10db2235210cc6190c26182c10a82170c3a0864109890503aa0fb47c682ad01da1ae446c82e109321bdc74648d98816103c48d88e7166225da469c217042622f4482821507b6234c45989271235234e4698213042e22f4017817f070208641f48e4711b1234e1ca88d291ab231c17e89bc917b0fb445e469f8d3e2482459c97f2d591a7e6bc860b042a005410b801d0d3e44f4b7a9787220a0274a6a9137057e24ac49382e10816235234fc2170d3e24cc6c088b3121a24962059738921b1a7c4998399125e069449a89251af224ac1f98417102649f44518f2b12825a244868c919922104a34fc1a5069e0e7c34f81a5126a5e6c495834f0c26085430e88d50e7e1cc488a82bd022e415234fc34f034a24d43098015042e007430e802311aa1cfc398840f1d121a7c6ba4de9842a445c15f912a8d131864305821704260ab43448f8c819b00e406693449b7b233c6de4de7a0a20afc8214ddd82820ab26ebd4bf1119374e2e28b8e9b6336c40d24dc585e64a1cb274dc387b60fd42e9841902623d5a6e0c4071b6136f68219051057e41126ddc3db1ed936e617e82f512a536de05982ca9b6b03fc6bd49af87b617140f147258432084c1f4834282ff25ac013801502fe24146b7860b0c3a) (q (ReplayFast.packedGroup 6 0x1ba401e403b8066452401c84cf22d5000612090ff007645c4894803922d6195401991490c4e13648bb889d0dd251e400088732aba4a24253844b007b391480f403b848243fc023803922d6195401991490c4e00f4340887510e64b5c944803b203e017c8ab808b04d644a489d947b2182415485d81412685022e01c916b00664524bc081412252133c82a405f8066452401c916b0caa189ca96803d807245ac37791288073033488a80df00be00f401c8fbf0066452431e80472a86455c0479085011610ac050868d22f601bc3318dff20aa53b48bb408b80723efcaa990bb00be00f4066808b2229023e01c8fbf2aa642ec02f803d019a4454ac0808ba2760dec609405f80be00f601c8fbf019a00f488a405f812643fc31e805f2a82455a02fc03312dd00e6066911500664524045913b00be11d48ab9129007243fc31e8f2080bf022c89d80332292033488a808f020e421409790ff04da024402f81870c5a029a097c05f0c6a061a083c08b2276033488a958101bd029e8c99170812345dc047808b2276033488a805f012643fcac0908529021e5c9448130811f033488a80df011e42ec045913b019a445402f8033229200d4ac0826d210a06bc89480910f321e5c96b92891bfe24c48bd91772a9a464c80f8c7b22e1023e045913b019a4454047809321fe18f41369129126245dc331868c811f458c9ee9157019a511c88a408b819a445402f8033229200d4047808b0fca1e744188e9b0122458c0da90bb27ba04ba047c033090e4522045c0cd222a00cc8a480350376415404590bb1b3644a2045c0cd222a017c0199149006a06ec041808b22ae1ff404787970f4e415404990ff27ba01fc8b180a7210a061c2fc88652251029e10980cd222a01440a8802b014e44a415e81068377022c8ab80cd222a13648bb8131926244a2045c09321fe084c066911500be00cc8a4803510b23824a0790bb05720d3c04588330f3e06ec0479085025601440a8813107625062098d055026644a2045c0cd011504be92791568127024c066c033229203341348fbf090e00cc8a480cd04d23efc01a8267227644a413190ff02621e6497e8ad5020655e48b88291025e45ea098c131210a00cc8a480cd04d23efc01a8267227644a413190ff042a016c64090552176223c382901e826300cc8a480cd04d23efc133913b04c643fc09884870fad06ee23a87b0819b03347df9129043a06eca34421d819a04c47df80332292121c10e41319f7e04fc89440cd9d0e235487f8517048644a482a901f026200cc8a484b1015218d414b80cc848701cca2e893a843b052450341bb80664524243813f127d04be40f917e807b09bc06f4033807a00cca30916a81bf090487f4033807a56248bd8757043a44ec01e958922f6189402980df025e090488a826522523efc01987872c1e129c8b88ad50dde0a643ec92fd10fe21d435485fd0d0104be06f809304ca124c7df40df81be3efc2498c2681bf00f446c80938482445201ec03d2251022e927911480bb12f48bd403d807a0872018c031092604fc99a84cd0126455c85d81bb2b2e44ea01ec0df20aa022c8b59085007a090c02e9171025e21d497e95a108b2407a097d16b0b223efc8b5849309b204ba02ecfbf007244548b5803d04361bbc56a87db25fa1e7443a84931aaa017432790bb22ee1fa4b5195b0848745ac31482430fb24bf443f887504b245c43778299089216465669156889345c402484d922ee50f4253845284b318a43208e5d0aaa455a121d5a110aa2b5480f829122e213049f2412fa2ee193c3748d5481bf564487f8039222a022c8b59085007a090c15c82c122ee04bc8b880df1f7e04cc12c40df811645ac9b880df22750966045916b2b2243fc842803d15aa1f6c3ce86ef0072445402d84cd2876125485d91571bfa458a097d59121fe00e488a808b22d6421401e8243058245dc33782b90c52190422c901f025e02a4ad08297019a1f6c253879d08aa003c024825925de3efc13e84cd06ce42ea121c2431f7e04cc224917108b2407c379903288931bbc190cad505322762121c039222a0124190901f08b2090c8b891570dde2b5414c87d929561fe48bd83010256027c49943218c5204bc0549033052e033437784a7296a45c2121c45922e22b543ea934d0fb9022e045821dab2243fa045d08504824454894803d0c76510c7df813f12ae099c89d824306421144a2684a7009e407c14b821d0fb21f6c3d2879d0115090e0dd94612109090601c912881bf4fbc3ab917a807300e48ab82431f7e09048a4953922d61bcc224905509b245dc15f85910256050406f901e8b2309048a482431f7e00e48ab84c3809224d2224c2431f7e00e48ab8241229254e48b586f3057a51ec81981370fc6407c3fc845906020a648b842418892415401c91570b22112482a82431f7e196c37582410e0a407c0218141217e257c8b542418dd6090422490550072455c1218fbf1d0e3a24242848322d6458c33394cb277e14dc85d946d00d224b41488299052e45c480f84c327c9090622490550c6a01041218fbf0072455c7438e89025604f480f804304822b54081917105220bec3a284a7098612ec2ca91770cb62504401848322d6458cac794ca8b2b112482a803909b2455a120c44920aa00e48ab87d5251209042c8c4d922ed) (ReplayFast.packedGroup 6 0x25b20e5c7410395185e21a84310e5e580c2ea96188c27170c4d8460b8526241a2fec7732dd65b022fcc7732dd514d621a84310e5e14d22d4c395123d16660e78435086616643e981f88b4317242f844ff89fe4b3c454958a8a4b11648a545238a46163c2924595859629722c8c3f705020f643d04531850a0edc18b82af25560134012452d8816092417088b3078e0e049644529aed634d228dd27d1146324228cc433086a202a28bc40b2cbd13fe2c7858d0e5e14c226bc3ed01c24aaa266c38b071a0e1c55d44c5a25a44cc239912e825f01ec8d540cd819a04ba0bcc04b2e0605e225ec5df043210b225ac4051b7e598412483c70e525bf417044ad8bca12742e581bb093e0f141de842d003e07c224fc1d51e0e16da230c6b5258d112e296852921b511261f681f288570454171441f8bba52421e8d0db21be14a486e43b1a0ea0dc61b883b114da05bc57143b182ce05ac5b4437196922af40b48cb684c3098445f43418c7e1a640154015802a12d2192c015111d0c8e00a8822862700546234303802a254215dc01517a90a4e00a8c0084f300547294259802a385a069c01501a5007e00a801e848700543a14241802a390a11fc0150e3108ee00a86c6843b00543454219802a19aa10bc0150c3d085600a85a8842700542d041eb802a135a0f4c0150989071600a8312837700541d8411b802a046a0c3c01507a105fe00a8370814f00541a04091802a0c92045c0150525016600a82788057005411f4025802a00aa011c6e30dda478a00ec59b0859005649480250122008c00e8929004a00540bf8026804724a40128015012205fc01180278bce4b4a011c17f042a01641488461004622dc176956312a5008e0c388c6802b0244494802502fe022c00a897d0046061c4604023842e084c45e892703d500560488929004a005400ec17f00b2249c4c182eb12c10056494802502fe172404885df0be6016414884610c16085400a801d004e084c011889f289a027407982770df658da045c0911252009410a8015003a084c4db85c90bbe0874053808b0be606ec04e8276837700940f8802328c21bec7c696371e35022e01280a7002a007404581bb03d20274a8088c68377182c30e83eb0e3e35bc846408b804a0244053815f011612742e485df077a0ed40ea80270c3a16dc76e8514814f024410c8929004a02442e48213042a07cc0f881bb04e6029c3248141299d06ee494802502fe02442e4812b0376085c10988bd03e6260cba28381082a205c3dd81f102be4e542ac823b01060504a6781c511cd08ee26d8090843b24a4012809102fe177c2e4895883d7250c4be41a590ba23da048c929034a029c1cc8090834b24a4012817f042a260c48d896b07ae0e44b7d85d91166204cb3f896124fa1b14467841282ff06946d081a5052201641f28f8d1cc644ac0bf8db0804b24a430c86130c16085430e821303d606941f282911f1a0164731912b1b623704204841f04ea1bec3449397004a44944b041eb9aea260a0e5c733000106ee1fb88b708061004488892712a5061e17b8058826f0fac4894131a64a49fc933412f8c2e404a083c0e30b96179408b888681bf038c9c340cd8c2e146a053c60b002a007430e80230e3a1b4c6c140938e620002048c6130c3a1cfc4788000811f1cbc000408b8b92005401181f11b4a499202fc1831915017611586d680b7092c7a9403da62200e63a68000806711bc716403180c602a43c44001807245ac0199149090a45fc0008fbf0066452401c916b006a00f496b8deb0962407c9b4917100be016c8ab84a70576189c04591770c9e1a04439887925121e746e4905500f602b402e90ff042608ec02682ab01ee44a43458863210a00c488a405da5fa00cc8a4803922d6189c111871b00ba45ea045c033229200047df8035007a4b5c01c916b26d245c402f805b22ae136437b87fd0292293202fc03922d61bcc894405ba25200e48b58033229200047df86271102458c72e865310e64d3472b85270b0d00f689488750f3200cc8a480011f7e00d401c916b0c4e51e402d917720aa136472e9156800300cc8a4803922d6189c01e91572252000443a8e5c800300cc8a48001222a01cc02f9465210a00e48b5862725ae4bf46ff917b011644ec2158a91039643fa045c073007245ac743932b21fe011c32397651ed5017e0009115007a455c894803922d6194c019914904c243fc24f917104ca44ec3ab917b00ba21d4566405da5ae4bf47088103094e0a449fb403d8002445402e803d117e43fa01ec03d00024454039805d28ca42146bb944f1bc6150c894805f203e010c09c913b2a9255da02ec03d0ab244a400091151bc600e48b5803322923a1c744826104ca43fc89d805f203e1bcc045917709b2134482a958f026e023c41e84ff095e1d5c8bf805d22e1023e0199149008200e48b5862725fa4cac1119085063e07ac0bd408b807245ac37980332292193ca3c86e7217e21dc25690550ff220fc09b82c106063c74281405f80661c148a4403da2c600f4000911504ca44ec01c875b22d500f68949163007a0004ab39114807b00e48b580332292010c0228047203e421487f8519129900ee18b9656800344a40009157007245ac01991490c4e0c8a000c24121fe44a401c916b0caa00cc8a4803b20aa136400091770116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1475195451e06485407580a70242358221fc49d2c6e16dc21f8d928f13161c9d24743ab461e1c932468b87d61a22326d30b25e914666a2864d14b61e9c28c868b0e851af625295648d17345457f878907ee174417886bd0d1631ca3d3c51914b6193468a8b810e86296c3d387898f1232823d3c5bf07ee17441ed82f11c424c8228cc5191a891e9639091608e67174439947a199963cb45bf479faa4a084a3ced2e119411e662dd8d3c8f1313c49078d328a332bfc3ad857f199a1c8469e85850a311d6e93a87198a6a33da326c64d1a891aa61c48eea8c9b2f8c3548a5b0eb6345457f878918e61c64326879799ee5c6461847899a2a0fd42e98aff05ee1a2eaff881b10821a2a38cc3db170249b438c475b8eb6296a3c0cb89027a370a3adc5d117c634546508d1d0dde0f6c1ec8b8118e61af6bae87188d53351435e86a88e8713ec6a346bd8d7a2bfa399c57f2d011aa657f8a5b17c61744650829f24fa1aa238fd68b17851c7695582ad14320c64151471989e234ca382c8f71a751bbe5f18ca1286a351a373c3970da75b4c42e46bd97c61af4363cb3119ed1af6b2e8c308d532174345c8f71a791a262e48fc303e2012c25ec40d097a02b49ef453182fe14c2340c40507363f5a337c16b17d9191e1fb82f324e238ea30cc3950d3d185e18883992591182eb8088128b4f1dcc63045358e82024a28fc5c50806374c6d197da8a3b0f0494844358f9a229c6e38dab0e52060c21e44338ab210c2002c51d000a14d42df8435086607342e894fb0af6237228ec5350ba200142df8435086607342bf94fa89ff179408b943e895b0fcc9934005800a14d21d5c4090bc6185c71c42098bc60244104400587560012218c5a71d4d10be06b80e900490eae2b889b084870474256400589fe26d400283ab0a6a1744121891d0c8e182a121c42f0bc610241218e39085a057c4d883250a3e4b343c38e68875714d42e88005130a23a421889a90b7a0eaa218c5d11362172c30c843087570e541d54431885e10d428e42438bc610bc2188e3908125e5c056842d0486013c8a08543227d002e1eb871b0016105a323c5bb1361185e192842c8c1710d421981cf0ba653ea1d7c511033205cca6b4005800a240c30583ae8c270464a8a43af800a240c2e8843508660ebc27f88ff000a240c47596892d1623e2305c5bb11f9043e4418109821e0424012451f885e10d421985bb001114762dd851d0a3d17060879684875f073ca7d43ab886a10cc2f483af10ba0eac4064599881a54421d7c43508661a7c1d794fa89ff26c427f8535800a26e227fc4ff0b76184a28ec84526a112560b5851c800b170400284950b32170c48389b5052614d22ccc495136a00142af861309ff0ebc30b4005892a26ac002899109fe245a29ac99b123a13fe2018598800b13fc305800512f513fe002897b0a6a191c0e68431133624742b484ff0c2514d632385d5039a5e2c0c1866f0a6a16e496788a913361a0446484f9153a26fa340d5cf2936258a337c4350866175442785348c8f12544d54613886a10c421985d50e5e225a24ac66f119226c432385c10c26073421a8433092a210c40685d92e762472323c9070b821a04323963b13511a0633788c88c8f17042ed89070b9217cc3b98647137d19be337899b09da26a224ac5c3092a156421784350a3e05a4474466f8b8e17042ed85f30ee6266c27c89be8ca711a404e462d8a8a000224ac4950b8300144c24495933618b421785c1094e12543b9867f0ca615d44d84495a2ca452c98b845322da012424a8fc08b8317d43b985c1274a1dcc4c6867f0ca619bc4c64653885e10c4329462d8bea1dcc4df4005800a18b44cd400b9022148a002c00b0009147638d8522801749b42e4899b12920fdc1ec89b10a3a23a41ca868102be002c46480e30296020c4ad4681a4da25241ec8eb303de25b4464816b0015001600289a88cdf15d44cf466b809e4a32324c091299d189624e85c703ae17746cf81271c3e223436e8f290a92187601785b68b834e944d145998ad2185a24bc3ed0f2603540f880e7062500162cc861d092e00149ca4497892e16664d8851d8aea15e446e44979362266c48e85c107ee10bc21a84310866073c2ec880d101623a441a8843114e147428f8dc7092e166228cc71b22c10cfe3a0800082e3114c228800f067d002e044895a800b00142ac84a7082210bc2188587123a23a430e83952d1225e439880010cf644fc89797b1073d0026407851e800b17640e783f70ab210bc21a84330cd619bc324880d0a3216644098843114e371c470851f03ba15640058009000a189429396fb0e6205c43d781948cdf19bc2e285c111f919be33585d9039e10d4219880d0a32204c42188a71b8e1564217843511c2233428e874d123d19ae2ec81cf086a10cc335866f0b8a203440985a88cdf18b447d466b8bb2073c1fb8559085e10d421884330cd6192440685190b32204c41a8843114e263c6e3896912ce147428f84978e9206bc24b466b8c9217644d88433086a073c40688430b9215642178c428ca745048ad942f2299189631288e28c9317044d8464789d6266a320c16b12b518b64d888e90aee187648389b10c3a23a2314c5c907da1e4c19281f08c4b0fdc30b461f8e361f2230ec42f086a170c0b48e0b2b0d18660af816b1d66) (ReplayFast.packedGroup 6 0x249e048965691d7179c3bc82a10b7e20543e089272fb521e697082a107b65a241fb887910ce1e5420c841705fa0bc41c58c8290f35a2415083db0b7e23ac43c8d9091d70a8440a87c10bce1df4460958711d644aa460c4fb1a8521e6460841907e20fcc2b88c7e854321e4150896912be217416a85e112c21ad44b182850db23a8ca4895072ac249cc233868d04de02ca4b1c963168925862f3937f114625843be8e8b252e5e24b00967a854325a44af88670f2a217445182d510f2259c3d397892c020a824b0c961170d25a643c97de92cf179c43c92e112ce4332150c2a10e522d14178841b07025a2ca058b5c92cf0bf41788b4292c7217493e8bbf163525864878b4492bf21e4bc98b7c85bb0bc416e49538ae21a7a4a1c63d0d0d24d660c911892331a1437e42d5923221e4bc4894305aa5d4c6c8491990f25e2448c89352ea62c1a48cc91925d221e44a9895789ee34024a9c5e70ef21c84ba48953072245f438d899d16f9254ebc48b5307b631dc2e883f705e24c824a8d689129b0e7c266913c928713dc4a18d00929305ec3c7908692872f643c08b6c9283179c294c4f10a5124fe93e88a308264b94b26493b82f641ec27b8370926b1f044f38a592d9a28d2268c4d12b1d1206240893508e63d0a49ad14f091a3ed2240d13f228612047d94933ab220ac2494c3b52a35249e09e912a923b0764b06491b950e15cc5ee49198bce162c43c817b0bce1dec8b2908706e215bc2be8af8922f0e7c2669360898b3d1402484c4916f22dc06c80248f1f1e3c4f289d302ce28ca16ac2d513f50a2614482b285ab219c3ca8a4707ea0b5451a4911a6de44e2483c9cd139d240e1ca974291ff0acc1588051048923f61f681f091f71e1cad181ec86370c6cb2b466f908a19ba475c2f105fa2ad2266c4cd11d5230617e82f1118123c64749250899b133447848f98346066c01248f1872a0e4455c48eb899a2b2c1c98ca691d34f2465948e7871a3042471c57f13a123861fb885d218a219a46ec59d2a8d21e643c88d5aea623362f3877918451ade188837e8d5f1adc357802a916f22dc01248c98b762962463c58b2d22153c95a8f98918315c464e48bf87ee10045fe48b7848a531a459c59f016d0dbe142836e913b143c38a44318b1610c2447d46d0aad0dbe1f6836e8f6b03543da48818db25c5a43cc87924da223c44e97512a12174c2f388b30bd221742c58880916749b493d489da4da22742dd85bd0ba632f457683d72df62cc468e881319ca463c64a489d8bc2174c93685e7089249ec2f488b310b9223e43c84030bce49b44479509118a5db450a931b0f9621c439486c5030603eca4a858b08d2227404e8918911f49b4bb6926d0bce1124447885d0bc222ce2c58dda914b13dcbc648818bc2174c6ed89950b3a14442348880913b23148b2444987da1674288844903e2039c0be487990f249b4452889d2eb65dbc6c888670f2a5a2c5448cff09f60bc45e38be7172e26245d7489d914a49b41fb975b2ede364498d88670d8a1e54b7d968b14fa2ec467f82f1113a2e8a452d26d09e22f2243cc879114a1af4b4485e7073e1de47658ac8914b21e4b4485e7063e0e7c3bc913d071e0e0c5694879ad1249b435e85e70ef20e7c3908878913b5c5c5c64897871e15cc34f488f8ba213c42f48d030ae62b5a441d61f1761220601280d5089121fe15682b10c6e570a35ec3af2a12085c0dd819f0122091435e487999b621e42788caa90f34f24b9848778036003c0be46e5808a1b9243ace211a722bea439d5b32c6d02ae0208635015521ae1fb8b9c90d33c3cac348658aea218e38d87608d3b1a74271430b803611b20e8c1d106161642005c38f0af205ac00548599c423dda42ac57f1341213e1ca883d85e236d23dac0e7004900360ca87b5001919be2bc866e906f0fdc2df8b9c906b05ac0e148318e3605ac74b482b9c4216148f04823ab6e26ca194c309070e0ca240fc3df03c9202eae096c48fc30a144058cd68f3b10bc96647978eea4b72377c4091fad1b1e3988ce68bfb166c78b413182621e2428c44278db21bfc213870082632bfc52d85fd1a2a1bbc5f1813105ee0bc46398ca118625c6436341318bfa34543778be307ea2bfc52d879d0bb204c467b879718e657fc409927d1146104c6d5964d1b8e03ec0c186c50e524ac4618479795fe176409887968f3b2f8c65080ff81fe0e54afc46ef95fe296c2fe8d151a66146437782f705e231cc65084970fc22e02377ca5b0a322bfc69985fd1a2a1e742ef84ad17024e542ac839519fe205c3dd8719081a1a2421683eb030633340e1816b1a7917f6699882b15fe146452d86ef080e17f469985a710451bbe5f18ca10dde0a7c3e687c12bda2e04061881e905734cc28c8a5b052610242fecb81018617f4411c4f31a8d207e32f8d3c902314d4568480f8ec646ba406c22724e5202e2059700892f172424b48039bae387a3fec2fd0eee44aa018c77727a500160028030801b0014006478d800a1e323f4c00510d51f9600288368fc700144344785800a1e123f0d2f10fbb1f0440a85a88faf0fb434447d381d607121afc40707ca0a141af94ae8f933864b0792f4884f1a8400b863707ca109c14293a312021ab413386691e4a00ac3b183628f6303d43b990208f5f059c0b48cc28f4f103c0eb86b507d2)) (q (ReplayFast.packedGroup 6 0x25f6b458cd492a3587c498cc5516a922ce08789508ecf05a46564461812210b21afc1470296044c050420380b2051a087c5e3075e043c06d80cf02120244101410f8bc60ebc230810f012204241af446187d605d40f6435fa5020f04459888686bb4b7c97786d509c10c8e9db8322863309ac32542a1944e533478540b3808e027203cc2a1016601e4afe428d850a0c6203cc2a111be02cc2f380790d6a485423080eb080e0f942f086d9051a5a94480949106ba513c6f8835e80f301e415088df2f1e02cc1b085e70db24ba49d185d12ea600bc07d835f0bd22174b6a977486c3005c1b08d5a8c9f178496f864f1e9502ce03c9753016614c62f38c22816714c44d08767014602ca457c047115d1d9e03c975311921c842e8936f0bd224c442e88a3134625f43b389fb10e228b4160912693470a844d083e512752686150853107ca26841ce822724ee49d41e08233055e5d9437d95bc934301e44cad7530bce1c849b7898d8b1645824bed31b2c9a10044f549499bea491a498d33b145922be0228b232ae9095612a85e11aee524c1b385568a6314c403c8a0b0b7628344ff8f310dd31b2478f45318542237c29880791eaa2522298c2a107ca237cb70972b1eaa01e4298464fa5be4e9a298c8c92ea6174439085e92d1627ec9b7885d1446146c8f4452987ca588a286c7392e3504ce97f8dcd055d01e615080792bfa04ca17fcd4b050a097c12593030dae1ed4594817e826704cc03c82a105fe5bb4a6181330a510bfe03c970a82670a84099807907ca0bfc35a8703014a09b445742ff80f2179c895897d184504ce03c912b05420f94214840902665c34a61970882670a8403c83e5085210241488411014a44ac29891790266415c89594b72e1104ce16081331f8209c4132916d222e1ba432782ff0a19196632c8465280624c23dcc7010dfe138431b84670d191c8e342802a8d571a5c33187228c7f18fc1a5453180f20a84052807905420f943dc80790a621aac4c685e714a6265436a817f0bc213543b1850f0b6e16e44c9499587421b5426c87030d1a4f8c303885b0c7a579495a83252d212636298898d05420f9403c9441296d26361508079014a0a841f28079131a09b44ca86f5115d26564c68663276e1a1a4c6c53105420f9403c96e12b6209dc5298703055654024b6c405101d14c603c970e86bb0a1495e971f049a26340e2431984a20c6416183d282af01dc9764079854201e4203828507ca179ca5792e10a6225b4963921501d626541e98157062e07141ae4157880e25b490a8285132a0f940ab499592da4b1c0758285080e0764a9f844482af0f4c76b815692db1ad43ba4531854201e435585e7005e0d7c29846ab802e23d41b0c6a11c950d7ea57828507ca0d841af835d06c65a4426c89008a6301e415085312f22264a0abc58b02ad14c601792e1080e0a141f285e703aa285c1e987750db24e8c092858b02ae02ccaba86aa86330c64129853092d7094471941578bc225ac4b6871102ae1cfc233854e93231c6c5ef432b95122eec5ef839302d61c6c195494391860ab242dc6372da120661e3815d0489194e97f885a80f3194c15083e500f2179c05187751b6e24eca8093af00ee01ec27b96910e522064bbd933b17fd242627b84f116ce2b844848cb492771024b4483a10845231e30392b88ca701e4294c0a3144d01e615083e51276108c20483c1077e178432988df00f201bca7893af0d661bdc37d92a3016a119c11d850f0e421c542a0869080f30a841f2893b0846102432985e10bce54049d7807900f62654a4885288ca70a841f2893b08460f04513899f11be264420285e71286162c03a85e10ca6143c463499f845251fa4c8c2a107ca24ec21184050812506415083e51276108c20284092d6a289a4a1c09d0452010c15886fb13224ea496f96908077066c01d427b84f6250c139499584f609cc31e94d4860b01b4182493b8bce162c4ca82a1073a24ec2bf899b89ee2baa4ccc5e1085a06640dd45538aa6143c95a4995854249b41cd9751132713c427b927b2d1633724bec57f12f926461148274931b2ca401541ad835a3e6c7d881bf1f6d261630194e4930715cc691415383b2054a4bfd5c5056125f62f3856f05ea5a524bdcd5d299925e62de8af084ab4b7cb29960904aa59649d5456f955e15bc5564977ac1e4bca4b7c54329492096412812902f91abe159864305590a26a0086df0d5e0a224b5c5e112d600bc1e9496d8b5e5c741e940b7804a1ed405b46538ca63d2a4b5d71d0a9a154423492ec92d30f7c5b2495783320c72150c2a1148e0a844ab4967918a334a4b1c4fb1a3121e643c914a8a4b0fa494c42258522440415682250a4923ae48e81c491ab0f6c4ed4879a5fa0892150c2a111a91c2e0f4846729210b5622886450e150a862f388eb05aa0a8435a87792d9d0a8643c896305410b562f3887926fe23ac150878107b60b543be8e8b252e0fdc5ef896708320bf4b658bc492cf206c420979292c71e042788bda91d721e4150878107b60b541f488eb05ba2eacb658ba517160c441cc82271c620d0c38b815f24d61f0c3e0884710be3a5c4afc593184921e643c92e910f20a8447596890bce1de41ed85bf07ee10644af95610d8a258c09e97da92c71efc4b0c8a31215257e1ed83f708320bc427896cb18f9) (q (ReplayFast.packedGroup 6 0x1b64b1a94ad2ce6129411f421b843610c42de975b1b210cae0a9817c860f102c0ea83ed050a038495586af101e05fc053919484370bfc42f88010862089412a85bd04360a8e2e883f712fa2e8210dc40b03aa0fb414280e1117a4aac10d809505464a5c183832a85ff10c417f8bce8217042c0888024916709249b389f28e3b102c0ea83ed050a038438e92e2851b025414644318ba616f4218843a8da707d442e443190ba179c0fa4041872605ac0208189038507d64518dc70e525934362927d1b56060c20980fb086100ee4518dc70e525934362927d1b56060c20980fb128e102cb69825104925c04b4783a50772087401d825903ea162c46e41b987b61b4c49096ad0f7e06e44aa47d987b62c6a221c5d310ba217c433927d0f821e549928cdb24d2110c5ae46d3a4d60f6c49081bf2d59089653e82ff044a1b4c3ec893115991b4e1128a7d05fe1b4c3ecc8b30ba21f62459c85f0f822c441ca89428da7095411282ff0bce29f43be8acd10ba49f445188b310ce1e5442f87c10da60e041cc88db16425ab41ec8b1c91b7376448f84ef18c522ce45984d6844b0bfc53e8255157a08942f3877d2eb6308a3fcc3a3172244f23ecc5bd1235089614285e7025616f415c877d122e2b3411283a311b644f2112c3e9063e44ac1488227055e08943ec87f909de0c0246dc85d24fa104cb3788da959b174c2de843a957b095417f85e726fe29f43be8e8b252e135c1428924923713bc48d85e894fb29f4529c25502321784b1a814702921294529493190be1f042bf8b3112620e5455e4a7d85fe267453e48db90ba217c93e88db0f8236ac0d881e1072a2d5253ec2550256179c3bc894d14fa21e63bc8878957b174c2de966b0bd2217c43387c10f2a24c448f97d507b22cba43cd12b063e1b8415c8291050a089c1f48301101a44046e688790fed267646c8254928715fc2e885bd0bd2217c43387c10f2a2c441fb8417133a0f6458448d982321b640a481472cea59cc99e48b38492251a26bc3a5164e44f217fc2ff04aa101c45988df25b90bfe12a840711663f5c08c86d9295a052417188d929bd08e614289430472101c7eb92dd07ce135c17f86f71201250e07089428f9b174c3e64ab982321b64b28426782321b6453e82e304ce1c0253ec1190db21ee2459ca7d11662ad62778be6954b37445dd48b3956a174c53e8255080e2a94459885d10be218493e87bb0f224c9455c84ef19f52ae64518dc70e5249f46d5818903062114400812b087a15fc2778285166a2d440208b7a956b29f412a85d3080e16f4459885d10be49f445197010f824c946d58dc7050a38d46ec81830e522ad421e84ef18b12ad62778c509167174c2de88b30bd12a962e985bd2e02217427785e90afa2daa548c1190db259d43dc4a87872e5aaa53ec255149a29b620381190db25a3c52bc1470292294e02180f6949b101c1429664821310242f1842d03325464ad483e7021e042412c893b137f02640a549b58d4a2e1a0c5c18b071a24f23e2cdd901961f123e6c5731ee908e61f380e1117a08e4bcb47c785021f1c6ec425584aa3264ba8825515e215fc12a87cd21622f6cb44968b19d51f3612a87cd14a9238e47b92d10b05233e4da88e313c617442f4885f0f82233a4dbc1a10879233e2c18a508f9b095464c87cd04aa5d44b9d88cf17b526ce5da8dd11625233e57884011365095612a84e989e213a45274255937e1f34274973b0b7a26dc5ec840115d626ac598857f0d8a338c43884050d0203ec4678fd729e609524dfc4e9192526deaa585d10bd2217c3e0968b136e2f1c58d8a891e5a49d45dd49b78ba217a442f87c126761ca4bd18b6d19c62bac0c18f2d087a32ea4c1c6b31ddd25062f396950afa260a2b7c57f0add22ce27484ef0afe2ba21a3d3b729a9017e451927d0bc20d1c6d58dc70b5a017a2bdc57b2c8d1f3645987cd136e2bc42bf8bdb2ea2364464c8395136122ce4db89bf0bce1de4459894114a9288e1ec8c70932f06c44cb49bf936e2dd43e68855136e2bc24d4cb7309ea2d9a32cc577135101860308658816f091405b49218b7e2482035c06b137d26de25389b68647500419149198d662462213c773084d28661f49620941b156c5fd44958af2125209cc073027125a61eb8968940f01e409849ff850a27ca4f2c40b1ad11136318844c93b709bcaa14943a95e0a142038d5b07ca250a4ecc3f51aa527362ed8edc937f19846c649b990aa2c4a4dbc4e90f9a26dc4dc85bd0afe0e545ec85d30bd226c464949bd87e60fd45d649b9936e13c427487cd0bce1de44de8117116630f494784e9252a16f44dc49bd8b7a01e41fb8f851373174430c49b789d22baa4dac079143526c642e88670a3649e24bec3d90c31259e1ed8b748c3315fc30c48a5871e0f5c34f47cd914a259c6438bc915ae33f42be83ff2eda179c4d844338ba6229c3e6885f1b8e59346d584130bd21ca4362818301f610ca4b3c4e91a012296452896715ae290467e857d2eda045c61e897c92cf2294bb684e9147e045c61e89669367179c2bf89b1935621c43e5933b0d8a03ec0c1872908611f1e1f087c6935715fc98d49a988821252221c3db24d606c4b56404187ba0e4c38d816b092a1d743b0832d0392010422184410ca221ea4d3cad7264a33524d1c199033e09624d0c2eb1549) (ReplayFast.packedGroup 6 0x10468386811851158ebc88563008200ec38f842b16e11c7e42a8563af22158a38cca3b0182315a2b1c0410ac61c6468386a910ba228c6d7949b19d62a1c64c47198d52217c3e08b751c6a33022b1c03b008234ca255c04b0ac5002625884ab00110b9e3df82e70f851c360c7818d177901fe08b8c6b295a13847738eb300fe0872373c18f0e6e4a6a300c6d90c010b9e42381cd05cd145e36285168da70bcc1788a5e8d53173c605469785e62cd2304c18f031a27ba2dec03b09af179c42c44438f5e2d340b58b7688630e4c517424f81c20e6411392a316460a1c10e8097049e584a0fac78b0fc90106020803b0afe10440fa442b8ace1cbc78e430787ae0eb20fcc77d1eed07d62f381f8808301040fa42398e6e58920fac4f1007604c42de85d10ace17a417f89fb25c22174451949b14590106020803b0ba207d411c84ef19f6344c6d78737031e22a4967929b1a1908e60fa804100765cfc2de84ef179a0bfc68941f583ea0104b9d803b047213bc183436d8f0a1ea2183c5bd19f60ff418385670e6e2852183c5bd17c24ff4b3542398bce10143cb41f5847207d4020973b0ace173c2de85e910ba228c6d7973f19b2243c9708c788473010401d82392e7607d601d85d1008216f40fa82ff179e16f417f85670bd221744518daf178e16f42b385e910be1f0417f84ef163238d493a8bb883eb07d411cc4ef1a2507d60fa857f0b7a1c7c2de966b09de33d20fac57f0ba216f42f4885d10be1f045f188a324fa36ac6e381830e5210f427787a0837331344c3842b07720d9c9c4404183ea4b8401d81b903ea010468a85bd06d9010602081150e7a31342cd94df2596054412c8071029101062de85d10082159c2f4885d114616f46d782ff178e16f417f8681172d01062e8830710be218440088450f761e4438c857f04721b84095927518e62f8c66680411a7907d62f3803b03ea15fc0fcc7791eed07d60dc803b2e7607e42de85d10ace17a442e88a305fe07d2047c741011d0c1e2de85e710ea17a20fcc7190d0230c20dcc03b03722d94b9d85bd17020bfc58d41b9837200ec0fc83070b7a17442bf85e910be1f046ec8e3510ba228c08a840f03ae10c4221895110a61b14b3a8bee88875b5c9714431995e317cb458ea307d20a149718cd7101e029a183d73b03f306e42de803b0ba207e42bf85e910ba217c3e08dd90afe16f4183836d85fe2f3a183cbcb18be5a2c3f041f983f22fac42f87c11bb216f417f8a4d174107e601d85d10b7a29342bf85e910be1f040fc42ff880631ba0dcc03b03721d042de82ff0afe5a2c047973b19ad0bfe2e885bd0afe5a2c2f4885d114633dcadc949b174907e66ec8c72837300ec0dc85bd03f21004b9d8c8c83f317442bf85e910ba228cb01973b1a2906e62de803b037207e458b8b0b0ada0956397933a83f3100c6378b80837300ec2e885bd037210ec42e88a317c607d6a4d8bae837316f42018c6f0afe374450a87cb0e52060c666843d1a2900ee0fa8af103f200ec0fa807905fd00ee12a894b03ea00ec0dc422587ea1aa20dccceb16622f6a01dc1f9037207d401d822505ff288cba783ac844b13d42f3877f04aa102c0ea828507da038411282ff08620acc04a90cb0d2e4a5c38692c12e2e0db41b189390c1100ee0fc81b909ea07d412a85e7060e288c1ca83ad2faa5dbc01d881283f313d40fa8d06837307e40fa81b92fbe278a0dcc1f503f2110c12a81b925c216fc03c89f510d62e7a221c4f503f201e40fa8255148231745b085bf2cee1f0442f92e10fbe2f220dcc3db0b7e174c1fa81b90bd21a7c4cb87ca83f35e440fc8255022a30f40fa84f5088621545ba44438c2233520fcc4f503ea1b4c20184f50886179c3be85d104aa07d4bc887df10ba219c373927d11461e540fd81f91b8e1dbc07d81830e521b1495884d72a920e0443ccd07123e2dd23efc5d308751b9e433879510ba49f427a81f50ba6269c4b383952d59110e2218a528da726e45e4444384aa4ba4bc885d10876217427a85e70ef2174412a812b03ea110c43c88bd1299110e2f387791d164dfc26b929708861fe227ac8dd04aa4b8412a86d3080e179c3cb85d103ea1f7c36981f50dce2cc467484f519b91b9e369857f0ba207d412a88cf09ea24242df88db0dce17a2484c1f51351236e2e881f51ba232d2467c57f0ba22dcc2df8dd10bd21b9c65f47df962626cc2df927512351b4e0fa8af104aa4b843ef86d303ea15fcbdd89930b76245a3efd7510da61744467857f0fbe17a2369c5d103ea179c4ce97510afe246c36985e8919f09540fa979111b6252c467972f1325236ebc8825503ea24c446d88cf24ea2422498d791123624865988cea923718445e048dbaf2229b42e888db183d245ebb78b3119c91f7e42e81f504aa29543ef8bda91bb07d457848db8ba22a1c45ed18f136520d61c2883484371a9417c821a83eb095497081f4896b0e6c25a43ad8ba20fdc30c421b87b24a941d687c483eb086c54485d30b7a179c0fa885d2e9217a2441c40b27051f7e451927d082603ec4a383e72cba0944a818a268d5f277c0628b2e89d35e0c30c421b89d2086c2de87de88630fb407092ab05fe1ae210dc21b08622ad217fc3ed050a03843574225850a22f210dc2ff043610c4112825510ce1e5442e88a307ee263c44181190bc2)))) (q (q (ReplayFast.packedGroup 6 0x1184264410581ca1ad4479849880ff1b4c03f82cd007610ac5588aaf0b9e1cbc08289c0859b04dc5a28855156d01fe03f86d285133764551410591524b3cb198c6a80ff01fc336807f051210442f387790b7a04dcbc181050a3e0b3203fc4110bce1de403f85552ea210ac01d8aff06b2159499d455581ca1ad4ab084c926961c0c331942680ff10442f387790d2e00ec215855514ee161471081172e7e01fc0a490691056512c15e91ba8d2f04dc34b88cf05d62cda34bd78307e616fc16682eb022e55a4362918526350b361f981172ad21b14166466d88562bc42778b048aab2bc46938aa68a3f0bac34b428981ca0fa408b85e5287e2234336828901ca1ad4264898308c315540a242cf94ee043c57c8aff2e7e31ac569851f030622f2082c5e5022e0fcc208849d09c61b1416681bf08c102a62df83f305d60a04bd68dbb102620543f7814f0f824f1cbed80a9006e04120dfc5bf0ba24c6cb3f890b037e1fca166c41912c2204a082c2cd059e0834082414f839a053c40446d392721b4c51649398da624e4503856507ee1cbc50a89438b76327a49ccc4505ee233a498c5bf16a5246e1ca8ac8922f16ec66449098aca04c2472c04327812376aaa873dadc62172369c8e511ba242450385cf13aa10acbae88c90da61cf2484c8dd08222884175802691cb23741f989e713aa24dc52c48dd85e2233e2088026917b36bc4288a1091670f64323486b8b762be2432d75510c7120c24784911fb5201e8ae8fbb037a41fa0dbd07b20da06dc7cd477182a24df2373c6e710a21dc23f8c7f118d50db606e8ede850f306c1438c32820b01941b681048fd3199c270423b847607a4ad746e78baa1b9a0c0c4030e5e0602014c6d900511f96b39830c8f8b0f843e247e1923a034a3e3c2eb18051a76201927d1146104c6d580fb030659d49a7869c8b8310342e082010f8e051a3efc57910c51f1e0cb80d28f670e344a247b18bc224720b1c1170bca50fc191888c801b058c0064209894a082234ec40b116519f62e28d8883f71cbcaee949a82871d0467980008193073c064405980b2050a064c3db07ee247c40a8e230bb20f6c2e283f7123e2e3c4ec8971102603240a6927d000a07ea28ec3c70a390a1e1798c0284230a1cb0a420f841e0844404462d98d6045c6b394ad297e5292305c0592a4e052a101cc6b022e136c038820281b717242ef8a3118d6045cb9f83b5110e07c406d80cf02a20244a2b84da88c311844d08adc88c30bcc1778a9a8687178c23042038332080a0e8c1132cd902063ef8b0301020d0c0e84591825e138a28fcad30e6e2bfa21bc7732dd90d0e3b996eb080a57b41a18f5515290d0e1a18a7683a3020458187df03a2169c28f80f50ee6164454f89d1086e29ba2c8c08116061f7c0e885a70a3e1f943d8451f83a2169c53641d195e21dcc0e895ed11790ea61cd93f083a31f840e895ed080617643b993d3017e1b141d480fb286607ea1d4c14714ae05244d68011014107460e88403039e4fc41ce95ed14ee2b2455b8aa70f8e2b4a1acc72f15fd0d0e5648ad306522be20e8d3f107362a5205fc6ff0e024b549cf40818fbe020405f81d115bd08f697c8a8c83a34ba454486d903a22b4cb8c8a9483a317641fa873107161fecb1480fb115222b417188070f2a08f41d48358817f2bc456f81d11606020454a80bf07ee572453b8a8910b202e406e8dd3097a4d5205fd5c9156e239453b88cf07b62b241f48227017e0e041c58ad306220d0c0af89af02030fdc3df87c10a3646e205fc5c507ee374c06480bf123e25c4409927d1146526c435408196061f7c0808af101022b7a145c3b905163c6a040caa70102164428f83f7254a29da2c8c3f701021644b0181310a3e0fdc2c895ff102649f49708a890bb6172430584132c9a03ec362869c8b2322b43ca95ff0a3f0bdc4ea408195e22b7c55380812b9e0fdc53b8a891bb2032c6ea851f0f7e0e04b698ad2861b0fac759817304b207ca040c5c90db2046499882e3028e13840a4808101b619d41be800102724efc05087312db62b4a080c10115e207464ea84ed15d5065640997ac82032c0c0808adf154e2adc57882eb07e65eb4952881314ee5cfc63588a3272a2b4ca4d87310c5a2bfa080cb0315e2040456f8aa7156e2a2456483f507b20bac2ec8419254a204c53b88a30b920faca4d876f1d663f0c57f86c502ea05cc06796730049040618f8adf154e2adc4728a89279e0bac0e783911e561764b7d8591070607446bd967f13b2205c18681010d9a1b2c3c8819515d62be43d988650cfa1fa21c1c2eb07060c242c848db9d8e58a2467c5c507e60e4479596fb1ba625c440980c9017e49f4451886a85f30be489548bd81ea1f94810460b87ea0ed41ea83b90c161062435cdab0826371c0a681010e62003242cc117028d208e398882290a729ac56c816f15751f963f280c5018629923f2c9c3019627223f0d73b15111f7e5828af109d62baa12dc25b27451ebeb668af88c7f25fc1e3863e8f531ed43c947a18eee45ca3cbcaff03262b4a3c2c785169605ac5b7478582ce05a465e473d8afe0e545f4458f8ace17441fe87370472163c50a45638b7e0bfa215d751085508e66d7818f047110ae2b18041007610ac699471f91524b3c94d45638ac600ec0208d330d5221744518daf19d6) (q (ReplayFast.packedGroup 6 0x254006831f0a3204843c5828507d257c401d80630f2e2a22090c2a30fe60482151c00d063e146404a8063050a03949518a94824300ec0318aef09de126204ac00d00f20c7c28c85e7012a4dfc09092970bce16147108e72824300343f98a06812b0034503831f0a322a1c3f94063885600341f4831f0a320a142f380632be21ad450380790a4a4aac939921502421de404a41219d460a1420396ab150e0484461833d065e1d0422285b10e2a029a031c00d07d20c7c28c82850bce1dd4afe8063140e4dfc04ac7f31d16220a031c57f00c60c7c28c800d08560fa414280e51ab60ab404a88832546238c2dd966b182d018e2f3831f0a321e2c006842b0eea57f41f4828500c6281c9bf8e8b11061e0a031c31f0a321e2c00695fd07d20a140728d5b25460ab404a88830ff10036006842b0f1600ec710806284a300ec230976f11b90036ba482a30f160034031c86b1512100c1ac8a14801b149c151886b0f160c7c28c8a890ba617a442e927d114636ac2098dc7030603ec39482d115be0034a8696a1043a0944435968b15a5003643585d30bd2217493e8dab0826018c201885f0f825e0c34f88e107025b4c00642d185461e2c544886b063e14642e985e910ba228c93e84072e02251c16982d12a2900365348acf11ae003454c42a38afe0a8c5988531063e14641d384e90fda54340af81730c3216ec30088e28c33174c1ca894f03061fb4598840310e2285430c80fb0e520f64b50802504a2316a274c2a32f12100c2e984e8874f0a8c39383a72f6e54340b987ed08060c7c28c87cb10e228540c180fb0e525a840128cdb04a3102c12886b6874f0a8c2e98727074d0a8e3c583ab0e4e1e2c1518bce8e4f20443939275063e146447185bb0ae6237a471cb3119e1237e2e984070bd2217493e88a32e0256e420989470d2e03ec16995148e4f49d4408857f0e4d20463c59275178e0eac30845558fe62042144c03b0aaa0a245394531ae92237c29848cfa8b60522466c5e1093a23aa356d6c910bd061e142880d0d5a061a45ec47b246522a60239784905708b4a1b47f38a4e023a3f7c3e10b7e078a3cfc22d2d5e2c8a3c5c31f25c214623adc21d03d9147e2df8a768a331d6c28c81bf004e2a2429385e70b0a38843c5851f223d1e2e5068af88eb714640df80270eb51e0e2c78bc68eb756e439ec3ab05991cce3e888ab29351aa6a0f8d0c8b6710ac57f45198a3216cc3ad4697ac7604c22d9c5b30d2e00ec28c963b2e9200ecbc485e10ba61aa2393c5d32f1217a442f87c12cd633c462d858316b91c4e24e85e1292222ec23386d38116527a34bc03b037e174c2f0869711925d4c354c4f50bd11a5e2e9872724fa2174ba487830cdb13dc69245b38a32009c2d9803b2c76126c544861124ea2f1a2d9c0270b662a222ded7c5032116ce01381bf007615fc03c83e313f62e842e89681163607541d5861126763c7c5e387290d8a101418889052a2a00bc987455588562bba28fc51b10b9037e2e580df01c625da28cd749119913d649f885c89e302b4012449b8b7e16ec58a449988562bf2230c42b15090fce2dd8d42875716ec5ef43a798ca2b7c68788e316c90c76bb2957e861f0ffc4b241d38b761ba205ec5e12ca901fe4c59554806f16fc03f400d87c25d1c05e81e3006e00320dfcc77004e074c0df4255aa3a571c438421381f654520e9cab7175e2cc493a8c84837f15bc466407f8b762cf2013c0272e7601fa013c02700fe31dc0df842b156d06fe2f381bf0a322adc2c78c8503a62d142df8beb11ba217c1d387c12b06327a0e9c255042506fe1f18079037e28b45a28ab70e66311203fc02700fe3232013c1d32e76009c03f8cb2851f1c4c18e41d3804e0a3c1878a0703a62b22187c30f05da272a187c2ed24da13c455f42eda4da10aa147c027051e28d4564857f0ba20b3e5a9968118a50a3e0138ac900fe009c659842b015317941f38849048656a2013c07f0152009cb9d82cf085604dc5b24027815201fc01341e5871a55f2013c1e50bce1de426b8a4700f23194176802683cb0f8c0f2828f09ea06fc53b428f881204c4147830f13aa10242e8949b11524b3c2788aed0bca4fd4299430f88121e7a147c13108021744b0188a9259e179421681830a6629c20f2c40908561e7c0f2425588120e5c514968483cb179c0e9851913ce15fc2e884f72f1217a499d885d0e52228c4db95d116ad074e200873d2f121aa20dfc5cb29be0eac0f9414f8b660a3a054c0a900fe053c21581be829f02a403f814f037f5cec56f414f815210042df84ff0d8a26aa054c0a9085600ec2df814f14b6274c2ad8254829f00ec0a784f115dd02a60548131029f15942df8254815301fc03c80a9230a16fc99d968b0e5231944db8c5a8153129c14083e10a4e16fc0e685d108025d2498d933b2d1617a4b4086cb0e56217442f88090f8207940f180bd029e1e2c187849b29f6074c2c189d480ff02a403f86d3155210ac0df8107167106fe1ed86d3015201fc554842b02c70fdc0df86c509fd02a603f86d30152058c0fb40a980fe16fc054803b08562b0c166c56504a907de66080411591058e0838b5281530fcc054807f0da6045c2f2943f0d8a0f6c2df81bf26362b042ad8ac28153178c1ed807f0da604ac0fb8117111a50fc36280a918a603940828163276e) (ReplayFast.packedGroup 6 0xdc01d842b0bca041c09581d7029a50fc09181a5032a04c20d2d4910b961274017891d08ce16dc217850f0da50656200803b006e009c433879517265edc46e414d90ba228c01b80270076219c3ca8b93121e3462083c03b0856174401b8027020e02a4b9d97af13ce3cb43e0885f2ea617a2083c03b085610042e88037004e041c0a684ff0d8a242c45388ab115a1f0442087951e5a23dc5c98b62829b00ec20085d1006e05340134107807610ac20085d1006e009c083814daea6291c46488a4807700ec01b8719004d01fe3d78a768077266c01b875f13a900de01b807f037e29ec2e8803b1ba22c2a01dc03700fe174401d8a7b037e1f345d38b931036210447b8baa81fb2c6c4978be280ff01fc01b828f01fa2c6c5dd85d11e5a1f0442f88f717bd03f603f803700760a3c5dd87cd080217441d58bcf029a2f7a03fca89006f03f40df85d300fe374401d80fd00fe250c20180370ba616cc0ca8b3d167e15cc12a4195837e1f34646814d193d00de0df8c6f122a16ec01b87cd191101fe07e803b00fe299c0df8aaf0ade16d203fcaaf037e1f3403f8aaa81fb00ec07e8195034a0a3c0e981b90b66174c1288ccd09ea3322128c5bf07be3cb40b385250f8210cc71041d3837209420d2c5bf051e0cf412881a508661f0471a8cc903a63342128c5bf15fe2be456496f9086506962df8443034a330c0e98cca834b16fc1ef8f2d0a4a1efc2b988a32c9e34ea0cac0fd007606542d981b914ee174c5be84f51701065607e8a7716fa5e240e98b86829b0f5c44b40fd8ba60ffc01d80fd051e05340ca81a50b665d742f0893f10265eb45c98c52834b00ec0dc85b3051e5d749e78d3d0f32225c666419581fa05340dc85b315fe5d742f08aa7127e06520a6c1b90f9a053468a85d30b661784687893f034903f63e685d3051e03f4128830f07e61114668828f121e22ac42088f7199111161ff85d30b660f5c1c7967f2b8e5d5a1f9c3f31986332c2dd81d287e7174c1eb838f0c8e26c4382430f8ba62c143938ac884a31f340a68d191a1e5edc0e9c5730dd105363e68ade81fb03f40a682ff122a06342dd92930d92331a0a6c14d07ae2b220a6c5d30c8e2bdc2dd855b061d03f629385e715b603f417f973d0b761f4445586a881fb2b740e98ad880ff0f5c0a6403b80fe00ec5d7407f851e01fc01d85d116362a94544407f807601fc07e81312eb600ec1d585cb07e610040ea931b04871b1438940fd80761cf203fc40104a100ee07e807f0a3200ec1218445187d090e20184ef140d00ee12181310e6a00ea121c1bf04862d1228cc07f01fa5e24ba490b081fb0fcc03f85190e66327c25386e101fa04c439ac5d3156e13d647b85e109e91cce1f9807f080614642e581d50ba62efc3e888ab0ede1b1439981310e2712742f0802f2cce1c4a399c733177d146601d8519026101fe03f84030e6a296c20188c92ea6095239ac8c918de275203fc8c9007601fc09844ef806e23721f9c3f317ce13ec2e883f313f227ac71d88ab1082271447b89f687e70fcc3fc8ca481fb100c2e981cf0b76156c2838a1510e24c6ca7d873501fa13ba3fcc4fb0ff10fce3fc943507e61fe4858943512811fe651688c914be5d4c37447f387da1ed495547ef946a1e045a947ed946a33049788b528487156c2da40e981d2090a3efd2a700011f36b1d85b2874f29841d38a82812b02544e547cb8cd20dea3dec7bd25f51e5e6d994cc8a631f0440f4121824214c23c5c11911691e0e66d8d0f0f9a2b7a3b3c3b72bc51b3e42987670b9f059c0b58b628b8300a408c86d91df5135e18f973b09ad158e08a85c089af06e429386ce837306e426b85cf00c616cc2b1963b0f0656e45d947838372135c2e7806307ee23742dd95b9176d158e0dc84d70b9e018c5dd856316a5173e2d984d708251596390858511e107ee1c981fa8a3f173c47b85bb0e3652349e244d7837224bc2d984d72c7656e4b9d8b1a89af149c2f3877909ad0b36adc8bce83730b342d987832c76147c2b288dd2aaa5a2c201885d15a62a2445196d703710b362d987832c76147c1668ab68f0700345648f2b15bd1d7e08385b28e3329dc1d38af88b671c6401d85b28e331c6428cc42b0a3201fa393c3d70c8d1c662158a89007610acb9f85548d9f179cb9f877d073e133439791828d5f4c5c8b646ad8816594234ac55f1349048609581208c3f0e4c3ef42398baa08e2299c5d50a651866ba48ae6817b044c05e451992f20202147c31f0a3108460ad828e8083129c02040d181a20842300c5e1111d142e28593888b6b0f7c2da4445af12174c2228b7c8b6b16ec0b785248ae32c3447689ec8a631abc5ac452d8a5a40ac14d90248a5b467478991de8a170ee428545258ba61ab42f4450b8232575a0b2c71b0a16059474b448d891a21ea0a6c5bb07ea174c0a644ef8d2a1b3c3ff888889d325d440944998ba20fdc34f4461ac9a1b142964445acee5a043e084331211083e7958130829b0e444a940c790ba49f46d5885f0f8216fc1f087ef2e8e031c0a6927d039e0016201820f0009104e9078026874f5b343e0885f0ae2257c30f43598e621d7a0a7c5b5029d0cf62df83ff11b900166d5800508250cbe17b8bf885a31de490142a39b5e33c2090c0c30e310036006831f0a32179c0908a870ef22a1c9bf8eda8243))) (q (ReplayFast.packedGroup 6 0x21600282ca80ff00146854079800a3312031d4cf085a0ed478b405f870e0b1201dc5d5007501062ea869480771a5452c4027800a345a006c1190bc202f424e87e1028d0016006802700825cec01d804100f2009c2d9800519660f6c0b14041800a2eec01d8005008215cc2be8cb68083010403c85bf0806017c013404180f216fc01d82ff000a333201dc0051591009e2e88027000a00ec4ca8ac90afe0b3a013c03b000a018c02080271262281c56481f705fe163c35a8bbb1952485405d406380f20104002806300fe021421580870f0220dc2098b98810f00146594085957620dc54b407f80f2001404a8855145d01e601d800516a5018e02080050076009c65987ef25d22eea020c0050082018c51984fb198d018e002857300c501060208005007601fc042819502f6179c2b88bb7173236b403c8584810b01fc01d817b008216fc2e885e9000a0bfc50380852d02313c12b8dac810b001401382b9018e284a03fc00500c72b1c27d80948083001401d89dd09f62d42002c0050afe00ec38c400580c616fc2e885e910be1f04b668f2d10ba0f7c0e6800500fe0104013808507fa0c2498d88090d8a09fc4c38a82810b29fc4a5855480c7010403f80050076009c06c808500c6252c24d40638a6a018a042c02700761844031cb0f1296023c5ad400580fe010401d978902560014042803b2cd60bfc0318b5a810b04ac04280058ba6073c01382b90b7e0f7c29285e902da058442e885f000a14c203fc041004e0ae409585d100fe07342df83df0bd2217442f87c1103e5b34a68816d02c200147968a8309ae252c5794005a4fa001203fc04100fe021a06cc03b004e298426b894b14e5021e2d980270ac600ec58d407f8076010403f8b812f12018a042c03b14ed01fe01d95b914ed018e201805f84aa16ca020c03b2f1201042e885e910ba217c45187c100be021cb6682a280bf00ecbc4967b008300ecbc485d10bd2217c3e080411e5a01fa020c03b16fa017c503803b2f12018c2e885e910c21e443dd885f108a1fac3e0885d11460104253807f13ce02145b2405f80765e24031805f16f902ee0eb840b050a0f9496383d301d6036418b811b12d6009202fc52700765e242e885e910be1f0442e884d114649f4013850700fe2d9421c80fd00be12d4991919a810f281c01d85bf0bd2217c3e08f2d29a25b343c79681154102160b585d10076009c1c9861f0e3620c424a81651b2e070c0e4875d0ca2189c2848183010a021c96284b51bd623bc58e882110521e341ee82fb0fc61a8c05d406387ee0f5c01d80271e3a126498d872907020e3c28b8a6280bf00ec596404180765e442e885e910be1f04020842b0076281c144404180765e442e885e910ba228c0ca842b0076562c1d3403b837200ec02f87cd0082018c48b81a527a20eb20dcc05f0f9a010401d8063196506ae6548681181d017e0ca803b0082018c5dd805f007610ac01395b90371045624e93ac80bf017c020803b00c613ec668405f808200ec0318a348083010401d842b004e483c02f404180820f5c01d838f0856009c0df85d12cfe1b1430980410ba200ec1c783d72cfe1b140df841100c610ac01385e70ef6017c20781150402244c0f7913d02a20ee443b82e90355017e01d85d100822e4c40d884111ee017c5ef41bf80be01041eb803b071e10ac01385d1172659fc40d86c5108223dc0df8bdf0bc646820dfc20f0081017e013803b0ba601041c783d72d5a206c42088f71026228c112891500be0f5c6768461185506e601b813080bf01042e9803b071e0f5cb3f86c508560fd410997568083009c02f803b085600dc02087cd0262023c020803b0f9a04c4340851f185d00de0ea803680bf009c970805f17ce13ec0dc405f8372010401d842b037e1a5c2e8803b00be217447b88c080bf178401d842b093a172c02f802f08d224743ce41bf804e243417f85bb09f633bcb2e8c2c837301040dc87cd2ea506e601392e100821f34464803b0856172c0ea849d005e01043e681b90d2e17842db85050ba217a442f8845106229620dcc51f2b7227da0d2c2ed00750106013803b085606940208783241e2f3a020c027007610ac0d287250dc2174403180410bce343c632857302d623dc1ee885f10c2200442287bb0f2206e45238c1d04921de44748721237e148c1c9861f27d6195430d832c8373009c01d842b034a06e43c58d14834b258c0e981bf0076009c0fc82510ba2009c51b8a430ae6069447b41f983a61e0c5e741d3837e00ec031802703f2074a128c94b1a2907e62f3877d118a07e44a5856483f35cbc52d41d3979e00ec031842b118a179c3be84030aca5edc12a41bf8076159c29385e703f1069643087bb2dfe20d201bc6d9006d00ee4cd803a832b4b84013414d87da07540a64107850a102c40780a7020d053650b86d9020f0a14205880f2582094c146817f055d00ee4ea800d15921f342e8886b15be0f5c1fb83910af61a7a01bc5e12a2a04940d24027806e009c01d85d11ba205340838b44829b00dc01d842b0152041c0138943060e3232083c03b0afe053401d8037085602a4bc481070ba2009c2f4885f0f823cb427b8b6c829b00ec0a685d1006e009cbc4843b10be219c3e087951e5a2e4c5b2414d807617440a688f70cda041a0a6c5d108022174451876f0d8a) (q (ReplayFast.packedGroup 6 0x14b9043a7800a31021c3c00515650cf60028ca2861f00146a44309800a34d2183c00514890bfe002850285f7001467c42ed800a2bd2174c00519350b9e0028d44859f001468242cd800a2b12165c00519610b160028b008583001453a42a9800a2c0a153c00515250a8e0028bf4853700145ca4295800a3052144c00518350a060028c3484ff00145a74239800a1402101c00509f907ee0028c9683eb00145a041df800a2e0a0dcc0051a7d04f60028be4825b001469641078fbe06e2078c3a5164e2c7c83a40dfa2aa44fc14a9078815b02b4440971701b2037c07840fda0fa11e483c40f193fe5c5c26c8249050a0494492809d01e2540413b82a925fe03342408a4881bf27fcb8b84d9015a220406c83e5049208a415894750c6e1ddc06f40f1ae2e198c42d868681bf45b48ac847901bd02ae078813d2032404c80690150156402a078d11d2206446c87680ab2241037e880916d204244ac0969116815b27fc05680df03aa0fb407880fd00ba041a0e7c7772baa1dd2078c24901be27fc07080f1039e09dc6e594cc839f037c20583ed050a0754407971704560852078c0df07da102c14281d5101e5c5c144805d0429037e4ff8119000a27fc06f83e507d20a9c124818504e622040e7808107020f5405c81df01e21f0440a891e83bf2dd44f384f3170d073e5b2939300961ddc36788e90e4242ba0c2c0ad02825bc2078c1df0fd9037e4ff80ad2e2e0a1420580df01fa0abc02e804d014e03c4594810a81fb1a843598017020d037eb8b89ff04920a1408c80ad1aba5c149c996f104f208a4a3a863704ed03661429725255500260028d171a02037c68c877700122f3c6a684eb1a0d00260028d171a1e0024ae48b650b862b7c0b48d0101be346433f87771662336c06c87bf1c6a078460e8cb301724d2c1cc9719062238c464697652afe1b249e1925681b3037c68c8adf1662336c2ec80091146463c71d8c8c801300146808d170012345406f8d190cfe1ddc2ed874b0d5e036206fc0091a2a2b7c6878d0101be2d9407e8bcf2d1231ac1018cdb03063d1c3d940fd800a345c0048d151a02037c5b281cd15be343c4c085d908062cc466d88d9191a03f46328f470b060a043df87c3083a0ecc93e88a30eaa146c4238dab0ede1db468387c50cb2061436686cb0e561a9c0fa40fd8012345456f8b3119b623646468d0f1a02037c5b28169020a341c22080fd0f7e146c88d878720e503f66808d0f020a341c22080df16ca170c56f81691c6a078465980b905aa03f40a59077001e26fca3241398bb631ac08b896f0be503f60028d170012345468080df16ca1f240fd40cb8bbe18b44ac40098a4e04e406581cf1a2a343c07e80088197060c0e78d1518d62f3c0c68ade8013001468080df16ca345c2ee81cf2c3a17c468380cb0c5a11048718d67000a2b7c0b48bcf1a2e177468a93b9034e387470d81590012139468341fb9a0e114c11c8d011a1e11040fd89bb18c908e668084eb1a3107ee6838453000a345c0e78d011a1e11040ee8adf02d209fc6ad8559040603445e782390bda00bc83b80cd028e03e452581fb0c0109fe0bd88e90e42426a11ccadf0ab208e42ec84030316336c47c8311183a4a8c1cc83c106f108e64c18adf0ab207ec9a594bb0e0507ee2ec84030316336c39c873b02fd073e0028d011a2e176c68785f10aea032c13f400982d2170c2b085070bae073c17380090cbd04e668a85591a1e2b7c283823919b65cfc16640df800a345c2e48d0f01be341c09c8c8d03f6114c22093310b0e00bc2ac80db179e075414d830d03a2307214dcadf0bb20ffc68788e90e4232cc8e98393092a05acb21884321361ca4451817d2762593428882c10c02418a06fc1fb01bd04e60028d0f1a2e07ec2e48d0708a611042758d192662170408c80290db2052403984e111b204e4186837d19b6133439891f283f7001468b81fb02ea07e20fdcd0f15be32cc474872102d6001468b85c9210634040298045009607ec7ef844125e6341a0fdc487228d036e0028d17272a036c68a8d0f0a0e07ec2ac80051a2e0a6c25e8cdb01b6345411c8ade8537177c2e4888724ca3f0c08e83b5060507ee00280db1a2a345c9708c8d272a15642e48011001e08fc65988e903f62b7a147c5872729036e0028d170bbe17240ea80db274a127401789cd051b127c25083b5109206ea06dc0051a0e345c68080db09da291a065c0051a2e171c97f85c916ca341c22995a3262e4ddc02482b118ca032c81b84931f2d0a2631b947484ff001456f8d0f1a2e176cb0e8c491a0d095e3b18765005503161ed948b2b0d030e0618b1d018a2c92061c0c101862fca090c12b0241095635a96f284a301d42364245901a462c95142138d760a6414d9022841f378c100c4d32b1d07e62e48eb283ef00145c241d3800a333a06cc6bf1a0e343c06c8d01088245120e4c991177506fe0df89491bea48143a99258837f1c5c42b8df524921d6490341b9a2c245a43a78000834b001463a419590ca218c2498487244105b67e2848723810596617871b181d058e1f682450f6a0ab20b0c00514b9050e00287212e421de48be405b829a1b64092805b2ca1046e3bb963e81fb34042ae8d0e81b3346463286a51a0d031e002814281771cbc2019642812b0fdc46d408f800a1652043c0051a81) (ReplayFast.packedGroup 6 0x107c0408527041a4e7c93193a127a615143bb86e10122015c9a98001226e44bc896865708ba20b441792fd107e080c25884af202244d407a82ab0522040c877409188a23084303809080af1ddc040805700a201340238d9909021beca8082b30f1e240cbcf974102d9015e3bb80570146533416580a3099a20ac9ab97650c7256f2165c777098a1bec3418685062a5c440fa40578102120437d82af01ea015ca80817b12063c0c0b686232e8108360eb820d07a50b1e341872280db01b423c846f245501b690e8485247900ce019806d058e1d2484f40338cba00ca163c06d0e9240d490b84b1089901b691d8485243500ce232806d08f2409c01991b2845f4bbc98a82650c061144240420d80b24f7c4cc802d0bc65464216968925c2107c0eb8527058e0b2c9cf83a3073e4cc4116831f06620ccc2a2800104164bbc98a82650c06114424080de84170c1c1059153222245d487d865d0609082e32b820b22124554879820d0e0e18cc15b87d50fc61a4c3a491510df6453a105c657041643ac036846510661f9c9fd90ec8417195c105911300da119441692fd0446188422884328417082c32b87070c660adc3ea934d045e1194349874900da443c37d910c860f420483c908320e241bc32b806d08ca18cca89882c85971ddc163c059058b4e7c9e942678f1e4dbc85741fb89da02243c290911f3a11bc024908e83eb1c840bd878f26de42520efc0010e620c1a06fc43901be43c487990fd0cba11749a6906f104237fa06fc0df0446197421287d4839b13b427c8d3682870e541c68121146d02460d0895680b3024400e8059028506f602495008373407409d8fac81171ac4385808a812302440fb40c58af21c6c1c983fd0e620794b2188930b1a19ba048c09100b20aa4b6e81d28123024402c82a903a60f7c04383930af2031203cc16900f1031609f8f8e812301640b082c7022e5cec61e809103720c3c17d82a903a603140fb81cd037a19f418441bd8f16041419e8383034906e60b0973b07ee0242062c11718d6268c0a34059811e016404782c7018a06e41c380810f160b120dcc08f2e760b2c062808f2e7604ac04883f7021e0b1c0fd81b9241e06f40fa41b983be23440dc41fb811e0b1c18780c5011e045c61e973b025602441fb810f04ce2ae40fa83a703f60ecc9524267811e045c0a3808f018a043c08b833d081e599436c968f078e0ee45cd97b304cd0316047810f2e7604ac0488117187a0fdc0fb82fb055206941c482eb018a021a183cce119ba13cc51c40d1947e13ac520409180120c1a02cc0d1022e28c463583c10332067c048957500b10db61f4836d046218fc15644b58732389a163d2e12e761b8416390cc81933714064449fa1ce3ffc0d790aa8937126423c8ff08933125424784771fcd12562498491117911861d28460891b0e544734461964e3422225c44b23f103c60bd80f0887742e421d8fba888b11a42c344439c0a05da21dc1af20fd10e621990fd0c6243c2219c6350c66451a1d6d1ed096240c2174d58f2ee506f646882e8836f0eb492541b3836e06cc0d781bd216d06ce7db81b31f490f362cf94e28687167c804432d8fba561a14ac2952c0508de09b8080831333440b58b7a806b14440be400b8af205ac38d838f07ea0f5c2ec96fb046e24f440a88170016256c396818910021e4401a832d0c3e18d424642c7804e0bcc19e429da3ce1bb48f240cb825a5cec3708777053a032a161cde110090a9e9bb8932853b04e42fa411b8dc2046a149c56105250a6e2ea871f2c510a56428853285270e3c0b58d9c850712742ee93130646138a11ac5c710e638620f9cf170f3a01ec20f41ed8b8e58da0cbcb35136a2dca076c1d9021203b40e2418d831a063c5e24109821207641dd81d70216044422380072c46012c06995b502ee0202084c1d9077607540eb8407021204ac0858111088e00b400384230096013c069808102ee065cada8397163d065e00b8e0d1aa23854378828282ef38046ab81af1c5104261dd84070846076408483610fa6356a084c0170d4207640ea81090152003c6d9823502ee23d44eb89fd138e28040b3969b053904261cb80a903ae0764ada83bb03aa36cc0cb810911ea005c35081911ac9065e0eb82a705360b1c14a41098ee65762054c00705860f341dd80170d4202a2076c0170d420f341dd800f000e0b0c054ce4b055e064200ec29301520584084801c815302a4149858a81531bbc14980a9073a091c1d5861922c102a600e83e712760a4c042401dae76065c5bc8ee7003a07cc1f380a90bca234c1a181ec803b0f9c2048197003a5cec14980ed02c107ce0cb973b08120f9c495884929ba17f4216419d8abe0bb200ec1f3003a166ca8c4197881254440cb819d256e065c0ce879d01020a4c21c97970f6a4f942c281ad072e10ca21cc19d032e1e740408293023a0874219401d83da07cc984801c86871024ad4801f085903b607680d50812039c1a18081010a10ce2c2879b07561e9210cc40d04325442215c2cb05511076047814285970e541c982cb083a0214183441d872a0022200c77f0801104e37886eb0de6494a200c68f075a45b21ffc02f12390fce288965710320edc15743dd935e0c22141c4871d5500160028282850f001414343b3800a1f1a040c00501010eb600289728757))))) (q (q (q (ReplayFast.packedGroup 6 0x573c0488729124a2cb45cb8c2917f2371c45387c103ce30ba0ccc103023a050cae780910e520e6c0408b2d172e30a41ef81670b8a371cb6488a68313050c04881190bba505c9d2837d1119040e0c48681020506260a186810b4e30da0b6c71b1a85047693a811d069e06ac5a9411da4ea04740a195cf1775047693a8ac901221ca493a811d1b8e228c1f0816c823b49d408e828518a50476048818906d204720c4c40724ea108c1dc8925181d05b63df95831991050e140839b0492024439484072c4651141dc818313e6152c07d81fd027904762039626812302441cd828101220e6c93a811d152a30dc60785a7165a059c390817b02ca420a08ec0910736040e93a86e10d1e1c846078103185e1c6c8b441038cfe309a068cba901410246048850a8157084c8144091812202ac2059389076e0eec1de837706f2092416d80d10502051c069815901bf171c24e8e3e81a3102c9c483b706ee0b6c1f280df01a103f661b96791851037e205837704923f5c2ee8149028e295c02180b10c56137a068d38908160edc1bb8249050102ae205884a81230b4c2fd406b82561072030d3172f8d00b632d948880571384030802d001e00ac2068409081e0fbc1e083b5077e016420f80810bc6149c08b81ff01224e7c26e81f10b5a155c12e88c708a202ac9a980df01a241d4836907920ee41c41cf806b063e08b43ea906f0c6a088a068c0d106e1037e05183a31a1103461168d11069502ae20f939f03e2045c04080df083e02049cf81f1039a34444638451001e004c27680ab090203f445487848157107c4638451273e4f4c04086fb297609e407a80ab04e2034206fc41f1206295452389e7126e375433e8dd3143a28cc05c93f28123016401580610096014c02281ff022e003c204840f0bc6149c26e85ad0aae0974068406180560efc06f80610121037e02c85e309ce1294324406180561034204840f0bc6149c08b812303fe06ec288809d0aae097406f83af073e133489b912f220a3ec4030911881bf178c01581ff037614442ab80590246103c12e841f0f0e045c04e84090a4e4e4c068cfa7083e0b143bb80d101be1202068c0d101bf1beca8080cd14a9034637080d12212454c8a7913f202a196c72240d188be20bc41f86e12a020bfa015c02b133200ac2f1820909cd024608e8927037501b636785cf168d00ae0158059083e178c29392e12d1228c4216939f27a64e842a2806d0ee602441f587430e420e7c2669139225e44b42378f10812315640c1802d001e0f54040809107d203444818a5513ce57ac5218a2b1a4e2872068c3e9063e15640c183d5010200040688339066e0cd410592ef0cd259c2068c0f5184202acb2d935307ee105c8088817027654da055c0f52e22050c80a846f20250246040817b073e13341d881fb03e901b63bb801d07c60f9421086bf00da07340688a5e80db05ec1b89075210241fc3718cb880af347c3528c6c806733440b38188805756b40cf81990342015c02c841f0102178c29384e1273e13749318117023a049c2d683431dc602440b6854501be00ac051803300da12043c382d5163e03f2036c42326a624d2019c3a307420b540de402b8a4e016402b95ad034206640cf85e324c6138426e85ad06864e7c0b6854501be049c7718291083e045c08e809103760f1c11481c3040602ac93b824702f6227401583710002420c3a4907c8057016427085e309ba0d0c2a28199037600b4093811724c6067c0d0841f0a4e08bc33b8277005653340248621231201b49a287d50fb64d34413803281a313ac52a40ab8342178c93184e1024e3b8c02c84dd068606640dd82290ab2107c08b811d0122060c1e3839f05aa034437e94b1015612040418f83010203f40e387bb102e040c27688788207279c0b48a588157293ca8082650155034602c841f09c206841cf82d5033206ec11485e309ba0d0c2a28559022e04740488127033e040c2d5834b11520342081c1030902077a101c22904fa3e0c45784c50761070e1148381084609f445784cc81bf107c98b84e1022e047404881271dc606ec1e380df01461a3c2fc86fb0746080c0e18b271e5e309a0e1d6c304620ad206fc55909c2049c77181bb0452107c98b8679022e04740488183078e020400080df0bf21bec34189190562080c081823b25de02e4139871507021c5c0e182b30576596c6cc84ed02d2340a15dcb6109da2d7a159c3f705661d8444c87bd16d90ace6e988d11a61070e5278a551b32279c0b485c50b2e290a06fc4e1024e3b8c0dd8229005a107c08b811d0122037a068c1830102057c0bc81c32a021eec52f881701a20fdc20d841705e6235206fd3170eee0c7443f92770576061406f8d99039a1e3a06fca4f01be0dc47d6820d827e41ca101c17911fd040ea66952680af5f9402c841f0bc6075c1e98a3127be10b4a8c811d133206640488057020610dc9318133084606f411482792e6a0ab43038372837b016421b80a30d1e12046134103a73e016420f8a3127be178c216811d0122015c54e81031a6e347c20f84f914a9040e02c841f14624f7c2f1842d023a024402b8a9d0206297c2758a4e82db4f4c02c410380b228c49ef85e3085a04740488a9d0d7e03d44cc81bd019902462e486291e35015e02c93df0bc610b44cc951914625a2497081d707a6) (q (ReplayFast.packedGroup 6 0x482a0f3c6750cd203120f2cf2f00ad077e04084cd1a1106560ca8056839b0804bb941bd89d6015a0ddc26f0d1d063e0668d37031e448c3799166831f1bb40c740238826008c891419f8402161a0c7d14322421bc42578d36831753543f4868683135cfc3f884da830f0fd44ad41638e5e296a0abce3502ce56320a6c6190b161c840bd83ab000a4292096c48d2ef9046e48189068223062402b40cb85ee2072064c3ad095e40b2062c48100ad02ee2208056812b1754397856d2c85017e2eb80ba80af015c02f409387fa06f202bc09300ae102493b8c268127032c09640578126015c5b680952d9a349204accbb15d62f64049805716da2cc46718405072e4acc692858318d9024e0498aeb02221f0465d809517b1024e09680c5012617d2062c12d15d65e2c0c187c30f76015c5b680c52d12338c1c68d2502d25aea062c7bf109a04b43b980c52f16060c0644093825a5e2c2c396890a8a024a088c12d063e032e02b819f02f61c847889082819314cc69240c58262032c694405780ae032402f40358bb610141f388492baa172c0ea849d01be247425080350f3a0e5c514405780be00745ec8ce307f6015c02f812d0222176cb0e85592baa057c2ec818b15d5015e02f80571a5e04b42e4877325ba58c4202811080af015c0964095966210d46714057812a046c00e80570dc2293c5ec95c90d7e031411b8b3119c603263408c26818b1c84788916e812b046c86895d5009600741f38057005e1b8404a840717b203143908f1122de1afc15282ab295e054ca38964902c5031608d801d012a54f4613409589e62f44a1a8c8e80af1a8402b95c900be575400e83ed005e07545278bd9286a324c2038285295e054ca3887f30662592202fcd01012a324c0628a4f00be31b417b92a107ee106440988a30192371c9708bd88193025464980c507ee293c02f8c6d05ee4a8420c88131146580c098873119c65cbc5ec85d90d3a309a04ac0c507ee293c02f8c6d05ee4a8420c88131146580c098927d053e2f6404a87312d12338a04ac05f18da031452782f725420fdc20c881324fa0a7c5ec88a32c0604c43b580950d8a00aa04ac0c507ee293c02f8c6d05ee4a8420c88131146580c098927d053e2f645758395025a02542c68b9d16da4e542a0800080bf017c0ab818f1a5e32ec0a68bd90bb203245b692951a3a324c4118ce31312309a064c14d17b2017c65d818f1a5e00bc0ea818719261c9494b80c919c5061e575814d17b217644278156829b017c65d83e9025a05345b686890d7a04420a6c14d1a3e075c02f8cbb031e34bc0ab84ad1926309c2078186829b017c65d818f1a5e055c09685c724da1ad43d38b6d252a324c16e88150f82527c05c97db0b86349202fc1bb16da017c1eb8157031e07346978bd90bb234741128c93029a338a0e6c157031e2ba40408a810e4a176468e8aac837706ec575405f87ae0fdc0968aeb131e204c0dd8b6d092e1f5c649805f19c506ee1fb838f11a234920c9c02f0375063e0c98157818a293a064cb31010103160958157039a077c0c780c503ca079c63380c910460e446718bf10c2e312a0f3c0c5039a079c4118ce283cf079406281cd07b60fdc8c78813082e0e0408c83ce83cb055c0e683db018a1764323818f0256323c06483950101063e0ab80cb17b204b42e381df039a0f6c0ab802f07ee17643aa86471026105c1c08c930232387c3629293030600340f28bf118d25b6c0c741e5879e063c69541df82ae073410d8d1f025a055c1fb95bf102607340658755150224dc5e941cd839a055c37085fe839b04b4b1f8b6c82af055c062c12d039a176c29383f717b22bacb448ce31a4a24dc5b685a1021e3c4406241578bb20734096812b15d6077c2e495c9254234941ca800b2cfe055c65d41df87ee2db449b8d24839b07342c3812d1a562f64575815b272a4a520e6cd2b2b722baa0e1cda9010106f61c6873103ca590c449858d2b3903161c685591a561cc40f296431136164c6928795126e03149dd8b6d19761af495041bba72a17742e481d503761274146828e837712744e6828e833f057caea837082df16742d2407993d2282c50082931409001600282c1059a05bc1764005800a01e413f41938dc210443fe418f8326338a0b6d59125d5056e2ea872f072a02520abc6c50fc9050e37992548127024c671411d8af22942088c33f0e5e337a085c1c5116d04262e4926503e25334037820681bb05b466840d986ae40f2063c0d90551016602c80c681b3037406c813d05f6009c02c82e7031e1cdc14d808681bb036417d813d2e76023c0e9890d00b20b9a06ccb3105f502460a18773080e0f9414294af023a0244156826b04be582c06c82e0812300bc203809102861dcc1f2811d2a7a52bcae4817b01ca03740ab86070d42005c14283d32e6a006c0cf941681bb52bc08e80e501020374ae4953d02f60a141f281432b9e024420382af242a09ac12f82e105be1354084811102160f4c976815b0375055e04095cf0d421ae400b87650d361a64a0a8157028208440ddce6b03650476142811c833f0054a57828507ca096cae58ddc833309c434741898932125424d8fe48287101c04882c3080e10a41dc80a50232118ca0b411d8122101c08c88ce82071c6c5be40918312101c0a1819908460ee4a578103023a) (ReplayFast.packedGroup 6 0x428c98b9098807f0b043c240198032489c1598ff6803308b41558fe2802300642e3803f002217b40308107023b545c0da410781460e642a0854300ea514404e9573008e0ed4a7b4061847606da008c0190b8e02040089317020d01461da930c80235a2400c803f045210440148011014609a402885f50df25842028c0a307324f5ca5b971308161e7c17040118b3a006401f8229082217d400885c7010200a4165859b00a206cc2a881790e5254043bb86fb019a0fdc4b38203023a232a028c019007e08a420885f50022171c01480cf2d12167c0d1805107320184102868f27c2199c37d8f91035a4ca41e141ad882203d419780f992ba2882028c5f5010206b40bc80f92a020144b0886fb12ba03341588a1a845300fc00c85c70102096493a82290bda0a1c98287872b46545c40382bb1a0e0a262599016850f45041128a430582340a114c2590452006212cd2750032171c68380bb1a1d041e22887872a2e308432281b306d6041a11dc2b31f8108a62e381b7a2964c5ca8b916d01fb09fc7e0403f81fa00642e3803f01f617b40dad14b020b0a2c8ac40fd8032171c01f85ed010215042a180fd2a920dec6bb8105217a44f40da8fc0820b03ec13480e081fb00fc00c85ed0b8e0e64082807528ca0284021814709b202fc1b680fc820b0e6401f80190b8e03ec2f6814909b202fc34780e1a2960ab48b6403f825600642e380110bea03840cd80fb0052041488f914105660a2c7db914d2b76276c233946b20f643d401f814507320d9c0cc87ad27c2442c370915d22be0afc1904145ad3a53dc34683b504d24c32082c0190b8e0aec04040fbab46545c0a540e180325a24008859b0b3a154439480e101f649d42e380810b7254ac08281690ff62f7a082c08100120fdc1ed81e30f82205475e40e1a4ea58442fa85c727ae052437c95170051033e16491cb05663f22014c2cb05fd006604780190b3e166cb1a8029019e35dc082877901c10416791946b120903860678019002222e42e686190b16041414491e080c3166c2ce80608053574c2cd859d005203841b5858b0a9d03862cd97cc819f574c1cc802880ff01fc8a1828b229d01fe1568295227d006600c8775005322e40a24019872e0e6420040118b9249d414383990c32162c3bc80110d1e06da008c5cb0b92033c93a82870c32162c18882cf05a201fc3bc91e10732168c00883650e761ce41b48019005208a200cc0e1130608ea008c2870b96172406792750b160e041f5859b0b3a15440d1819b04b2004400c88f885a31de491342058b361674102863d2a821532167c3eb1b4e1e1cbb842878b9249d40a2c42b0c32162c16840cf8b92023a03fc07f01760b3a00cc7790622178430c858b24060e6400c8061a732153200cd1e108ce006450f81451fee0a1c26c82b300c2489a00cc0491152489c9f182ad2495004693a877906e6004400c80cf021a05142c5861901420e649014373a4ea10aa144c229051107de080806b03ee069409e83730bc20ddc19e97ad1a4e204c49f830886e70dcc1bbc61705010dce173833d09d25eb2035c0e500d50406b9f808e81cb5cfc20e406b83ee0ddc080813d00d60584072814701f6074c15485d9071e0dca080c13d03ee0f6c04780e5294e0cf415481012b06021a1bbc377067a02b41404377827a0fdc0fb83db0612171408083dd02be0aa46c481d3096a0a021b9d77f1129071e04481c6812715e404940058e4200140bd90a486e301ec108435785521e24040435183b25ca20a1c6f102850d1e142840b252e0caa19fd2f31b1e4ccc0a5432f865e3072178cc1d05e2301219ac12d066a0e8c09f8fb0867344bc14d8fb0866f08c4608838518110cd609580a286674de48634331a6060ed4971428d9f6a0a347d943158002353c3a9875122b50c1e7f0828b1fd90c161458fea828b400c0a2816085930aac1168fc6805b1a4c016865b0592222a0b7c16f1c810bfe8a1822d22b50bee1eb864081fb03f4b5442f39ff60a6c91d42eda95a4f4a16ec3d105ba47dc297920085bb14ac22542db8c320eac390898c85a724a497142cd84ee297a14fc29f229e456c146914285970ab413c9140853f0b3414f82cb227d0b368a6828f2281015e24580568597122402b42c189da015a15dc58100ad0ad627c80568567121c02b42ad890a015a155c49100ad0a9e2b58056854b15a402b42a388fe015a14fc47d00ad0a6e23d8056852b11e402b429388ee015a148c47500ad0a3e2398056851b11c402b428b88de015a13fc49300ad09e6247805684ef19fc02b40cb87b2032a135c6f9068d097e142828a80db01b4429408b8bc2022a12ed5a3054d096e1f5875a84af0fdc14a40db803a036a032c14111c900b6032802c847b0024523423b84ae1b4211bc38f0712301a118c23d151d08be2e49265008a227a116c48300ad08a61d982a281b308a406c903f06a2418206cc35301b108a681d905c844b15dc02b42239f7204d4826421b80ee12a2109c2990c5e0af418087f70fea21f49448c0c8113022402b41f384261b84040849d274a49b486880e32baa012c2e483e703aa00bc06f81550b0e1e7425081f3024a4b0c9db944d2c6d084eaf68b048423199c105c20108d908261ca843084070e5452041ff8132025c01240d180e203420fec12d252e2c9a0fdc6f10dd6))) (q (ReplayFast.packedGroup 6 0x21e9d88085074a075420583ed06ea0f2c1a34085800a0fb414281d52baa434420380d501ce02144b680872e2a38cc00f84d5018e52741bf83170389021e00285a707da49b414280850d02202ca5781d506c605947424085800a101c86880e701aa52bcaea95c907da0a1424b83a1010a084404380e3013e083c0a9824703923612071c005092e021c5e38005092e38cc48084d5018e572409886c5010e07cc3738bde818f00142e481d50bb6112430e4087800a021410894af0742101ca38800521a2039c06a94af080e5754ae483ed050a027c1078d5902a5021600295c903e6125c4fd8a3d0f9e28d2035c68f00061a1a02bc0571f6e45341489140800b031c0029275029a00143408280804f46ac00794e6800b031c0428161004e1b8407181d3000a04f400482a90016021a013c08502c20024187877b004e01ac0d240278ef6038c187808503a6009c002813d0bb205840048647067a046438e81a585f20692071c085000a04f42ec81610012031c071830f080207dc1278617034a22cc19e40e38ef202140b082a9000a0024063813d03ee10acadc82e71522038c127828081c7038c8e4839905010166087940c800b001402c410f8092043a13dcd7728d21382119c28b1f55021604282da815b49b40564211811207ca049c16b0125083e1b7824b0049081e2e3849d0bba02f41ff80d283df114406241c1837a02bc52f419d83b20092032c95d00c906262968b3318e1058e001816282e715040624163826e1f2c34341378d1e000c95f410f809e052a080d67d28a103ce3a08163000103a6a8b831881cb48248fa828f23f5038e0d282eb0679001608080e32d120012071c01d01c900161d58585000a1e6c0ce887481af0acc7db408fa7c2000ca6a407d87c60e7493b8227046616acaf0406380c601f41448137011d01f6031807d24da172c00e80e310923f0c34481f101ae0c4c1d1974101e5038e031820701d2177c1da842d07d6018c3d581510c9901f6071891303de052c1da86c3008a0c0a031c28900c608440474063851207e4087828903f205d40b9868b07d63f0c040818900c61ed410b8497003a0c9403e81c1066a083c8238bf72209083e5018a0483830074079c12d2231018e0c4827b051207e40ba868b07d63f0c2e48081003a0754146806301e6234c88c8e631f5e02c40e096be83130a24345820e821f043c0c4402787ae009a144c01d074a2c9c3908288851b5d043a28d1a8513059489c4237846e0cda031c5c90bbe018a13dc27b00e221bca7f926484f7177ca67842d00de0ed4a814211ae7e031a107c01d0745080e2e394a283a3050426c84c90dfa063a0dbc4bf0fc105de0bb82ad051648e20bbd229052a4862057c2b5058234da046c07528a101960668c7080af0a3402b82a3227d01868988fb100ae44b201ec53d0b1100e606e81b6800718dc31c86850c0600bc032830f015e34dc1608a5f000608b425782b3051639ec8a8803904e23fcc80085ed029207441084039861e0b0452f822d095e0a2c8a880bb007a09a45828039241a49341c693dd06fa0dec677403d9cf60acc116802f1fe6400413d85ed041e052201cc09722ba00f489a40038c7600e4001827106cd000e31d8039000609a41b3400380ca1a140578d37058218f431b863b0072000c31d86370199000e8a2910714be09cc0a0911b227e43c48248661057a023400183208073019434280af1a6e0b0452f830f005e18f431d86370c72018404c809704e209a458282210576451ca65914127ba150401c91ed238247d48d4918721b217b414c806909a224b48f7406180ca1a14582868500ca02bc69b82c114be052434286370c7618f403280af1a6e0da415582c114be0c3c08c84d9025e05dc10180cf23220a2414c886d266257d48d880610c9d05de0328685015e34dc1608a5f02964f743428065061e18ec09780af1a6e0b0452f8113005e05dc10085ed229505de110804b02ed0da61608a5f061e00bc6b58fe3029204bc58282bb1fb217b410043679f660a6c89f430985663eea057c63b0d0a0194057830e860b1bc43718304815f18dc0f64065837a0ad431d863700ca0dac0b04065837a0db4184836d010206f41b6836903a25cec5ed80af00ca0f94b118920815f09643408cc10f9e33aa032c36906da06f4638863d0c7618dc4ae8065282e3264177836680cb177434286050c060264134806501ee02bc05884e30dbe4e5c16f436d86d218f431d86370c7207b4ba6814d073a3c9a1b5c1ed14a90da631b868506d21bc43d04369a2561a143bb43679f5e0acc88d436585fe1bc437191d105663f2a182d1d10516476a17fc2ff05160a6c7ee42ffa4320acc7f442e18b0e4e72168c2bb202d0afe15f8fd5053609fc8fd942924110a1e1438fb3055a3ee2143c27f050d0b3e7d182951f410b2e16582b3055a3f4a164c2c91f610b2e7e7827f23d50b26159912c857f3f5415991f485133fd413f82b305364914912942f24690a1e159914284b31724186410382062d4a114c19502e20442102cfc122960a448ac420385660aac91141b7836e486c14d8fde836f0acc18240c9875a12cc0644197832e2cdc3528b7483672df40b38179999205a45a94061802217240bd8081055601843c28179260a568c1448806835b09fc925417985664502030c27f0566) (q (ReplayFast.packedGroup 6 0x26f46e940b7819a0c1469b4085803e04dc0e7805d00fa020401982ff22e205046f28199063a0d2405b80850e9a42b203ec01f03e600bc03e946d088e0246221808080fb007c02e810d03e600cc01785b106e201f43018091002611540e780f703a2052a048c1f3005e16c408981cc803f044c12481f3005e007c2d685b102aa0ba426e401f8f0e043412481f3006600bc0488045088e050400f946d0376038a048c787021a044c0a58325009600940ec946d0b0e031409b860080bb043408981f3006600bc00a8091004a0174083815d02aa51b43c3824902aa03140ddc137267d05760198113020e024402e810d004a005412481f3005e056497f819f09ba03142d6868f29a60574113826d077e4acc0ef415987e6161a083c14105624bfc0dd80e28123004c305405d8226005408681f3006600bc00f802502b251b404881070d1e539c02e83650071017602e8a1880734aec01c410784ba0312048c1410562554c97f807e806700cc37d801726ee01fa00bc337291e02040838033045a0cdc0f986fb0dee4ddc191807f02561a8400b86e10ab200bc2a0958f094a11a4100846718d6052412881ff000202440bf86db063657bc0fa8395047907d689982ad225902460a48083028e010c09593f701ee0d0c11f8643012202ee5ed8d31047a002c6604091825608f49e78091017607d45ef8cc9072a1d240c3832721ed07d61569168820f4ddc01986f70df608b419b83410b0e01fc23482a1050e5144a66809d008e028c13e8107066259d417193f7120609941a481f4820f11a415081071b7a28b2083c469299a514429b835d1aee099408394d3045e08240fa4341805e0cdc0f980330df61a8400b937700fe0804191c587066d02460489142841708048cb4033a6ee00ca056d3bd085900ce019898500d601fa019c98500661afa048c749228d01f603d820a80671ddc0358337049207cc350802f0c2a02b404883470512005c19183630292138c1be82510682020403e817b006641f4156909d0e92426a019c033037a1e121b1c1130415094603a8251014208045724337a6ee0cdc0144347821e52d21a1c60d0d821a647c84203a99604bc0a441d383a6080a19fc5531e9506261588188833b093419e819d022901961588064867b079c0ed92a8867709c401443378df618dc4c2868684074504145914c800b080c00241ed83da0012170c2e10009096612c800482df05bc00242ed85da0012199c3330009070e0e18004806b00d4002419383260012117c22f00090cd6442800486574e84002409181220012190d3730009037e06f80048213042400242c5858a001211ac23500090c66b188004862f1a2c0024313879a0012187c34300090a0e141800483f307e4002413982720012018c03100090c0e1d4800485fb10dc00242f9884e0012175c4bd00090b9e344800485bf1f2400242dd8c4a001216dc41f00090b66989800485af587400242cbabda001215ed63f00090aa66d4800485471d2c002429d98760012148ca9d00090a3e9f88004851b3f0c0024289ab920012140d3d7000909f6932800484c717dc002424fa5ea0012126c5db000909262f58004846f177400242318bbe0012116c773000908462fa8004841f17cc00242078be200120fbc5ef000907ce2f6800483e3172400241e78b8e00120e9c293045a44fa0a1c143053907061559242834b4e94002418f800a1274103817c831b00140a692f502a605040c6400d800a00bc2ee85c702320034401418da97e387a0bec0050b8e4b64265810f2c1d054e00285c725e60504989414d800a171ca5e931302820cfa09ec13d05660ab47fe413da45609fc7f041339c320012071c4c9031d02de26480cd0f09021684980c90f0901761ce877680b700142e483ed03e2001404280e307da0a1402d840b02a61ea202dc00500ba572407183ed2a06016c142942b0c060fb4936957b03cd0216002805d010a0e9424b80b701c64ee402d83cb078a0cec1bc814d1ccd038e43b813c816f00141f685c903e221dc00287a900ba016c1f681d50026006c2888151016e00142ed86730cea155a05bd42b005e0d1a02ec05b07da0a140ea824900ba517c3b1871107a60b6416b81610cf6138202ec005016e016c125836f07da017439086db0f6a05f4afd40a7a662001202ec24d02fe1b5c131805d014e1bf205bc00500b60934125824906de0214ae483ed050a125c0ea84cd073e063409981a50b5a16bc1e982d7016e14440ac85130e8e038a0d2c005092e021409995c900b60924126824b06de069446381c10cf6513404e806b0189070600280852c21069600295c9073e13341f685c92d6600142e481d501c6176c04e802f00d616dc13e849d25fe0b2a0c6c36f07da0a141df83cb065604f2071c0e3026104ce00287770385021eb03800480b7021c042839f099a016c1f6828524da04cc16440e5a7a6001202dc0052b920fb42e4805b0dca07c202dc00506de57241f682850b925c4c04e82e305be01d40f8801b010e021498584cd073e016c36e928500d603920b0d39d0009053611b8230827b00141f6960681c7038c3a081a90e5e437c8e3870d05fa0632073c13103521d0416e40e38e5e182486f40c78dba19da043c00507da172404381f0815b02bc0e08a54813f1e4c0024087815a001404380e70f25) (ReplayFast.packedGroup 6 0x144a7b41619cde0a5473b40a785c259f2037c0c90262071c04081ab02c2032422d82a703be161c14f826f066601bca6680a7273e1bd40c441df8356545c0e3c1ab0192116c11b888d00de5c4c0a9c04902a506ae22d81ab032e116c0e380578b0e015a0e3d3170357116c2c3811082c3161c01c80a2827f102c04240a983b2001c06980a8826b0aec0e340bb82c234c42ac822d01020e4c18f87210dc21c6c89c839f035602ecb4482e081770e4c18f83f705f62f6c05d8135027e57e20d5c22d1a0d049e48d8cb2801b06ac564817b02ba1c848418cd102f62b240ae800d146a049c17a9072801b1c84841800d024d06ae564801d17762cc40d541d3859608b4564817b02ba421a006c2b9159233242bc800d02f6057483990870dd61bcc840826b20f90036370963b05121afc1fc8c53001a0bbc8ef412798ee074c65481df024e07220efd65d02c9074e56481d3166207220e9cc77024f049c95741d1803e0b6a00dcd9500361c3a0e7c35506a642ca0e6c02300fa0a1a0e0c0f52a0106ee0f383188373100c46841b78092027403980a32b2209d2084c109008a3e0cb8991968367143c2c3405b847e016a07cd00305a603e20d7c5110b0d03262c3803881570ac405580c8827b161c2a180c5027a568a0d4cf471f1d023e108812f011e0a020d0c22d0e01030e0618a0880b300cc02c4199829a065e154808f05b505360a6829b04fe453a0c6c2b3055a3ffa0c5cfe304fe48b20c2c49d046e164416d417990ee51420a9c153299a093a016c4af235247bc016905e800b0864175800480a7013c029827c82ef5c4c16c415182a20a6c15990e082bb05e418f816b036505561f2826f04e2578401980a481a3055406894990b0e150c0a6415581a252642c3854302aa068c0cd8177030a05720bbc7870ee253e4029821d085e05da0c2c58702aa068403b818302be06140c58089141605a40b589d703f228020c5c6c50b0e150c16d8080830b06149498a78830b022494989e882bb0b3c0ae829b213d05deb07800482bb09fc167415581a252640bb854301420554068815d03e605dc2a1802f02aa01dc06894992b224f6c0eb80630a7e066406e818507464abc1489501056208d46b2418580a656440c2818b051e06340cb4199896e4dda0cbc72126de0b34179418d8e42018c0c68165163e06e4545418d859e022454a418583ae014cac88c2106922c8c2278185031704b419c418588120f8cbbb417782aa0344495815d88a6583c099415581a2569402795a30cd612e4a26860726ea00bc0aa815d286208c40d4415d83ae06a20aad5910a7e0f241dd942d06960594741407781a252640a5804f289a181c9ba95a3029200bc03b822101bd04f625c824d029200bc03b81b681a30344a4780c481a304f49f3804310b203442a1807e827b4c740628543026251ac397813c82a308cc7d4414d9f720a547da40a18142053414d8ffe829b0a540504145a43e0a5491641438292051c03a933c80470d9c1458022826f1bf400140c9819231c208cd12d051644ba032c4c900c9038e26382610cd2051205bc0b7297e038c089c0330df9043e11682a881c7532ca5f870080b31bd4162402385663ed2006c0e300b2008c0a484d9018a016401180e30dc2052407d810f289a4edc089800c80b3038c370801f00d6199c02c836481c704640718e7b026e05dc0118075297e050c0f9802f09a104de08c80e30dc2066409b801f00d645c43339687029a476414591ce829b1bac0fd874d24bd038e0718119aa2e063c0a64107831e161a071c0e300461bc43768ef5239a050c779828b03e6475c074c07509a252fa071c6e1003e01ac333830481bb03a406e80e305fd03a606e80e91fd20a547fc40e984fe0a6c91c40dd861239ec06e80e90232041c09981ed009e035ca0681c081af07b424e81e72b1e035a08ccf6f1e6618ec1204107a28a041c0b84117a5160ada083c0e901ba119c08393bf0f0e020498b90a7035e4392083d317038103a606e8fdd1ff2038e31d84510c76115c09940dd84fe3f7406e82791fe5037606e854301c61e1c21d808081c7037429b8d7d1cf6037a06ecd7d1cf6035c0b840d98a6e037a06bc13301be013ca2686070c060c2c28a40b780ea0632058c30705660a6c90e40a1a47e09fc7f74085874a1adc1d14039846e00e416b80fa8107020c15582931fdd020e7fb829b246d00e601481d3007201f6333806a80bb01cca75404d895e084a01cc029061e084437d833501020aec10886fb0072035c8a04039861e084437c832b066a01d433389db1f2205840c28188803f198c0354009810609fc24f4003801205240a3804308a6007c34780030315007e00481490492138c0a380b1008600cc00f80f709c2052403a824909c6051c0588043004a028401c804d0456161c2a1831b03d501361248c3902b24a042a181a90a521dda01cc149028e010c2708075014200e461c877724ee05ea01cc22702f5007e0198023001213840a480750492138c0a380b1008600941be8259039e1c84668946502a21b6c040858701ba07ac32580e904c20dec67d88a1070a03648f891ad099e4812004c07d001203ec03f40098012043ca734009803e073c03586690d1e043408c805d00fa045c0198085032e02dc05c814101ee0d9401c804d1a6e09cc1c0839d0012)))) (q (q (ReplayFast.packedGroup 6 0x4fc1d14019a5c2003e0078019045a102410882c32d12161a028cbd70261006660e805100320bc454a839510d230ba028c00f00c6298c001801905e20224acf4019847a000c007806313ce000c00c83f7009a234452c404d80063d3a00cc003138d003e00781a50006003c02686b503ce58dc11b849d293e22ec00c802f01d600f42c3814d08d214dc0ce40198daa509a007c051009a015c00780190d5608b4346863d11610146026800f045a00f412e8050805b134447d80c4801f013401e8081005a01a407883e90032003c03880690102013401e80f105aa0a1a038c003046e1be4355820f29e20174a52400f8006003c2228d5d2a02260c52a8455018a1aac0664069805a0064026803d03e2027c15e80d50df201a41d2823f088a0532034c019057a1bdc37c804d013e03540f888fd07da00b401e8069047e111406292ff0ca60aba034c003007a1c845938825144e2442016c019007a084437c804d04ba065200cc003003201a402b804d046e084434680330c7a0ac418788ba8033000c034827b00ae013401e86e127c6161c34694270c7a1acc06e807127ba111429b854100e600bc00c81f306c230e4300808512462c9c513802d14a901ce001804d045a0f94a7887b880e3015c0349427007a008a034c04d007a01a414380d1034202043c382d508c101a601e819508a6000c094828080af00f430186d500ae07bc23385870451015e00182370cca199c26e84e1016a16b4094821b29ce015a033c6d50c1e08b40d086ff0c1a022c0c2404d809a043c001804d141e000c16580f5007a5402026c0032e8230745cb804d180a03fc54a404d8006283a022c721164e05948e2403d8006028a01cc04f09e1007e7dd84af1f65005639786c6800f2ea40d3826306a1000e01c8007003e005401e809703e600bc03381ff03b206bc07480df008a080c05b8002808b005401e802f000e019c0ff81d9007206bc06f8033010207cc02685b70946007c0cf814701d20df404c854300d203dc00186fd04d2276c13882c71872143441c8155008a22fc0008dbd039e31e463f89371675011601c8069002a00f4017800700ce07fc0ec81af01be00cc04b801f0a8602640f9819f028e03dc07480030dfa276c0ac817b063e09c413486e1025636f489a9119008a43ba034c015007a00bc003806703fe076401c81af01be00cc0f9804d0b6e128c00f80e906fa025c186872100061b6c16386fc80cf005401e802f007207cc00f804d03b6043425280e909c5005600f8039002a07540f8802f033e052200ac01f029201ec0178039002a079c054819e802b005400f814909b200e403380e5006604da033c015029600e40f9813d004d005600f8149005e00e400a837103e6019a00ac01f0406052403d818f0072052c00a84ab0121019e00f803900bb4f740134051831a062a022c62f05320c046b1821e803f014401c804500ce007c026939f0006083a028c04503a2019a022c04500fe0174028807100ba001c13780510df60114032405d808a008a028c03d008a0812003c05d0d1e001c028803d00d201c60a0937880d301743478051007a1bec022835f008e0192028c0450046001e017803900ba1a3c2c38045009a199c0a185370d1a01ec26c863700a2043426986ff03e624741b88025000e111c025809080cf011403f405d8072017401e81f3005e161c022807f028614dc223946c80bb0a1c022c04501f5013612680c8808b041c01c4043849a16bc3b192b50aad00f6108802700d204140138069008600f40a24043807a009c0348043009a04ac90f91d520ca019c022823910764d3406485270a8a119432e9230808b1b84375801f245d010e0138069094e53a490f85870a4e151491880710086011402e91b506a63b4a038c02700d2129ca74921f0b0e149c0389535262a46d409c8ed3069e4f6a034c543019101363d1831302fa0472021d1fb051647d2013c1c30086006401390bd036a038403a834d28a244f40d890868087006485e812b00e6010c26c8141009a1b8438086ff0cce276c31b868d04d244ac8bc91172042440403482971259013603980270105010e00c8073004e051c021804d010701f4070404d81c20bb4370812b13b6017437a914b222e45cc82b912b009a4402039c1b5004f0064013803d819209341519516804f009c00c80490146130c04e971300e6020c138803d014202943c381bb0b0d029600c802709860124b89809d00e6028c0418271007a02840b780a6807b006402484c30c8a00f422a40a18142466485091b720ce490491f80a523b9028614a80a0814b045ca3d40a1a4b641ac8de91a32156479415b86612abd020e00c8049013a01cc0518027299209d201ec1770031009e00c92ff0092130c0bb401981fa00247ff8019262e08ec7f1401980123ffc00c8d8b005e009c102863b0105009e01380188013002401e82b3229500f614d8019005e18ec98b803d1eb6020e16d80df003e06cc0f4403da62e009e0f3803d041d0026159818b004e02043c38008804f00642c38f79014200bc06c40198106006401380a504f20aac7ff40a58106006401381ad1fed009e013824d03ee079c98b4027853a009a010c04b004203ba009c013008608ba03bc5430415014612780df017a076406940458702011c02280a5013201dc0968b2701c6) (q (ReplayFast.packedGroup 6 0x8e00181dd006e02041ca80230076011c03a80b2808f000c01b80150076545c0ee897b0202002c0008081072a008c2a18541008e41d43b394f7007d011e001800b069a3c2c03284d9002e1c0201dc001002a5a241ed800b006e02041ca855901123e3c5ef81dd000e3ec416083990f0a061a011c03b029a4c5c011403b800600ec003897b2a2e5c4c03f804700b209c4055403b8006002c19084a51e165bc4513403780020054016d689005208dc001819905b2524436c94b68053079c0178537022a11140544015800604c41528587046e01bc16b914d011e05c4014400180562b4c11b800b0056000416b80368003104401d8001001600ac1608ceb046e000c00580890b0e001c01781e70d6a095424e80492c6e2474a06937d0cd600b44f0839f036d00060268587046e1d04000800b05ae0b0400a404d80562b4c11b80030076002c015804d05ae03d409082d0809b002c01d802b009a0b046758049846e079c107800b0112093c24e82df0266012437d802c809b000c0058089005e03d43cb81e71aae045429b8198807700ac569823703e2081c2ac800b00560e5467883f701120bec65481f902be256c1ec8c5b24da00de1608cea8017000c0158007147a0c0c11e803713ce002c4fd83172d1228d401d81308017000c01b89e713aa001c0158a3d060608f41ca86e114b2002c51a839907d607e4188816d0592023408c403780062754003802b147a0c0c11e8395006e5a2452c81b913f500de0018007005628f4181823d00a22752015c237000600ac1168007051e083c12381f1073a05ec1338237005608b410781e70102001c14781f1073a05ec10885590b720e0401b81d3008b059c1068156806f08dc001802b045a083c0f38081000e0a3c12381f1073a05ec081908323d24d8c01b80f502d60bf45988b14806f08dc001802b045a083c003828f073a079c04081f1048e040c9b180f505fa2cc45864009829a0024011402b80060d3c01581cb026100ae11b8003009a00dc1c583f1069e001c01581f1040e15643988b31000215044638d11008a19e4341800911961cfc01183d507ae1c44084826f069a0d145dd402b8e6200aa016c02f1aae563c0a6402b846e0134016803700020e2c1a78007118e00ac16b82bb01121144898833b1f6d00ae026802d006e00041a78d11118e2cc41c583f10ab219ec2a2802b008a19e446589692f061f6402a8b52808b0534999807e80572cc41f885a9126e204c5ef88a3284600aa01bc237005a01341c583f1069e02040f382d7005e15643988357006e29dc1ed8001119614e433d867902c2045201bc00301021cc40f3838b07e207549368aa707b20bdc20a881311461dac0c98037048500b600189d500060d3c0798003009a0e2c1f88a590e6223444f38b3113f600b49b78093146900b61f581f9075e05d411b800303e2042410381d5005e01dc0c9821700560114016404d847a2b7c3988d0f069e00046888579071a0ff40268b6502d20ca465987b7179e014c0c18055011206a202ac003046e10b41e083b5077e465c0038227048a38c44cf9501009602b2029c16906b5013606d8b31179d01160c193dd281a161c0a88545016100ce019831f02ba1c840bd8f5e806734c42798d4280330b6c0628663093a0cd4062808b00d5003e00180f28013014ca0640078006002402b85bd001e08dcb5286d92922079c0038019005e080200cc00f0012483c0228a948013003c36c800900321ab497140198006003c004828505f2020408f8125003200cc02686fb078603c2026c00f0db208dc05f820e8067003c0f8805a8033003c36c8701006652a2004c0030146002400c800301ea030c80c827f1f29011600181312b722e5a00cc00f0db2002408982bc8013000c00786d9007a0024a5684e10cce1a3431e86372ca2102c172825f01ea03e2004c007001e1b6408f812500320024026804500ba0b12022c003065e00f40f99501008a08fc07a404d8006002400c800f024a047c003803d0db20e8c1d2804d03e608fc0e0404d846e083c1628011025d00260018007001e0064092811f007a19e436c8a2114aa01341d28055058a3f049ee800880ab000c00781f30df608fc07a895d00aa0332026c019000e013401e8e6500c207cc017931706e20792030c03d057d0066116800f0db21bfc0339448800f003c9708003042208b4003800f0db2006414280611abe5ccc04d94ff2aea0ac41d286fb02fe1a44384831480c3006402b82110066003c00c86d929520cac0018211045a003c02b8361005e07f400394290d1a018475183a480af003c36c82372a0e1ad40f69429292100660d28057007a065404082bb2b46003c757803d00ae0064108822d00c611a4034825b00e101a61d28b2723fa09fc7e84063801e3abc040803d042208b4031812500e2096c593806880e3000c061901680d3000c09883a51fa240bc09d807880c7003c36c82808033000c00c4057801e1b6419580030146000c10886fb285207b4040822d000e1a3415d80dd019e18f41978a2114aa0a642579190800f084400786d9000e199c19540078006001c338801981460442003c003045a006400786d9046e001c06384dd04a650841d1812d01cd001e001822d0032180c3078237001e1b6433a846708d6028c01781950502134c0039779037e) (ReplayFast.packedGroup 5 0x2cc44f8400f8002000c00589cf1486089451b8a5f05ba289401195db26bd002e014800f002a002c16d82d9067e010c00c802080170004001800f14be01f401782770056002c73b80108017000c0008a5f04ee14dc005802d0576492200ad3db002a11a42a4802f0035005600193db05b250640178014805b000c4ea40298006075c5bc802901e500ae0018731147900a601781e7093a14fc0d240238002000c51b8a5f023609dc1ac4021800608dc24e81a5004204a4b8982df117613640cc4021846e0004001849d03ce137c14184a10a6e1114a4f819101d6006a00cc2370006008424e81e7123a071407680df2b1e143c16d82151b1e113c07587970031008611b849d03ce24740ea879d024a128200fc0010399006e0f3819c802f0004018401583ce2332008c1e70229002e2a3801a800f001c61b4009800e1a3a002c00300ea5332000c001001200ac66d800300160014000800901b6343c5e781810262005c00281f10059002e11b800503e2081c0008009005602040088aca800b00040048adf000200245b28001001200140b48d0e800b000c11b80051c06380400480010056002c66d8007002a343c1cc84b50b8615e483a8f4718ca41ec0f180c1210e1f0c80281f3108e03d400f84bb0df616dc83e85050eae148200fc237087d001601580010012336c00380150732000c00480010056336c00380151a1e170c00b801f0172008402581e10d6a203400287bf0a3a2f3a00fc0170002002400a800b000e007c060933718c9007e001800b011204047ca40178012000400582c11a0d00560bd806d0e4223a48414009846e002c0158007051e08b41818381073a083c10885b903e2079c2ac817b01022d740228ca8800308dc00080090102079c16b8011805a161a004c0110e42005400481f1020605ec0ae9082801308dc005801100761c8400080232d12005410782070ab2022401b803f002e0f541f6801f04fa011c004804100520b0466040478006008c000802d280901060038fad1bbe09b4143401f80061564390815f02f2061c0e48fbc802f000c043828d02f2012c0048029002e114c00f80bb198100fe5be8b5307ee0bea01bc0030016008c044801100761c8400a8fb1006e44e40bc83b7010e040a01dc411071e049a008c0010046001c1cc831100220e5401bc0012d12002c00382c1005a2f6c2ec92c9107a3262016c237005a081a011c0030262005400080232b722f7c0ad83d505ce2df2011c003072a04c4000800b000e0fdc02080cb0302025412b8717030616645dd8ba107323aea00ac2370002002c0ee80150046081c16b8011010205ec15d803f20f5))) (q (ReplayFast.packedGroup 4 0x2615481e707ca12740048357008600ac0178a95156e1ec4009828528e25c7c125810a801300fc59880070a520092002cd57006e010a001c003006a0012001c2d90246054c0014005800a093a000c00100660022006c0010019012e09a80088093000403e4047ab2a0022022c001015e0022021c0011609000e00197128083000c3cb403f856a002201dc223001100de0448008806b000c2614031aa020022016d003001100aea1a8008805335fc0044025800233ea011c0011a8500860008be6803700045c340198002346200ac0010eed004e00092848023000c0099342801f060c01340098002000c52f8009037a2952004c0090822002e0f380168013000411b800b0012079c3bb820e8013000c004835714b615b439785d5001e0e041cb936f0e42017c3ae889111461da4008801d13f50046000800314be05ec3c786eb2119003e001840524ea3f5c9b7872102f61e3c84140098002000c52f81a5005e09dc0088035000200241cd816324ea003a004c0030012028c00783e306220e5c21e816d02e5003e001878f001d004611b819b0346150c2a2853b0f3a0cf4012801100120342008c0030a5200443c78197001d0046000839b080a0f8c18889e52d6e05b40a793f90669003e001936f0e4205ec854400b8006002c4e78a37001e) (q (ReplayFast.packedGroup 3 0x10a000c0050006000401b802f003e355c027940d08b2011406b814c800b00040184003806e0aec7db8001807e00140108009000e00740018000801300f4003840924ee0034003c007001200fc00d400983e2005a003c00700120e5402388170f760054007804a8013002c00381bd1a0d001e00c832d0045001601f8043000a006c00380370012004400a8026801300547e04007966200943408006800b00240ee8045000a161c0d28044800b0694017849d03ce1ec4009801f03320124234958f000a355c01c80288027079c020949f1b0e093a004c0450552002400a400585b2069400f802d0076130413b800501ad) (ReplayFast.packedGroup 0 0x1007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38531 : (runProg 6 (evenMask 217) (s38531,get4 s38531 0) p38531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h62 h63 h64 h76 h80 h88 h100 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s38531 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R Z6877 u64 64),(R u1 Z3 1)⟩,⟨(R Z771 u80 80),(R Z4786 u20 20),Z7716,(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5333 u20 20) u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2505 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3816,(R (R Z7198 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R (R Z4927 u76 76) u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5526,Z1828,Z1828⟩,⟨(R Z2651 u20 20),(R (R Z6336 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z317,Z4168,(R (R (R Z7410 u16 16) u64 64) u80 80),Z317⟩,⟨(R Z1224 u20 20),(R Z5047 u76 76),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 (R Z2054 u39 39) 40),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6484 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4545 u62 62) u126 126),Z7490,(R (R Z511 u76 76) u106 106)⟩,⟨Z1413,(R (R Z5181 u62 62) u126 126),Z1413,Z1413⟩,⟨(R u60 Z2262 60),Z6016,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3317,Z6690,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨(R Z906 u20 20),(R (R Z4811 u62 62) u126 126),Z7748,(R Z906 u20 20)⟩,⟨Z1645,(R (R Z5376 u20 20) u100 100),Z1645,Z1645⟩,⟨Z2522,Z6218,Z2522,Z2522⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3875,(R Z7264 u64 64),(R (R Z191 u76 76) u100 100)⟩,⟨Z1127,(R (R Z4959 u76 76) u106 106),Z1127,Z1127⟩,⟨(R u109 Z1906 109),(R (R Z5575 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6368,Z2734,Z2734⟩⟩,⟨⟨Z343,(R Z4254 u20 20),(R (R (R Z7428 u16 16) u80 80) u88 88),Z343⟩,⟨Z1321,(R Z5077 u20 20),Z1321,Z1321⟩,⟨Z2159,(R (R Z5769 u100 100) u106 106),Z2159,Z2159⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z6530 u64 64),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z557,(R Z4596 u106 106),Z7553,Z557⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5220 u62 62) u126 126),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2316 109),Z6052,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3368,Z6755,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3706,(R (R Z7068 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z958 u20 20),Z4850,(R Z7795 u64 64),(R Z958 u20 20)⟩,⟨Z1723,Z5426,Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z6260,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z261,Z4030,(R Z7308 u88 88),Z261⟩,⟨Z1158,(R (R Z4984 u76 76) u106 106),Z1158,Z1158⟩,⟨Z1969,(R (R Z5623 u62 62) u126 126),Z1969,Z1969⟩,⟨(R Z2785 u126 126),Z6408,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z380,Z4346,(R (R Z7446 u16 16) u80 80),Z380⟩,⟨Z1353,Z5110,Z1353,Z1353⟩,⟨Z2223,(R (R (R Z5845 u62 62) u106 106) u126 126),Z2223,Z2223⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6566 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z585,(R (R Z4716 u62 62) u126 126),(R Z7633 u88 88),Z585⟩,⟨(R u93 Z1490 93),Z5249,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6088,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3452,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,Z7126,(R u1 Z92 1)⟩,⟨Z1018,(R Z4904 u76 76),(R Z7852 u64 64),Z1018⟩,⟨(R Z1788 u39 39),Z5459,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z287,(R (R Z4095 u76 76) u106 106),Z7353,Z287⟩,⟨(R Z1196 u88 88),(R (R Z5012 u76 76) u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5668 u100 100),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2840,Z6444,Z2840,Z2840⟩⟩,⟨⟨Z465,(R (R Z4414 u62 62) u126 126),(R (R Z7471 u16 16) u80 80),Z465⟩,⟨Z1390,Z5139,Z1390,Z1390⟩,⟨Z2246,Z5980,Z2246,Z2246⟩,⟨(R (R u60 Z3078 60) u64 64),Z6632,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4758 u100 100),(R (R Z7672 u64 64) u88 88),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),Z5299,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6128,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3500,Z6846,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,Z6918,(R u1 Z11 1)⟩,⟨Z776,(R Z4790 u20 20),(R Z7722 u64 64),Z776⟩,⟨(R u93 Z1582 93),(R Z5341 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2509 113),Z6182,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z159,Z3824,(R Z7203 u88 88),Z159⟩,⟨(R u93 Z1077 93),(R (R (R Z4935 u62 62) u76 76) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,(R Z5535 u106 106),Z1832,Z1832⟩,⟨(R Z2676 u124 124),(R (R Z6344 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z328,(R (R Z4184 u62 62) u126 126),(R (R Z7414 u16 16) u80 80),Z328⟩,⟨(R u29 Z1255 29),Z5058,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2089 45),(R Z5732 u106 106),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2921 113),Z6496,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z517,(R Z4553 u100 100),Z7513,Z517⟩,⟨Z1419,(R Z5193 u20 20),Z1419,Z1419⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6024,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3321,(R Z6698 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z6971 u88 88),(R u65 Z32 65)⟩,⟨Z921,Z4817,Z7754,Z921⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z5388 u20 20) u62 62) u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,Z7280,(R u1 Z195 1)⟩,⟨Z1139,(R Z4966 u76 76),Z1139,Z1139⟩,⟨(R u40 Z1925 40),(R (R Z5596 u62 62) u126 126),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2757,Z6380,Z2757,Z2757⟩⟩,⟨⟨Z347,(R (R (R Z4306 u20 20) u62 62) u126 126),(R (R (R Z7432 u16 16) u80 80) u88 88),Z347⟩,⟨Z1330,(R Z5082 u20 20),Z1330,Z1330⟩,⟨Z2197,(R Z5775 u100 100),Z2197,Z2197⟩,⟨Z2999,Z6542,Z2999,Z2999⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4615 u62 62) u126 126),Z7578,(R Z561 u76 76)⟩,⟨(R u29 Z1469 29),(R Z5225 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z6060,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3384,Z6769,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R (R Z7072 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z967,(R Z4859 u100 100),Z7821,Z967⟩,⟨Z1735,Z5432,Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6276,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z265,(R (R Z4043 u62 62) u126 126),Z7313,Z265⟩,⟨Z1167,(R (R (R Z4989 u62 62) u76 76) u126 126),Z1167,Z1167⟩,⟨(R Z1973 u104 104),(R (R (R Z5636 u62 62) u106 106) u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2796 63),Z6416,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4363 u62 62) u126 126),(R (R Z7451 u16 16) u80 80),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1357,(R Z5117 u100 100),Z1357,Z1357⟩,⟨Z2230,(R (R Z5864 u62 62) u126 126),Z2230,Z2230⟩,⟨(R u60 Z3054 60),Z6580,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4736 u76 76),(R (R Z7642 u64 64) u88 88),(R Z591 u16 16)⟩,⟨(R u93 Z1494 93),Z5259,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6096,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3458,(R Z6822 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R Z7157 u64 64),(R u1 Z102 1)⟩,⟨Z1025,(R Z4909 u76 76),Z1025,Z1025⟩,⟨(R u103 Z1809 103),(R Z5467 u100 100),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2605 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z291,(R (R (R Z4115 u62 62) u76 76) u126 126),(R Z7397 u64 64),Z291⟩,⟨Z1200,(R (R Z5017 u76 76) u100 100),Z1200,Z1200⟩,⟨(R u40 Z2041 40),Z5676,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2847,(R Z6456 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z472,(R Z4443 u106 106),(R (R Z7476 u16 16) u80 80),Z472⟩,⟨Z1395,(R (R Z5150 u100 100) u106 106),Z1395,Z1395⟩,⟨(R u60 Z2250 60),Z5988,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6644,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z714,(R Z4768 u20 20),(R (R Z7686 u64 64) u88 88),Z714⟩,⟨(R u93 Z1531 93),(R Z5313 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6144,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3527,Z6851,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R (R Z6935 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4799,(R Z7731 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,(R Z5352 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z6190,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3858,Z7239,(R Z165 u20 20)⟩,⟨Z1095,(R (R (R Z4942 u20 20) u76 76) u100 100),Z1095,Z1095⟩,⟨(R u40 Z1836 40),(R (R Z5544 u100 100) u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2680 u100 100) u124 124),Z6352,(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩,⟨⟨Z332,Z4210,(R (R Z7419 u16 16) u80 80),Z332⟩,⟨(R u93 Z1281 93),Z5062,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z5738,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),Z6508,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z524,(R (R Z4563 u100 100) u106 106),Z7524,Z524⟩,⟨(R u60 Z1426 60),(R Z5197 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2299 45),Z6034,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3333,(R Z6710 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,Z6987,(R u1 Z37 1)⟩,⟨Z926,(R Z4828 u100 100),(R Z7768 u64 64),Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5406 u20 20) u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z6242,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3984,(R (R Z7293 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),(R Z4973 u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z1937 40),Z5603,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2772,Z6388,Z2772,Z2772⟩⟩,⟨⟨(R u40 Z357 40),Z4319,(R (R Z7437 u16 16) u80 80),(R u40 Z357 40)⟩,⟨Z1336,(R Z5092 u100 100),Z1336,Z1336⟩,⟨Z2210,(R (R (R Z5800 u62 62) u106 106) u126 126),Z2210,Z2210⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6550,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z568,(R (R (R Z4667 u62 62) u106 106) u126 126),Z7590,Z568⟩,⟨(R u29 Z1477 29),Z5235,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6068,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3422,(R (R Z6782 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R (R Z7078 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z979,(R Z4869 u106 106),(R Z7831 u64 64),Z979⟩,⟨(R (R Z1759 u100 100) u106 106),Z5439,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2577 49),Z6284,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z276,(R Z4056 u76 76),Z7323,Z276⟩,⟨Z1186,(R Z4996 u76 76),Z1186,Z1186⟩,⟨(R u103 Z2015 103),(R (R Z5648 u62 62) u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2816 103),Z6428,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4375,(R (R Z7456 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1368,Z5123,Z1368,Z1368⟩,⟨Z2238,Z5962,Z2238,Z2238⟩,⟨(R u60 Z3061 60),Z6588,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4742 u76 76),(R Z7648 u88 88),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1498 93),(R Z5268 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6110 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3465,Z6832,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R (R Z7189 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1035,(R (R Z4914 u76 76) u106 106),Z1035,Z1035⟩,⟨Z1820,(R (R Z5479 u62 62) u126 126),Z1820,Z1820⟩,⟨(R u113 Z2615 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z295,(R Z4126 u20 20),(R (R Z7401 u16 16) u80 80),Z295⟩,⟨Z1209,(R (R (R Z5027 u62 62) u76 76) u126 126),Z1209,Z1209⟩,⟨(R u40 Z2045 40),(R (R (R Z5691 u62 62) u106 106) u126 126),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u40 Z2856 40),(R Z6468 u88 88),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z480,(R Z4475 u100 100),(R (R Z7481 u16 16) u80 80),Z480⟩,⟨Z1404,Z5159,Z1404,Z1404⟩,⟨(R u60 Z2254 60),Z5996,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6658,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z720 u80 80),Z4773,Z7694,(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5317 u20 20) u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6154,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3540,Z6863,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R (R Z6940 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4803 u100 100),Z7736,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5363 u20 20) u100 100),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z6198,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z179,Z3863,Z7250,Z179⟩,⟨Z1108,(R Z4954 u76 76),Z1108,Z1108⟩,⟨(R u45 Z1879 45),(R (R Z5557 u62 62) u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2713 113),Z6360,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4232,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u103 Z336 103)⟩,⟨(R u93 Z1293 93),Z5069,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2151,(R (R Z5748 u62 62) u126 126),Z2151,Z2151⟩,⟨(R u60 Z2949 60),Z6520,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z551,(R (R (R Z4582 u62 62) u100 100) u126 126),(R Z7538 u64 64),Z551⟩,⟨Z1441,Z5209,Z1441,Z1441⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6044 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3352,(R (R Z6733 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,Z7017,(R u1 Z41 1)⟩,⟨Z933,(R Z4839 u100 100),Z7782,Z933⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5418,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z6252,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,(R Z4012 u100 100),(R (R Z7302 u16 16) u80 80),Z247⟩,⟨Z1148,(R Z4979 u76 76),Z1148,Z1148⟩,⟨Z1957,(R Z5613 u100 100),Z1957,Z1957⟩,⟨(R Z2781 u126 126),Z6396,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z365,(R Z4331 u100 100),(R (R Z7441 u16 16) u80 80),Z365⟩,⟨Z1346,Z5102,Z1346,Z1346⟩,⟨Z2218,(R Z5838 u106 106),Z2218,Z2218⟩,⟨Z3041,Z6558,Z3041,Z3041⟩⟩,⟨⟨Z575,(R (R Z4703 u62 62) u126 126),Z7616,Z575⟩,⟨(R u93 Z1486 93),Z5243,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,Z6080,Z2329,Z2329⟩,⟨Z3433,(R (R Z6787 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3741,Z7084,Z88⟩,⟨Z985,(R (R (R Z4887 u62 62) u106 106) u126 126),Z7840,Z985⟩,⟨(R Z1763 u106 106),Z5450,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2587 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z283,(R Z4074 u76 76),Z7343,Z283⟩,⟨Z1192,(R (R Z5005 u76 76) u106 106),Z1192,Z1192⟩,⟨(R u103 Z2022 103),Z5659,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),Z6436,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4386,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z447 65)⟩,⟨Z1382,Z5129,Z1382,Z1382⟩,⟨Z2242,(R (R Z5972 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u60 Z3068 60),Z6596,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4753,(R Z7655 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R (R (R Z5275 u62 62) u100 100) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6118,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3491,Z6841,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R (R Z7193 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1039,(R (R Z4921 u20 20) u76 76),Z1039,Z1039⟩,⟨(R u40 Z1824 40),Z5521,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2628,(R (R Z6328 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z299,Z4143,(R (R Z7406 u16 16) u80 80),Z299⟩,⟨Z1216,(R (R (R (R Z5040 u62 62) u76 76) u106 106) u126 126),Z1216,Z1216⟩,⟨(R u40 Z2049 40),(R (R Z5700 u62 62) u126 126),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2871,(R Z6476 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4507 u62 62) u126 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z507 u76 76) u106 106)⟩,⟨Z1409,(R Z5173 u106 106),Z1409,Z1409⟩,⟨(R u60 Z2258 60),Z6008,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z6670 u64 64),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z747 u16 16),Z4780,Z7703,(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z5325 u20 20) u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6162,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3547,Z6869,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R (R Z6886 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z772 u80 80),(R Z4787 u20 20),(R Z7717 u64 64),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5335 u20 20),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2506 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z141,Z3818,(R (R Z7199 u16 16) u80 80),Z141⟩,⟨(R u29 Z1050 29),(R (R Z4930 u76 76) u106 106),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u40 Z1829 40),Z5528,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2661,(R (R Z6338 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z321,Z4171,(R (R (R Z7411 u16 16) u80 80) u88 88),Z321⟩,⟨(R Z1226 u20 20),(R (R (R Z5049 u62 62) u76 76) u126 126),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 (R Z2055 u39 39) 40),(R Z5718 u106 106),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6486 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z512,(R (R Z4546 u62 62) u126 126),(R Z7501 u88 88),Z512⟩,⟨Z1414,Z5183,Z1414,Z1414⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6018,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z3318,Z6692,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z6948,(R u65 Z29 65)⟩,⟨(R Z907 u20 20),Z4814,Z7749,(R Z907 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5377 u20 20) u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6220,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3880,Z7272,(R (R Z192 u76 76) u100 100)⟩,⟨Z1128,(R Z4960 u76 76),Z1128,Z1128⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5579 u62 62) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2738,Z6374,Z2738,Z2738⟩⟩,⟨⟨(R u103 Z344 103),(R Z4256 u20 20),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u103 Z344 103)⟩,⟨Z1322,(R (R Z5078 u20 20) u100 100),Z1322,Z1322⟩,⟨Z2160,(R (R Z5770 u100 100) u106 106),Z2160,Z2160⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6532 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z558,Z4607,(R Z7556 u64 64),Z558⟩,⟨(R (R Z1464 u76 76) u124 124),Z5222,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2317 109),(R Z6054 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3373,Z6758,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R (R Z7069 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z959 u20 20),(R Z4852 u106 106),Z7818,(R Z959 u20 20)⟩,⟨Z1729,Z5427,Z1729,Z1729⟩,⟨(R u113 Z2555 113),Z6268,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z262,Z4034,Z7309,Z262⟩,⟨Z1160,(R Z4985 u76 76),Z1160,Z1160⟩,⟨Z1970,(R Z5632 u106 106),Z1970,Z1970⟩,⟨(R Z2786 u126 126),Z6410,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4350,(R (R Z7447 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1354,Z5111,Z1354,Z1354⟩,⟨Z2224,(R (R (R Z5848 u62 62) u106 106) u126 126),Z2224,Z2224⟩,⟨(R Z3049 u124 124),(R Z6568 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4733 u76 76),(R Z7638 u88 88),(R Z588 u16 16)⟩,⟨(R u93 Z1491 93),Z5252,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6090,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3454,Z6809,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,Z7134,(R u1 Z99 1)⟩,⟨Z1019,(R (R Z4905 u20 20) u76 76),Z1019,Z1019⟩,⟨Z1789,Z5460,Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z288,(R Z4099 u76 76),Z7355,Z288⟩,⟨(R Z1197 u88 88),(R (R (R Z5014 u76 76) u100 100) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z5670 u62 62) u100 100) u126 126),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u40 Z2843 40),(R Z6446 u64 64),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z466,(R (R Z4415 u62 62) u126 126),(R (R Z7472 u16 16) u80 80),Z466⟩,⟨Z1391,(R Z5141 u106 106),Z1391,Z1391⟩,⟨Z2247,(R Z5982 u88 88),Z2247,Z2247⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6636,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),Z4759,(R Z7674 u88 88),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),Z6130,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3501,(R Z6847 u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R (R Z6932 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4792 u20 20) u106 106),Z7723,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5342 u20 20) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z6184,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3825,(R Z7233 u88 88),(R Z162 u20 20)⟩,⟨(R u93 Z1082 93),(R (R Z4939 u20 20) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,Z5537,Z1833,Z1833⟩,⟨(R Z2677 u100 100),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨Z329,(R Z4190 u20 20),(R (R Z7416 u16 16) u80 80),Z329⟩,⟨(R u29 Z1260 29),Z5059,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2090 45),(R Z5733 u106 106),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2927 113),Z6498,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z518,(R Z4554 u100 100),Z7515,Z518⟩,⟨(R u60 Z1420 60),(R Z5194 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R Z6026 u64 64),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124)⟩,⟨Z3323,Z6704,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R Z6975 u88 88),(R u65 Z34 65)⟩,⟨Z922,(R Z4819 u106 106),Z7757,Z922⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5397 u20 20) u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R (R Z6236 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z218,Z3885,(R Z7282 u64 64),Z218⟩,⟨Z1140,(R Z4968 u76 76),Z1140,Z1140⟩,⟨(R u40 Z1928 40),Z5599,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2763,Z6382,Z2763,Z2763⟩⟩,⟨⟨Z353,Z4314,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z353⟩,⟨Z1331,(R Z5083 u20 20),Z1331,Z1331⟩,⟨Z2198,(R (R (R Z5777 u62 62) u100 100) u126 126),Z2198,Z2198⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6544,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4651 u106 106),Z7581,(R Z562 u76 76)⟩,⟨(R u29 Z1471 29),(R Z5228 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),Z6062,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3385,Z6770,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R (R Z7075 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z968,(R (R Z4861 u100 100) u106 106),(R Z7822 u64 64),Z968⟩,⟨Z1736,(R Z5433 u100 100),Z1736,Z1736⟩,⟨Z2574,Z6278,Z2574,Z2574⟩⟩,⟨⟨Z267,(R (R Z4044 u62 62) u126 126),Z7314,Z267⟩,⟨Z1169,(R Z4991 u76 76),Z1169,Z1169⟩,⟨(R Z1974 u104 104),Z5639,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2802 63),Z6422,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4364 u62 62) u126 126),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1358,Z5118,Z1358,Z1358⟩,⟨Z2235,Z5954,Z2235,Z2235⟩,⟨(R u60 Z3055 60),Z6582,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z618,(R Z4738 u76 76),(R Z7645 u88 88),Z618⟩,⟨(R u93 Z1495 93),Z5262,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),(R Z6098 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3460,(R Z6825 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3767,(R Z7162 u64 64),(R u1 Z103 1)⟩,⟨Z1029,(R Z4910 u76 76),Z1029,Z1029⟩,⟨(R u103 Z1810 103),(R Z5469 u100 100),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2612 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z292,Z4123,(R (R Z7398 u16 16) u80 80),Z292⟩,⟨Z1203,(R (R (R (R Z5019 u62 62) u76 76) u100 100) u126 126),Z1203,Z1203⟩,⟨(R u40 Z2042 40),(R (R Z5678 u62 62) u126 126),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u40 Z2850 40),(R Z6458 u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z475,(R (R Z4462 u62 62) u126 126),(R (R Z7477 u16 16) u80 80),Z475⟩,⟨Z1396,(R Z5153 u100 100),Z1396,Z1396⟩,⟨Z2251,Z5990,Z2251,Z2251⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6648,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z715,Z4770,Z7691,Z715⟩,⟨(R u93 Z1532 93),(R Z5314 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2467,Z6146,Z2467,Z2467⟩,⟨Z3528,Z6853,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R (R Z6936 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4800,(R Z7732 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1627 u16 16),(R (R Z5353 u20 20) u100 100),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2514 113),Z6192,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3859,Z7243,(R Z166 u20 20)⟩,⟨Z1096,(R (R Z4947 u20 20) u76 76),Z1096,Z1096⟩,⟨(R u40 Z1837 40),(R (R (R Z5549 u62 62) u100 100) u126 126),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2682 49),(R Z6354 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4214 u100 100),(R (R Z7420 u16 16) u80 80),(R u103 Z333 103)⟩,⟨(R u93 Z1286 93),Z5064,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z5739,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),Z6512,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,(R (R Z4564 u100 100) u106 106),Z7525,Z531⟩,⟨(R u60 Z1429 60),(R (R Z5198 u20 20) u100 100),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2302 45),Z6036,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3337,(R Z6712 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,Z6994,(R u1 Z38 1)⟩,⟨Z927,(R Z4831 u106 106),Z7776,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5408 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z6244,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3990,(R (R Z7294 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),(R Z4974 u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z1940 40),(R (R Z5606 u62 62) u126 126),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2773,Z6390,Z2773,Z2773⟩⟩,⟨⟨Z359,Z4322,(R (R Z7438 u16 16) u80 80),Z359⟩,⟨Z1337,Z5093,Z1337,Z1337⟩,⟨Z2212,(R (R Z5805 u62 62) u126 126),Z2212,Z2212⟩,⟨(R u60 Z3009 60),Z6552,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z569,(R (R (R Z4668 u62 62) u106 106) u126 126),Z7591,Z569⟩,⟨(R (R u29 Z1483 29) u61 61),Z5236,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2325 109),Z6074,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3424,(R (R Z6783 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R (R Z7079 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z980,Z4872,Z7833,Z980⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5441 u62 62) u126 126),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2578 49),Z6286,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z277,(R (R Z4058 u20 20) u76 76),Z7330,Z277⟩,⟨Z1187,(R (R (R Z5000 u62 62) u76 76) u126 126),Z1187,Z1187⟩,⟨(R u103 Z2016 103),(R Z5653 u100 100),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2817,Z6430,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z440 65),Z4378,(R (R Z7457 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1369,(R (R Z5125 u62 62) u126 126),Z1369,Z1369⟩,⟨Z2239,Z5966,Z2239,Z2239⟩,⟨(R u60 Z3062 60),Z6590,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4744 u76 76) u106 106),(R Z7649 u88 88),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1499 93),(R (R Z5270 u100 100) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),(R (R Z6112 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3467,Z6833,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z117 65)⟩,⟨(R Z1036 u88 88),(R Z4915 u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1821,(R (R Z5497 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z296,Z4134,(R (R Z7402 u16 16) u80 80),Z296⟩,⟨Z1210,(R (R Z5036 u76 76) u106 106),Z1210,Z1210⟩,⟨(R u40 Z2046 40),Z5693,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u40 Z2859 40),(R Z6470 u88 88),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z491,(R Z4476 u100 100),(R (R (R Z7482 u16 16) u64 64) u80 80),Z491⟩,⟨Z1406,Z5161,Z1406,Z1406⟩,⟨Z2255,Z6002,Z2255,Z2255⟩,⟨Z3310,Z6660,Z3310,Z3310⟩⟩,⟨⟨(R Z721 u80 80),(R Z4774 u100 100),Z7695,(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5318 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6156,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3542,Z6864,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R (R Z6941 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z883,Z4804,Z7738,Z883⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5368 u20 20),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),Z6206,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3864,Z7254,(R Z188 u76 76)⟩,⟨Z1111,(R Z4955 u76 76),Z1111,Z1111⟩,⟨(R Z1894 u39 39),(R Z5567 u106 106),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2714 113),Z6362,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,(R (R Z4246 u62 62) u126 126),(R (R (R Z7424 u16 16) u80 80) u88 88),Z340⟩,⟨(R u93 Z1299 93),(R (R Z5071 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,(R (R Z5754 u100 100) u106 106),Z2156,Z2156⟩,⟨(R u60 Z2962 60),Z6522,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z554,(R (R (R Z4583 u62 62) u100 100) u126 126),Z7546,Z554⟩,⟨Z1444,Z5211,Z1444,Z1444⟩,⟨(R u109 Z2313 109),Z6046,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3353,(R (R Z6749 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,Z7055,(R u1 Z42 1)⟩,⟨Z934,Z4840,Z7784,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5421 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6254,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z250,Z4013,(R (R Z7305 u16 16) u80 80),Z250⟩,⟨Z1149,(R Z4980 u76 76),Z1149,Z1149⟩,⟨Z1960,(R (R (R Z5615 u62 62) u100 100) u126 126),Z1960,Z1960⟩,⟨(R Z2782 u126 126),(R Z6398 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4332 u100 100),(R (R Z7442 u16 16) u80 80),(R u40 Z366 40)⟩,⟨Z1347,Z5103,Z1347,Z1347⟩,⟨Z2219,(R Z5839 u106 106),Z2219,Z2219⟩,⟨Z3045,Z6560,Z3045,Z3045⟩⟩,⟨⟨Z579,(R (R Z4704 u62 62) u126 126),(R Z7617 u64 64),Z579⟩,⟨(R u93 Z1487 93),(R (R Z5245 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z6082,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,(R (R Z6788 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,Z7096,(R u1 Z89 1)⟩,⟨Z986,(R (R Z4892 u62 62) u126 126),(R Z7841 u64 64),Z986⟩,⟨Z1765,(R (R Z5452 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z284,(R (R Z4082 u76 76) u100 100),Z7344,Z284⟩,⟨Z1193,(R Z5007 u76 76),Z1193,Z1193⟩,⟨(R u103 Z2023 103),(R (R Z5661 u62 62) u126 126),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2829 103),Z6438,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z452 65),Z4388,(R (R Z7468 u16 16) u80 80),(R u65 Z452 65)⟩,⟨Z1383,Z5132,Z1383,Z1383⟩,⟨Z2243,Z5974,Z2243,Z2243⟩,⟨(R u60 Z3072 60),(R Z6598 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4754,(R Z7656 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z5283 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),(R Z6122 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,Z6842,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R (R Z7195 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z1040 u88 88),(R Z4923 u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u40 Z1825 40),(R Z5522 u100 100),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u60 Z2633 60),(R (R Z6330 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z300,(R Z4151 u100 100),(R (R Z7407 u16 16) u80 80),Z300⟩,⟨Z1217,(R Z5042 u76 76),Z1217,Z1217⟩,⟨(R u40 Z2050 40),(R (R Z5703 u62 62) u126 126),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2877,(R Z6478 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4527 u106 106),(R (R Z7486 u16 16) u80 80),(R (R Z508 u76 76) u106 106)⟩,⟨Z1410,(R Z5174 u106 106),Z1410,Z1410⟩,⟨(R u60 Z2259 60),Z6010,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3314 u126 126) u127 127),Z6674,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4782 u62 62) u126 126),(R Z7704 u64 64),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5328 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),Z6164,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3550,Z6871,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R (R Z6902 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z773 u80 80),(R Z4788 u20 20),Z7720,(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),(R (R (R Z5338 u20 20) u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6178,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z146,Z3821,(R (R Z7200 u16 16) u80 80),Z146⟩,⟨(R u93 Z1070 93),(R Z4931 u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1830 40),(R (R Z5530 u62 62) u126 126),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2667,(R (R Z6340 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4182 u62 62) u126 126),(R (R Z7412 u16 16) u80 80),(R Z322 u39 39)⟩,⟨(R Z1227 u20 20),(R (R (R Z5052 u62 62) u76 76) u126 126),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2083,Z5720,Z2083,Z2083⟩,⟨Z2893,(R Z6488 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z513,(R (R Z4547 u62 62) u126 126),(R Z7505 u88 88),Z513⟩,⟨Z1416,(R (R Z5185 u62 62) u126 126),Z1416,Z1416⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6020,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3319,Z6694,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z6952,(R u65 Z30 65)⟩,⟨Z908,Z4815,Z7750,Z908⟩,⟨(R Z1654 u88 88),(R (R Z5378 u20 20) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2524 49),Z6224,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3881,Z7275,(R (R Z193 u76 76) u100 100)⟩,⟨Z1131,(R Z4962 u76 76),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5582 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,Z6376,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z345 103),(R Z4258 u20 20),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u103 Z345 103)⟩,⟨Z1323,(R Z5079 u20 20),Z1323,Z1323⟩,⟨Z2162,(R (R (R (R Z5772 u62 62) u100 100) u106 106) u126 126),Z2162,Z2162⟩,⟨(R (R Z2997 u106 106) u126 126),Z6534,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R Z559 u76 76),Z4608,(R Z7567 u88 88),(R Z559 u76 76)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5223,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2318 109),(R Z6056 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,(R (R Z6764 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u65 Z63 65)⟩,⟨(R Z960 u20 20),Z4854,Z7819,(R Z960 u20 20)⟩,⟨Z1733,(R (R Z5429 u62 62) u126 126),Z1733,Z1733⟩,⟨(R u113 Z2556 113),Z6270,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z4036,Z7310,Z263⟩,⟨Z1161,(R Z4986 u76 76),Z1161,Z1161⟩,⟨(R Z1971 u104 104),(R Z5633 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2787,Z6412,Z2787,Z2787⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4354,(R (R Z7448 u16 16) u80 80),(R (R Z402 u88 88) u104 104)⟩,⟨Z1355,(R (R Z5113 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2225,(R (R Z5855 u62 62) u126 126),Z2225,Z2225⟩,⟨(R (R Z3050 u124 124) u127 127),Z6576,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z589,(R Z4734 u76 76),(R Z7640 u88 88),Z589⟩,⟨(R u93 Z1492 93),Z5254,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),Z6092,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3455,(R Z6818 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R Z7136 u64 64),(R u1 Z100 1)⟩,⟨Z1023,(R Z4906 u76 76),Z1023,Z1023⟩,⟨(R Z1791 u39 39),(R (R Z5462 u62 62) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z289,(R (R (R Z4113 u62 62) u76 76) u126 126),Z7383,Z289⟩,⟨(R Z1198 u88 88),(R (R Z5015 u76 76) u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5673 u106 106),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2844,(R Z6452 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z469,(R (R Z4416 u62 62) u126 126),(R (R (R Z7473 u16 16) u64 64) u80 80),Z469⟩,⟨Z1393,(R (R Z5146 u62 62) u126 126),Z1393,Z1393⟩,⟨(R u60 Z2248 60),(R Z5984 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6638,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4761 u106 106),(R (R Z7677 u64 64) u88 88),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6134,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3505,Z6849,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,(R (R Z6933 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4795 u20 20),Z7724,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5345 u20 20) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),(R Z6186 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z163,Z3830,(R Z7235 u88 88),Z163⟩,⟨(R u93 Z1083 93),(R (R Z4940 u20 20) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,(R (R Z5540 u62 62) u126 126),Z1834,Z1834⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z4194,(R (R Z7417 u16 16) u80 80),(R u103 Z330 103)⟩,⟨(R u29 Z1261 29),Z5060,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2107,(R Z5734 u106 106),Z2107,Z2107⟩,⟨(R u113 Z2928 113),Z6500,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z519,(R Z4555 u100 100),Z7517,Z519⟩,⟨(R u60 Z1423 60),(R Z5195 u20 20),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2297 45),(R Z6028 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3327,(R Z6706 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z6982,Z35⟩,⟨Z923,(R (R Z4824 u62 62) u126 126),(R Z7758 u64 64),Z923⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5399 u20 20) u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6238,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,Z7284,(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),(R (R Z4969 u76 76) u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1935 40),(R Z5601 u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2764,Z6384,Z2764,Z2764⟩⟩,⟨⟨Z354,Z4316,(R (R Z7434 u16 16) u80 80),Z354⟩,⟨Z1333,(R (R (R Z5086 u20 20) u62 62) u126 126),Z1333,Z1333⟩,⟨Z2199,(R (R (R Z5781 u62 62) u100 100) u126 126),Z2199,Z2199⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6546,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4652 u106 106),Z7585,(R Z563 u76 76)⟩,⟨(R u29 Z1474 29),Z5231,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6064,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3388,(R (R Z6779 u16 16) u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R (R Z7076 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z969,(R Z4864 u100 100),Z7824,Z969⟩,⟨Z1737,Z5434,Z1737,Z1737⟩,⟨Z2575,Z6280,Z2575,Z2575⟩⟩,⟨⟨Z270,(R Z4051 u76 76),Z7316,Z270⟩,⟨Z1170,(R (R Z4992 u76 76) u100 100),Z1170,Z1170⟩,⟨Z1975,(R (R Z5641 u62 62) u126 126),Z1975,Z1975⟩,⟨(R u63 Z2805 63),Z6424,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4370,(R (R Z7454 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1359,Z5121,Z1359,Z1359⟩,⟨Z2236,Z5956,Z2236,Z2236⟩,⟨(R u60 Z3056 60),Z6584,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4739 u76 76),(R Z7646 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),Z5264,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6106,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3462,(R (R Z6828 u64 64) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,(R (R Z7173 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1030,(R (R Z4911 u76 76) u100 100),Z1030,Z1030⟩,⟨(R Z1815 u100 100),(R (R (R Z5471 u62 62) u100 100) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2613 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,Z4124,(R (R (R Z7399 u16 16) u80 80) u88 88),Z293⟩,⟨Z1204,(R (R Z5022 u76 76) u106 106),Z1204,Z1204⟩,⟨(R u40 Z2043 40),(R Z5687 u106 106),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u40 Z2852 40),(R Z6460 u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z476,(R (R Z4463 u62 62) u126 126),(R (R (R Z7478 u16 16) u64 64) u80 80),Z476⟩,⟨Z1401,(R (R (R Z5155 u62 62) u100 100) u126 126),Z1401,Z1401⟩,⟨(R u60 Z2252 60),Z5992,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6654,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4771,Z7692,(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5315 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2473,Z6148,Z2473,Z2473⟩,⟨Z3531,Z6854,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R (R Z6937 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4801,Z7734,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1628 u64 64),(R Z5358 u20 20),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2515 113),Z6194,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3860,Z7245,(R Z167 u20 20)⟩,⟨Z1098,(R (R (R (R Z4950 u20 20) u62 62) u76 76) u126 126),Z1098,Z1098⟩,⟨Z1838,(R Z5552 u106 106),Z1838,Z1838⟩,⟨(R u49 Z2693 49),(R Z6356 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z334,(R Z4216 u100 100),(R (R Z7421 u16 16) u80 80),Z334⟩,⟨(R u93 Z1287 93),(R Z5066 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u106 106),(R (R Z5741 u62 62) u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2942,Z6516,Z2942,Z2942⟩⟩,⟨⟨Z536,(R Z4568 u100 100),Z7532,Z536⟩,⟨(R u60 Z1432 60),(R Z5203 u20 20),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2305 45),Z6038,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3339,(R (R Z6716 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,Z7003,(R u1 Z39 1)⟩,⟨Z930,(R (R Z4836 u62 62) u126 126),Z7778,Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5410 u20 20) u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6246 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3994,(R (R Z7296 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1146,(R Z4975 u76 76),Z1146,Z1146⟩,⟨Z1943,(R Z5608 u100 100),Z1943,Z1943⟩,⟨Z2776,Z6392,Z2776,Z2776⟩⟩,⟨⟨(R u40 Z360 40),Z4326,(R (R Z7439 u16 16) u80 80),(R u40 Z360 40)⟩,⟨Z1344,Z5098,Z1344,Z1344⟩,⟨Z2215,(R (R Z5809 u62 62) u126 126),Z2215,Z2215⟩,⟨(R u63 Z3016 63),Z6554,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z573,(R (R Z4687 u62 62) u126 126),(R Z7596 u64 64),Z573⟩,⟨(R u93 Z1484 93),Z5238,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6076,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3427,(R (R Z6784 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R (R Z7080 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z983,(R (R Z4874 u62 62) u126 126),(R Z7836 u64 64),Z983⟩,⟨(R Z1761 u100 100),Z5443,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2579 49),Z6288,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,(R Z4062 u76 76),(R Z7332 u88 88),Z281⟩,⟨Z1190,(R (R Z5002 u76 76) u100 100),Z1190,Z1190⟩,⟨(R u103 Z2019 103),Z5654,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2819 103),Z6432,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4382 u100 100),(R (R Z7458 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1370,Z5127,Z1370,Z1370⟩,⟨Z2240,Z5968,Z2240,Z2240⟩,⟨(R u60 Z3066 60),Z6592,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4749 u62 62) u76 76) u126 126),(R (R Z7651 u64 64) u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,(R Z5271 u100 100),Z1500,Z1500⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6114,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3488,(R Z6838 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R (R Z7191 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z1037 u88 88),(R Z4916 u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1822,(R (R Z5501 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z297,Z4136,(R (R Z7404 u16 16) u80 80),Z297⟩,⟨Z1211,(R (R Z5037 u76 76) u106 106),Z1211,Z1211⟩,⟨(R u40 Z2047 40),Z5694,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2867,(R Z6472 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z502,Z4492,(R (R Z7483 u16 16) u80 80),Z502⟩,⟨Z1407,(R (R Z5163 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u60 Z2256 60),Z6004,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z6664,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z722,Z4775,(R Z7696 u64 64),Z722⟩,⟨(R u29 Z1556 29),(R Z5322 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6158,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3545,Z6865,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R (R Z6943 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z904 u20 20),(R Z4806 u106 106),Z7739,(R Z904 u20 20)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z5371 u20 20) u62 62) u126 126),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z6208,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3866,Z7255,(R (R Z189 u76 76) u100 100)⟩,⟨Z1114,(R (R Z4956 u76 76) u100 100),Z1114,Z1114⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5568 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2720 113),Z6364,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4247 u62 62) u126 126),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u103 Z341 103)⟩,⟨Z1304,(R Z5073 u20 20),Z1304,Z1304⟩,⟨Z2157,(R Z5757 u100 100),Z2157,Z2157⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6524,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z555,(R (R (R Z4584 u62 62) u100 100) u126 126),Z7547,Z555⟩,⟨Z1450,(R Z5212 u100 100),Z1450,Z1450⟩,⟨(R u109 Z2314 109),Z6048,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,Z6753,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,Z7057,(R u1 Z43 1)⟩,⟨Z936,(R (R Z4847 u62 62) u126 126),Z7785,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5422,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6256,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z255,Z4016,(R (R (R Z7306 u16 16) u64 64) u80 80),Z255⟩,⟨Z1154,(R (R Z4981 u76 76) u100 100),Z1154,Z1154⟩,⟨Z1967,(R Z5618 u106 106),Z1967,Z1967⟩,⟨Z2783,(R Z6402 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u40 Z369 40),Z4334,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u40 Z369 40)⟩,⟨Z1348,(R Z5108 u106 106),Z1348,Z1348⟩,⟨Z2220,(R (R (R Z5841 u62 62) u106 106) u126 126),Z2220,Z2220⟩,⟨(R (R Z3046 u124 124) u127 127),Z6562,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z580,(R (R Z4714 u62 62) u126 126),(R Z7622 u64 64),Z580⟩,⟨(R u93 Z1488 93),Z5247,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z6084,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3437,(R (R Z6790 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,Z7105,(R u1 Z90 1)⟩,⟨Z988,(R (R Z4896 u62 62) u126 126),(R Z7842 u64 64),Z988⟩,⟨(R Z1786 u39 39),Z5455,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,(R (R Z4083 u76 76) u100 100),Z7346,Z285⟩,⟨Z1194,(R Z5008 u76 76),Z1194,Z1194⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5663 u100 100),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2832 103),Z6440,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z455,Z4402,(R (R Z7469 u16 16) u80 80),Z455⟩,⟨Z1388,(R (R Z5136 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2244,Z5976,Z2244,Z2244⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6600 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z671,Z4755,(R (R Z7659 u64 64) u88 88),Z671⟩,⟨(R u29 Z1505 29),(R Z5294 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6124 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3496,Z6843,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R (R Z7196 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R Z1041 u88 88),(R Z4924 u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1826,Z5523,Z1826,Z1826⟩,⟨(R u60 Z2642 60),(R (R Z6332 u16 16) u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z302,(R Z4163 u106 106),(R (R Z7408 u16 16) u80 80),Z302⟩,⟨Z1221,(R Z5043 u76 76),Z1221,Z1221⟩,⟨(R u40 (R Z2051 u39 39) 40),(R Z5708 u100 100),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6480 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4534,(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z509 u76 76) u106 106)⟩,⟨Z1411,(R (R (R Z5176 u62 62) u106 106) u126 126),Z1411,Z1411⟩,⟨Z2260,Z6012,Z2260,Z2260⟩,⟨(R (R Z3315 u124 124) u127 127),Z6676,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z750,(R Z4784 u20 20),Z7712,Z750⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5329 u20 20),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2495 49),(R Z6166 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3559,Z6872,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z6905 u88 88),(R u1 Z8 1)⟩,⟨(R Z774 u80 80),(R (R Z4789 u20 20) u100 100),Z7721,(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5340 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),Z6180,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z152,Z3823,(R (R (R Z7201 u16 16) u64 64) u80 80),Z152⟩,⟨(R u93 Z1076 93),(R Z4933 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1831 40),Z5533,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z6342 u16 16) u80 80),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4183 u62 62) u126 126),(R (R Z7413 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1254,(R Z5057 u20 20),Z1254,Z1254⟩,⟨(R u45 Z2084 45),(R (R Z5723 u62 62) u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),Z6494,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z515,(R (R Z4548 u62 62) u126 126),Z7512,Z515⟩,⟨(R u60 Z1417 60),(R (R Z5188 u62 62) u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),Z6022,(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124)⟩,⟨Z3320,Z6696,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z6965,(R u65 Z31 65)⟩,⟨Z920,(R Z4816 u100 100),(R Z7753 u64 64),Z920⟩,⟨(R Z1655 u80 80),(R (R (R (R Z5380 u20 20) u62 62) u100 100) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),Z6228,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z3882,Z7278,Z194⟩,⟨Z1138,(R (R (R Z4964 u62 62) u76 76) u126 126),Z1138,Z1138⟩,⟨Z1924,Z5587,Z1924,Z1924⟩,⟨Z2753,Z6378,Z2753,Z2753⟩⟩,⟨⟨(R u103 Z346 103),(R Z4266 u20 20),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u103 Z346 103)⟩,⟨Z1327,(R (R Z5081 u20 20) u106 106),Z1327,Z1327⟩,⟨Z2189,(R Z5774 u100 100),Z2189,Z2189⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6536,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4614 u62 62) u126 126),(R Z7576 u88 88),(R Z560 u76 76)⟩,⟨(R u29 Z1468 29),Z5224,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z6058,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3382,Z6766,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R (R Z7071 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z962,(R (R Z4857 u62 62) u126 126),Z7820,Z962⟩,⟨Z1734,Z5431,Z1734,Z1734⟩,⟨(R u113 Z2557 113),Z6272,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z264,(R (R Z4042 u62 62) u126 126),Z7311,Z264⟩,⟨Z1165,(R Z4987 u76 76),Z1165,Z1165⟩,⟨(R Z1972 u104 104),(R Z5634 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2789 63),Z6414,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4362 u62 62) u126 126),(R (R Z7450 u16 16) u80 80),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1356,Z5116,Z1356,Z1356⟩,⟨Z2229,(R (R Z5858 u62 62) u126 126),Z2229,Z2229⟩,⟨(R Z3051 u127 127),Z6578,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4735 u20 20) u76 76),(R Z7641 u88 88),(R Z590 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z6094,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3456,(R Z6819 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R Z7144 u64 64),(R u1 Z101 1)⟩,⟨Z1024,(R Z4907 u76 76),Z1024,Z1024⟩,⟨(R u103 Z1808 103),(R Z5464 u100 100),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2604 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,(R (R (R Z4114 u62 62) u76 76) u126 126),(R Z7387 u64 64),Z290⟩,⟨(R Z1199 u88 88),(R (R Z5016 u76 76) u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2029 103),Z5674,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u40 Z2846 40),(R Z6454 u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z471,(R Z4431 u100 100),(R (R Z7474 u16 16) u80 80),Z471⟩,⟨Z1394,(R Z5148 u100 100),Z1394,Z1394⟩,⟨Z2249,Z5986,Z2249,Z2249⟩,⟨(R u63 Z3229 63),Z6640,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z696,(R (R Z4766 u62 62) u126 126),(R (R Z7681 u64 64) u88 88),Z696⟩,⟨(R u93 Z1529 93),(R (R Z5308 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z6142,Z2435,Z2435⟩,⟨Z3506,Z6850,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R (R (R Z6934 u16 16) u80 80) u88 88),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4797 u20 20) u62 62) u126 126),Z7730,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),(R (R (R Z5350 u20 20) u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2512 113),(R Z6188 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3854,Z7238,(R Z164 u20 20)⟩,⟨Z1091,(R (R Z4941 u20 20) u76 76),Z1091,Z1091⟩,⟨(R u40 Z1835 40),(R Z5542 u100 100),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R Z2679 u100 100) u124 124),Z6350,(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩,⟨⟨Z331,Z4200,(R (R Z7418 u16 16) u80 80),Z331⟩,⟨Z1278,Z5061,Z1278,Z1278⟩,⟨(R u109 Z2121 109),(R (R (R Z5736 u62 62) u106 106) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),Z6506,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z522,(R Z4556 u100 100),Z7522,Z522⟩,⟨Z1425,(R Z5196 u20 20),Z1425,Z1425⟩,⟨(R u45 Z2298 45),Z6030,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3328,(R Z6708 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,Z6985,(R u1 Z36 1)⟩,⟨Z924,Z4827,(R Z7765 u64 64),Z924⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R (R Z5401 u20 20) u62 62) u106 106) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z6240,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3976 u76 76),(R Z7291 u64 64),(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),(R (R Z4972 u76 76) u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z1936 40),Z5602,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2770,Z6386,Z2770,Z2770⟩⟩,⟨⟨Z356,Z4318,(R (R Z7435 u16 16) u80 80),Z356⟩,⟨Z1335,Z5090,Z1335,Z1335⟩,⟨Z2209,(R (R (R Z5784 u62 62) u100 100) u126 126),Z2209,Z2209⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6548,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z567,(R (R (R Z4666 u62 62) u106 106) u126 126),Z7586,Z567⟩,⟨(R u29 Z1475 29),(R (R Z5233 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2323 109),Z6066,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3413,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R (R Z7077 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z970,(R (R (R Z4866 u62 62) u100 100) u126 126),Z7830,Z970⟩,⟨Z1757,(R Z5436 u106 106),Z1757,Z1757⟩,⟨(R u49 Z2576 49),Z6282,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z275,(R Z4052 u76 76),(R Z7320 u88 88),Z275⟩,⟨Z1172,(R (R Z4995 u76 76) u106 106),Z1172,Z1172⟩,⟨(R Z1976 u104 104),(R (R Z5645 u62 62) u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2810 u39 39),Z6426,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u1 Z414 1),Z4374,(R (R Z7455 u16 16) u80 80),(R u1 Z414 1)⟩,⟨Z1360,Z5122,Z1360,Z1360⟩,⟨Z2237,Z5958,Z2237,Z2237⟩,⟨(R u60 Z3060 60),Z6586,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4740 u76 76),(R Z7647 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),(R (R Z5266 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),Z6108,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,Z6829,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R (R Z7188 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1031,(R Z4912 u76 76),Z1031,Z1031⟩,⟨(R u40 Z1819 40),Z5477,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2614 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z294,(R Z4125 u20 20),(R (R Z7400 u16 16) u80 80),Z294⟩,⟨Z1205,(R Z5023 u76 76),Z1205,Z1205⟩,⟨(R u40 Z2044 40),(R Z5689 u106 106),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2853,(R Z6466 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z478,(R Z4474 u100 100),(R (R Z7480 u16 16) u80 80),Z478⟩,⟨Z1402,(R Z5158 u106 106),Z1402,Z1402⟩,⟨Z2253,Z5994,Z2253,Z2253⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6656,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4772,Z7693,(R Z719 u80 80)⟩,⟨Z1553,(R Z5316 u20 20),Z1553,Z1553⟩,⟨(R Z2482 u104 104),Z6152,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3536,(R Z6855 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R (R Z6939 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4802,Z7735,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5361 u20 20) u62 62) u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z6196,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z173,Z3861,Z7248,Z173⟩,⟨Z1107,(R Z4953 u76 76),Z1107,Z1107⟩,⟨Z1842,Z5554,Z1842,Z1842⟩,⟨(R u113 Z2708 113),Z6358,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4227 u106 106),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 Z335 103)⟩,⟨(R u93 Z1292 93),Z5067,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2150,(R (R Z5745 u62 62) u126 126),Z2150,Z2150⟩,⟨Z2946,Z6518,Z2946,Z2946⟩⟩,⟨⟨Z550,(R Z4576 u100 100),Z7533,Z550⟩,⟨Z1440,(R (R (R Z5206 u20 20) u62 62) u126 126),Z1440,Z1440⟩,⟨(R u45 Z2306 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,Z6724,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,Z7016,(R u1 Z40 1)⟩,⟨Z932,Z4838,(R Z7781 u64 64),Z932⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5413 u20 20) u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6248 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,Z4006,(R (R Z7300 u16 16) u80 80),Z244⟩,⟨(R Z1147 u88 88),(R (R (R Z4977 u62 62) u76 76) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,(R (R Z5610 u100 100) u106 106),Z1956,Z1956⟩,⟨Z2779,Z6394,Z2779,Z2779⟩⟩,⟨⟨(R u40 Z363 40),(R Z4330 u100 100),(R (R Z7440 u16 16) u80 80),(R u40 Z363 40)⟩,⟨Z1345,(R (R Z5100 u62 62) u126 126),Z1345,Z1345⟩,⟨Z2217,(R (R Z5812 u62 62) u126 126),Z2217,Z2217⟩,⟨(R u63 Z3018 63),Z6556,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z574,(R (R Z4702 u62 62) u126 126),(R Z7604 u64 64),Z574⟩,⟨(R u93 Z1485 93),(R Z5240 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6078,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3432,(R (R Z6786 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z87,Z3737,(R (R (R Z7081 u16 16) u64 64) u80 80),Z87⟩,⟨Z984,(R Z4885 u106 106),(R Z7839 u64 64),Z984⟩,⟨(R (R Z1762 u100 100) u106 106),Z5445,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2586 49),(R Z6290 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z282,(R Z4073 u76 76),(R Z7341 u88 88),Z282⟩,⟨Z1191,(R Z5003 u76 76),Z1191,Z1191⟩,⟨(R u103 Z2021 103),Z5657,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2820,Z6434,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z446 65),(R Z4384 u100 100),(R (R Z7459 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1380,(R Z5128 u100 100),Z1380,Z1380⟩,⟨Z2241,(R (R Z5970 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u60 Z3067 60),Z6594,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4752 u20 20),(R Z7654 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5273 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z6116,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3489,Z6839,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,(R (R Z7192 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z4919 u62 62) u76 76) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 Z1823 40),(R (R Z5519 u62 62) u126 126),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2626,(R (R Z6326 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z298,Z4138,(R (R Z7405 u16 16) u80 80),Z298⟩,⟨Z1215,(R (R Z5038 u76 76) u106 106),Z1215,Z1215⟩,⟨(R u40 Z2048 40),(R (R Z5696 u62 62) u126 126),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2868,(R Z6474 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4506 u62 62) u126 126),(R (R Z7484 u16 16) u80 80),(R Z506 u76 76)⟩,⟨Z1408,(R Z5172 u106 106),Z1408,Z1408⟩,⟨Z2257,Z6006,Z2257,Z2257⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z6668,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z724,(R Z4777 u106 106),Z7698,Z724⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5323 u20 20),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6160,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3546,(R Z6868 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R (R Z6944 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z905 u20 20),Z4809,(R Z7740 u64 64),(R Z905 u20 20)⟩,⟨Z1639,(R (R Z5373 u20 20) u100 100),Z1639,Z1639⟩,⟨(R u113 Z2521 113),Z6210,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3868,Z7259,(R Z190 u100 100)⟩,⟨Z1119,(R Z4957 u76 76),Z1119,Z1119⟩,⟨(R u109 Z1905 109),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z6366,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4248 u62 62) u126 126),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u103 Z342 103)⟩,⟨Z1307,(R Z5075 u20 20),Z1307,Z1307⟩,⟨Z2158,(R (R (R Z5759 u62 62) u100 100) u126 126),Z2158,Z2158⟩,⟨(R (R Z2994 u124 124) u126 126),Z6528,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z556,(R Z4595 u106 106),Z7552,Z556⟩,⟨(R (R Z1462 u76 76) u124 124),Z5213,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2315 109),Z6050,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3359,Z6754,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,Z7066,(R u1 Z44 1)⟩,⟨(R Z957 u20 20),(R Z4849 u100 100),(R Z7786 u64 64),(R Z957 u20 20)⟩,⟨Z1712,(R Z5424 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6258,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z256,Z4028,Z7307,Z256⟩,⟨Z1155,(R Z4982 u76 76),Z1155,Z1155⟩,⟨Z1968,Z5621,Z1968,Z1968⟩,⟨(R Z2784 u126 126),(R Z6404 u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u40 Z372 40),Z4336,(R (R Z7444 u16 16) u80 80),(R u40 Z372 40)⟩,⟨Z1349,Z5109,Z1349,Z1349⟩,⟨Z2222,(R Z5843 u106 106),Z2222,Z2222⟩,⟨(R (R Z3047 u124 124) u127 127),Z6564,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z581,(R (R Z4715 u62 62) u126 126),(R Z7631 u64 64),Z581⟩,⟨(R u93 Z1489 93),(R Z5248 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z6086,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3451,(R (R Z6791 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,Z7118,(R u1 Z91 1)⟩,⟨Z1017,(R (R Z4899 u62 62) u126 126),Z7843,Z1017⟩,⟨(R Z1787 u39 39),Z5458,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z286,(R (R Z4084 u76 76) u100 100),Z7351,Z286⟩,⟨(R Z1195 u88 88),(R (R (R Z5010 u62 62) u76 76) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5666 u100 100),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2835 u127 127),Z6442,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z459,Z4406,(R (R Z7470 u16 16) u80 80),Z459⟩,⟨Z1389,(R Z5138 u100 100),Z1389,Z1389⟩,⟨(R u60 Z2245 60),Z5978,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6630,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4756,(R Z7668 u88 88),(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z5296 u62 62) u106 106) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),Z6126,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3498,Z6845,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R (R Z7197 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1042,(R Z4925 u76 76),Z1042,Z1042⟩,⟨Z1827,(R Z5525 u106 106),Z1827,Z1827⟩,⟨(R u60 Z2645 60),(R (R Z6334 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z308,Z4167,(R (R Z7409 u16 16) u80 80),Z308⟩,⟨(R Z1223 u20 20),(R (R (R Z5045 u62 62) u76 76) u126 126),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u40 (R Z2053 u39 39) 40),(R (R Z5710 u100 100) u106 106),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6482 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z510 u106 106),Z4538,(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z510 u106 106)⟩,⟨Z1412,Z5179,Z1412,Z1412⟩,⟨(R u60 Z2261 60),Z6014,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3316 u124 124) u126 126),Z6680,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z767,(R Z4785 u20 20),Z7715,Z767⟩,⟨(R u29 Z1567 29),(R (R Z5330 u20 20) u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),Z6170,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3561,(R Z6873 u64 64),Z3561,Z3561⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38531 ok38531)
