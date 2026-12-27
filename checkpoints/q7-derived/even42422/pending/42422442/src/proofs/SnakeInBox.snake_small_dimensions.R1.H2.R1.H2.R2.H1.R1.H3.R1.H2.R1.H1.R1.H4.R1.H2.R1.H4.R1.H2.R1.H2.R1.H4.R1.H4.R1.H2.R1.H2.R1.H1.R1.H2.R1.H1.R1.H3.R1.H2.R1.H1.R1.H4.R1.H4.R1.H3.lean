import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s37420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 1153022670817132582) (lf 57349)) (node (lf 319523) (lf 138546787237955) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 7527082324569524437036) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 891803996086911014) (lf 1876131) (lf 1876131))) (node (node (lf 9739988966106397196292) (lf 3391869) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128105521160359) (lf 7527082309176361648144) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044953874094915720) (lf 8265060178308352278580) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7315742797) (lf 1130538760896692312) (lf 7315742797) (lf 7315742797))) (node (node (lf 81605370723237347941498886) (lf 963877532842246168) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 368681) (lf 810731501045317656) (lf 368681) (lf 368681)) (node (lf 9003002018649834406084) (lf 1098963530357309448) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980628) (lf 9002749775282748817420) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10256777027746147745798) (lf 878300895061114926) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989974287270038) (lf 8265006123018195828766) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1810635) (lf 1071941933398343700) (lf 1810635) (lf 1810635)) (node (lf 3326211) (lf 17181212708) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3539277) (lf 9002983986652628320312) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 6420151563962208682000) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304824) (lf 9298077842039919706156) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 1130522266074546232) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268844169) (lf 711647910458277904) (lf 10268844169) (lf 10268844169)) (node (lf 15771984011) (lf 954842291477528592) (lf 15771984011) (lf 15771984011)) (node (lf 13758931085) (lf 954868679756595264) (lf 13758931085) (lf 13758931085)) (node (lf 1067481769849749676) (lf 1108016360619688046) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1140973581) (lf 107212987547678) (lf 1140973581) (lf 1140973581)) (node (lf 1990835) (lf 954846689524039704) (lf 1990835) (lf 1990835)) (node (lf 103366625961301253300994070) (lf 891797947766325260) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913337) (lf 127552879132686) (lf 7986913337) (lf 7986913337))) (node (node (lf 14429642887) (lf 918841538447507508) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 6420241649148895789096) (lf 12416622761) (lf 12416622761)) (node (lf 8389402717) (lf 1130531059885998102) (lf 8389402717) (lf 8389402717)) (node (lf 3244303) (lf 17181376568) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 9002983994349209714758) (lf 10000375941)) (node (lf 127005338443943) (lf 7822131135164449013776) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953868503918561476612) (lf 8264952088618760306734) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274567) (lf 1130531062973005892) (lf 7047274567) (lf 7047274567))) (node (node (lf 5167489035) (lf 918813493921603600) (lf 5167489035) (lf 5167489035)) (node (lf 1062944631225090188) (lf 7822131139562495524888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101173905) (lf 9298122895628379537484) (lf 15101173905) (lf 15101173905)) (node (lf 16040902830) (lf 127552476479496) (lf 16040902830) (lf 16040902830))) (node (node (lf 7748434236364146507923) (lf 864783498371137576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 7822176178857304195102) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 10403037198) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 134150351650836) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462613) (lf 105558351306816) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 7084360464600666636328) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 15570526312) (lf 6510338135) (lf 6510338135)) (node (lf 3359007) (lf 135254426697816) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174537) (lf 7084324422609508073488) (lf 31338833174537) (lf 31338833174537)) (node (lf 14564253893) (lf 1135002771931119662) (lf 14564253893) (lf 14564253893)) (node (lf 15503777959) (lf 1130533262130511942) (lf 15503777959) (lf 15503777959))) (node (node (lf 774698310208405636) (lf 878294296514854936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176664260774) (lf 7527046284777389129752) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369477) (lf 16845438984) (lf 48933972369477) (lf 48933972369477)) (node (lf 9224480056519836713138) (lf 81373255860236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190661) (lf 878300894926897196) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416606359) (lf 783713201815928862) (lf 12416606359) (lf 12416606359)) (node (lf 123709622509721) (lf 1130485979774369812) (lf 123709622509721) (lf 123709622509721)) (node (lf 210014103650366) (lf 127553416003606) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 156136825323532) (lf 963882483530252364) (lf 156136825323532) (lf 156136825323532)) (node (lf 532541) (lf 1008898681950814248) (lf 532541) (lf 532541)) (node (lf 1585320401457348696) (lf 882795697320525860) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326247) (lf 7969741127546529169444) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1153051258119880742) (lf 1204357)) (node (lf 1368227) (lf 1008922871206674499) (lf 1368227) (lf 1368227)) (node (lf 516143) (lf 8264952087519248678956) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 1044926383417786406) (lf 1892515) (lf 1892515))) (node (node (lf 9740061028098951421956) (lf 3506557) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 128104447385737) (lf 8264952072126085890064) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 1008905279020580916) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 1071984265065775208) (lf 8389500973) (lf 8389500973))) (node (node (lf 96216999387271) (lf 1135014318682636312) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362412049) (lf 9297969744653746339864) (lf 4362412049) (lf 4362412049)) (node (lf 9003002017000365523092) (lf 140747891343368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 9002839847275296391180) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118207768879251) (lf 918841538044854318) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 7896125284738862252062) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 1130538756333289492) (lf 1827019) (lf 1827019)) (node (lf 3482023) (lf 129753513033766) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 9003056044246666379320) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 684626313432203280) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441922744) (lf 1135001672419491884) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 1071957876786708536) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 774698303698001936) (lf 1006739467) (lf 1006739467)) (node (lf 7315234859) (lf 8265096187314162008080) (lf 7315234859) (lf 7315234859)) (node (lf 8707854107422429315212) (lf 7896161332227578953792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1130538762775740532) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 1008913529518686238) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638464533) (lf 7896161310237346398232) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 1130531059214909452) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852597337) (lf 135249460641806) (lf 7852597337) (lf 7852597337))) (node (node (lf 31337759301653) (lf 963869287243235380) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416524441) (lf 7822194198753371848744) (lf 12416524441) (lf 12416524441)) (node (lf 761941) (lf 11007123492) (lf 761941) (lf 761941)) (node (lf 3162391) (lf 17181474884) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221666949) (lf 3539291) (lf 1153052359779008582) (lf 13221666949)) (node (lf 11745419399) (lf 6346436645261274316816) (lf 11745419399) (lf 11745419399)) (node (lf 14295867589) (lf 7822284274044454305838) (lf 14295867589) (lf 14295867589)) (node (lf 7986798663) (lf 1130534361507938372) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217707533) (lf 954870333050617872) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433647) (lf 6346436649659320827928) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1008923970718318670) (lf 5839167571) (lf 5839167571)) (node (lf 909417) (lf 135249057988616) (lf 909417) (lf 909417))) (node (node (lf 5704425491) (lf 954870334661230632) (lf 5704425491) (lf 5704425491)) (node (lf 134702591025317) (lf 6420241643651337650206) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288983) (lf 828747553117241358) (lf 6510288983) (lf 6510288983)) (node (lf 14020088509751603462204) (lf 8560036929110215540756) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 119309428007061) (lf 963875884313002048) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564827) (lf 8264952085320225423400) (lf 1564827) (lf 1564827)) (node (lf 6376054863) (lf 15973179502) (lf 6376054863) (lf 6376054863)) (node (lf 3490079) (lf 135255500439656) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 7046766629) (lf 7895981161854204739600) (lf 7046766629) (lf 7046766629)) (node (lf 1630345) (lf 8265105211006091182126) (lf 1630345) (lf 1630345)) (node (lf 15638257833) (lf 1130537660177088582) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891447050372) (lf 783709901133471768) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 8264916047727113371672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 1130494775062216712) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566565) (lf 91268860657676) (lf 8389566565) (lf 8389566565))) (node (node (lf 810731505810817156) (lf 918828892922937388) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577454265) (lf 9297942726354516951070) (lf 16577454265) (lf 16577454265)) (node (lf 14564368537) (lf 747682760227078164) (lf 14564368537) (lf 14564368537)) (node (lf 17249042624) (lf 135249997512726) (lf 17249042624) (lf 17249042624))) (node (node (lf 1302559) (lf 1008918479804039244) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 9298113868637915480104) (lf 8389107765) (lf 8389107765)) (node (lf 15101321433) (lf 1130522264732368932) (lf 15101321433) (lf 15101321433)) (node (lf 3326259) (lf 7305739405685070168100) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 7969885253729721565240) (lf 1204359)) (node (lf 29140078370853) (lf 1008923977362178134) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 7822284272944942678060) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 1098969578946330662) (lf 1990851) (lf 1990851))) (node (node (lf 10268778631) (lf 3408255) (lf 10268778631) (lf 10268778631)) (node (lf 1044936279962468488) (lf 7822284257551779889168) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 42336231399437) (lf 8265105214304626065460) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639725) (lf 1108013062084804712) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6420178585566483398790) (lf 783715955963707422) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11215908652483279650832) (lf 7896071238244798824472) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 65426915254343) (lf 698140415009931276) (lf 65426915254343) (lf 65426915254343)) (node (lf 974951) (lf 1153040261258608652) (lf 974951) (lf 974951))) (node (node (lf 10268893319) (lf 1008901980485435427) (lf 10268893319) (lf 10268893319)) (node (lf 31339638497305) (lf 963857187447881758) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056403) (lf 738675561106538518) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 17181229094) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 1153051259327840312) (lf 4630618117)) (node (lf 1368103) (lf 9297843639466133225488) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 8265105209906579554348) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1130538758749208632) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 878297594512916496) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 9298167898639304491024) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232104501263) (lf 9298122889031309770816) (lf 52232104501263) (lf 52232104501263)) (node (lf 909359) (lf 76974940848136) (lf 909359) (lf 909359))) (node (node (lf 79724123619464) (lf 774711505823563816) (lf 79724123619464) (lf 79724123619464)) (node (lf 93089501971846011145191444) (lf 9298122867041077215256) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804653068487) (lf 1130534357749841932) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693418338862825560) (lf 1153052356020912142) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 31337759285257) (lf 1008905279020490804) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288604825) (lf 6641611585233067819048) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101305045) (lf 12349300792) (lf 15101305045) (lf 15101305045)) (node (lf 3408153) (lf 130855172161606) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3440993) (lf 9003074076237361938520) (lf 1006706695)) (node (lf 1384489) (lf 7527028265980833103888) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 918829986730311726) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1130538759554515012) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017446539126980612) (lf 1008885487811190800) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468943) (lf 7527028270378879615000) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 9298122900026426048596) (lf 14430150867) (lf 14430150867)) (node (lf 7986896979) (lf 1153011673687425032) (lf 7986896979) (lf 7986896979))) (node (node (lf 3556941829) (lf 1008913530189774888) (lf 3556941829) (lf 3556941829)) (node (lf 134702322458773) (lf 774706002561171486) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332377) (lf 1044920335231418382) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304224653501) (lf 9002983966861419020308) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 972878684850667668) (lf 1008913531800387648) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056371) (lf 7822284270745919422504) (lf 2056371) (lf 2056371)) (node (lf 6375989279) (lf 16510050422) (lf 6375989279) (lf 6375989279)) (node (lf 3227941) (lf 135255768875116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 13355835527) (lf 13355835527)) (node (lf 3825541129) (lf 7084333429808762830864) (lf 3825541129) (lf 3825541129)) (node (lf 1908933) (lf 864790089736650804) (lf 1908933) (lf 1908933)) (node (lf 7449960491) (lf 140754334302278) (lf 7449960491) (lf 7449960491))) (node (node (lf 43432789811215) (lf 878300893584719896) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362461225) (lf 7527055291976643887128) (lf 4362461225) (lf 4362461225)) (node (lf 102762974726246480931749908) (lf 891797947497889800) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852433461) (lf 127552744914956) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087049461892) (lf 954857689941966892) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12013854871) (lf 7822230222052832739358) (lf 12013854871) (lf 12013854871)) (node (lf 761939) (lf 882790749048438804) (lf 761939) (lf 761939)) (node (lf 141304157438144) (lf 1153040261929697302) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10551960982613777367054) (lf 116559171977294) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953559221) (lf 6641611587432091074604) (lf 12953559221) (lf 12953559221)) (node (lf 17248821465) (lf 1098968479434702884) (lf 17248821465) (lf 17248821465)) (node (lf 3359035) (lf 8560181053094384680996) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3375437) (lf 9002902921859335503928) (lf 1335435)) (node (lf 99517413531813) (lf 1135030264486920288) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 918828887218683948) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 140754334040102) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325701) (lf 3539327) (lf 92919001325701) (lf 92919001325701)) (node (lf 11611234443) (lf 918813494055895056) (lf 11611234443) (lf 11611234443)) (node (lf 12249052438445024641036) (lf 7822338327135587500096) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 130307497500845) (lf 1130534364192292972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783713206245908614) (lf 878307491057238046) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1482931) (lf 7822338305145354944536) (lf 1482931) (lf 1482931)) (node (lf 47834326425623) (lf 747682759690207244) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 90169483231246) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 1135002774548742190) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 9298113863140357341214) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956932425629850) (lf 882790749182656534) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326217) (lf 129754720993336) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 8560181070686570725444) (lf 9463472261)) (node (lf 10847144904496058220550) (lf 6641539514444890226704) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630403) (lf 7527082325669036064814) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1130512371275055172) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 864780748316999696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 6641539518842936737816) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879339945998) (lf 1008918473160114252) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040935654) (lf 90169080578056) (lf 16040935654) (lf 16040935654))) (node (node (lf 12013707411) (lf 878297596123529256) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 6641584558137745408030) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 1130538755796418572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693417238545760312) (lf 118757188632596) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10330573028832560988180) (lf 918839882200645667) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1414164371881738282) (lf 7822203205952626606120) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16980353237) (lf 13288824902) (lf 16980353237) (lf 16980353237)) (node (lf 3440925) (lf 127557845188696) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3539297) (lf 9076897090125446414440) (lf 1543626759)) (node (lf 57727112241189) (lf 8264898028930557345808) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 9298077843139431333934) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 1130522267014070342) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 1135014318145765392) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971407) (lf 9297915701458217795608) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 698136016694919176) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 1153049057083326472) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840614172431630340) (lf 783720904101576748) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 9297933719155262193694) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509781) (lf 1098963530759962638) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513899808129212) (lf 1153056754470141972) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1302683) (lf 1135014321366990912) (lf 1302683) (lf 1302683)) (node (lf 9224227824150015983770) (lf 7822338313941447966760) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 747687708499165220) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 135256305746036) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 7895990169053459496976) (lf 101716168335525) (lf 101716168335525)) (node (lf 1908953) (lf 9298023803242437673012) (lf 1908953) (lf 1908953)) (node (lf 16040943819) (lf 1071975468972752984) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750407) (lf 107212584894488) (lf 25840603750407) (lf 25840603750407)) (node (lf 532527) (lf 8264925054926368129048) (lf 532527) (lf 532527)) (node (lf 119311307415701) (lf 1044920334828765192) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 135249326424076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47830433718291) (lf 1008913530458210348) (lf 47830433718291) (lf 47830433718291)) (node (lf 16577454231) (lf 7527136360068471586846) (lf 16577454231) (lf 16577454231)) (node (lf 680011) (lf 972862741596012564) (lf 680011) (lf 680011)) (node (lf 3219847) (lf 127554355527716) (lf 3219847) (lf 3219847))) (node (node (lf 999903581552459918) (lf 123151745400867) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980091061) (lf 7895990184446622285868) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 140754334023716) (lf 1892581) (lf 1892581)) (node (lf 3375425) (lf 8781713118765142343716) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 8560181054193896308774) (lf 77978150488493595035746308)) (node (lf 352291) (lf 138551552344142) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 810742496161595436) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 1130512369261789222) (lf 1925351) (lf 1925351))) (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104447402121) (lf 810727102998806544) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 9298077846437966217268) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 140754334449752) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 87420906365067) (lf 1008889885857701912) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362444817) (lf 7822230218754297856024) (lf 4362444817) (lf 4362444817)) (node (lf 8117540287063797563540) (lf 1130537656016338952) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980596) (lf 7969822179145682452492) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10256777031044749778950) (lf 864786796906020910) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1107986675349635222) (lf 9298023791147809767454) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2056413) (lf 1130534358286712852) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 101166210285606) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3359055) (lf 9076770962947600744504) (lf 1089541)) (node (lf 125906229502117) (lf 6641512492847125954576) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 954857684640317484) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 1044936279022436408) (lf 7315693605) (lf 7315693605))) (node (node (lf 11342585993) (lf 878288798419763216) (lf 11342585993) (lf 11342585993)) (node (lf 8633859947400709554314) (lf 963849490866487312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906480269) (lf 963875879145553984) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413930401964) (lf 1130538762373087342) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1140973577) (lf 954852741804097566) (lf 1140973577) (lf 1140973577)) (node (lf 1482805) (lf 963853888912998424) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1130512367516958732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815065) (lf 129751902421006) (lf 7986815065) (lf 7986815065))) (node (node (lf 7895918115861830975622) (lf 107214463942708) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 6641602578033813061672) (lf 12416622745) (lf 12416622745)) (node (lf 794717) (lf 1071941933532561430) (lf 794717) (lf 794717)) (node (lf 3260687) (lf 118760409858116) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 8781695123058330501190) (lf 11074117765)) (node (lf 11342766215) (lf 7895918111459421437968) (lf 11342766215) (lf 11342766215)) (node (lf 11953940561512599404548) (lf 9297969756748374245422) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 1062957274601717828) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140957189) (lf 918841536031588368) (lf 1140957189) (lf 1140957189)) (node (lf 1062952877763674252) (lf 7895918115857467949080) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1843345) (lf 9298167931624653324364) (lf 1843345) (lf 1843345)) (node (lf 131407344877742) (lf 129751499767816) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 878307491728326696) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 7895963155152276619294) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348821) (lf 16845488142) (lf 53332287348821) (lf 53332287348821)) (node (lf 1711436585663037532) (lf 135249863294996) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 101715094462601) (lf 107215269249088) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056381) (lf 7527082322370501181480) (lf 2056381) (lf 2056381)) (node (lf 6510338127) (lf 16846225512) (lf 6510338127) (lf 6510338127)) (node (lf 3408159) (lf 17181638744) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 7527046280379342618640) (lf 57727112241161) (lf 57727112241161)) (node (lf 13356277897) (lf 7896161322331974303790) (lf 13356277897) (lf 13356277897)) (node (lf 1908841) (lf 1071965573368102982) (lf 1908841) (lf 1908841))) (node (node (lf 918813498284261508) (lf 774702701744513048) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071952929991475342) (lf 774702704026288152) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135158341) (lf 738675560167014408) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 7231790286609372577804) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235077) (lf 864785690750451747) (lf 117108257235077) (lf 117108257235077)) (node (lf 16577405107) (lf 7822203200455068467230) (lf 16577405107) (lf 16577405107)) (node (lf 14564384921) (lf 10403086356) (lf 14564384921) (lf 14564384921)) (node (lf 1720439936224313406) (lf 129752439291926) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 156136825651220) (lf 1008918473160097827) (lf 156136825651220) (lf 156136825651220)) (node (lf 8389140541) (lf 1134999473396236328) (lf 8389140541) (lf 8389140541)) (node (lf 193520556818524) (lf 891802896575283236) (lf 193520556818524) (lf 193520556818524)) (node (lf 3244331) (lf 8560036937906308562980) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1153052357631524902) (lf 1335429)) (node (lf 1400995) (lf 1008922877850550356) (lf 1400995) (lf 1400995)) (node (lf 516127) (lf 9297969755648862617644) (lf 516127) (lf 516127)) (node (lf 1990891) (lf 1130531060959739942) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432583) (lf 3539325) (lf 84122371432583) (lf 84122371432583)) (node (lf 828755251310133384) (lf 9297969740255699828752) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772246155) (lf 1135006070466002996) (lf 15772246155) (lf 15772246155)) (node (lf 7315497005) (lf 1130534363923857512) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938927759) (lf 756694358199435294) (lf 96217938927759) (lf 96217938927759)) (node (lf 532521) (lf 7527136356769936703512) (lf 532521) (lf 532521)) (node (lf 9003002018649834291348) (lf 140754333794312) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041811574325428) (lf 8560262104693537964044) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 87421443301511) (lf 95668451000366) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542185) (lf 8265060166213724373022) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 140754333892628) (lf 2056415) (lf 2056415)) (node (lf 3514795) (lf 130853024677926) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 9076843020541638803512) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 7822104113566684741648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441906360) (lf 7896161321232462676012) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906709733) (lf 1130534360702631992) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033271307) (lf 774708755769425936) (lf 5033271307) (lf 5033271307)) (node (lf 3020201997) (lf 9298113855443775946768) (lf 3020201997) (lf 3020201997)) (node (lf 61028197556295) (lf 8265096213702441074752) (lf 61028197556295) (lf 61028197556295)) (node (lf 909419) (lf 140754334679156) (lf 909419) (lf 909419))) (node (node (lf 9731956877) (lf 1134996726899245086) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864357) (lf 8265096191712208519192) (lf 64325255864357) (lf 64325255864357)) (node (lf 122610110881943) (lf 1062934733606715404) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852597305) (lf 17181032462) (lf 7852597305) (lf 7852597305))) (node (node (lf 48929945346069) (lf 963877534721294388) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288703145) (lf 7895981175048344272936) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369933) (lf 16845668388) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 118760544075846) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 9003056061838852423768) (lf 13221798021)) (node (lf 15503581351) (lf 6420223621556246741008) (lf 15503581351) (lf 15503581351)) (node (lf 14295801989) (lf 7896071250339426730030) (lf 14295801989) (lf 14295801989)) (node (lf 7986798631) (lf 1098986071620747332) (lf 7986798631) (lf 7986798631))) (node (node (lf 3020005381) (lf 963849490866135056) (lf 3020005381) (lf 3020005381)) (node (lf 3154468903) (lf 6420223625954293252120) (lf 3154468903) (lf 3154468903)) (node (lf 7718215763) (lf 1135024762163740750) (lf 7718215763) (lf 7718215763)) (node (lf 893033) (lf 17180983304) (lf 893033) (lf 893033))) (node (node (lf 3556974613) (lf 963862690173468712) (lf 3556974613) (lf 3556974613)) (node (lf 134702591025301) (lf 6641602572536254922782) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348761) (lf 882790748645785614) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224719085) (lf 7305739396888977145876) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119309428007049) (lf 963877535526600768) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056383) (lf 9297969753449839362088) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 16846274670) (lf 778327) (lf 778327)) (node (lf 3522847) (lf 17181769832) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3391859) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 8264916043329066860560) (lf 31338833158153) (lf 31338833158153)) (node (lf 15638143175) (lf 9298122879135705120814) (lf 15638143175) (lf 15638143175)) (node (lf 15638241449) (lf 1107994370387132486) (lf 15638241449) (lf 15638241449))) (node (node (lf 918828891648401540) (lf 783715955561054232) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4362461229) (lf 9297933715856727310360) (lf 4362461229) (lf 4362461229)) (node (lf 64327135043605) (lf 828747552714588168) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 101164465455116) (lf 8389566549) (lf 8389566549))) (node (node (lf 954846693886673028) (lf 918841537910636588) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416508055) (lf 7084360459103108497438) (lf 12416508055) (lf 12416508055)) (node (lf 15101272217) (lf 1130494775867523092) (lf 15101272217) (lf 15101272217)) (node (lf 141304157438144) (lf 17181098006) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1288081172555022350) (lf 1135019267223158860) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 499757) (lf 8265105207707556298792) (lf 499757) (lf 499757)) (node (lf 17248821471) (lf 1044925283906158628) (lf 17248821471) (lf 17248821471)) (node (lf 3391797) (lf 8560118002699601379364) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 8560181064089500958776) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1135024764781297750) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564847) (lf 7896071249239915102252) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 1107976778201088038) (lf 1990819) (lf 1990819))) (node (node (lf 11342520455) (lf 3441023) (lf 11342520455) (lf 11342520455)) (node (lf 1044936279962452104) (lf 7896071233846752313360) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 51132458639373) (lf 9298122882434240004148) (lf 51132458639373) (lf 51132458639373)) (node (lf 130307900154029) (lf 1130538761970434152) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 711647915559436422) (lf 878297595452440606) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466419) (lf 8265006119719660945432) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 10403020812) (lf 48934106488855) (lf 48934106488855)) (node (lf 974935) (lf 9003056020057410568204) (lf 974935) (lf 974935))) (node (node (lf 14429659287) (lf 1008901984982138926) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 1008893184392675358) (lf 3825639465) (lf 3825639465)) (node (lf 1728667) (lf 1130493676490096662) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 108863999754296) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 9003083065844430651448) (lf 2483200005)) (node (lf 10846892702916925472774) (lf 6198817656675055681552) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 614467) (lf 9298122878036193493036) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 140749837656120) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 810737552788455440) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 6198817661073102192664) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197523471) (lf 9298167925027583557696) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449731119) (lf 78074452492296) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 878296496611885096) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 9298167903037351002136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 1098963530625744908) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862825528) (lf 82473304375316) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 48929945329673) (lf 1008913530995081268) (lf 48929945329673) (lf 48929945329673)) (node (lf 864792845361676440) (lf 7084333443002902364200) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101305037) (lf 16845832248) (lf 15101305037) (lf 15101305037)) (node (lf 3424537) (lf 134153707094086) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 1153052360986968152) (lf 1543577607)) (node (lf 2751782949) (lf 756683907470262288) (lf 2751782949) (lf 2751782949)) (node (lf 47834057990151) (lf 7822338317239982850094) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 140750642962500) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743115) (lf 1008913528579162128) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049777679) (lf 756688305516773400) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 9298167936022699835476) (lf 16309199059) (lf 16309199059)) (node (lf 13651122103080490516530) (lf 9002758780282980319240) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 5704425477) (lf 1134999476013858856) (lf 5704425477) (lf 5704425477)) (node (lf 6936804533563976614036) (lf 7822194193255813709854) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385241) (lf 1062934733740933134) (lf 5973385241) (lf 5973385241)) (node (lf 139104664527037) (lf 1153049057888632852) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7969822186296669536392) (lf 1135012667535654947) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1400987) (lf 7896071247040891846696) (lf 1400987) (lf 1400987)) (node (lf 778271) (lf 16846340214) (lf 778271) (lf 778271)) (node (lf 3309861) (lf 17181802604) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (node (lf 7046897705) (lf 7527055287578597376016) (lf 7046897705) (lf 7046897705)) (node (lf 1613961) (lf 7822284277342989189172) (lf 1613961) (lf 1613961)) (node (lf 16040960235) (lf 1044953871208480856) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863553039) (lf 864780748853870616) (lf 43433863553039) (lf 43433863553039)) (node (lf 3154452497) (lf 783709903281045528) (lf 3154452497) (lf 3154452497)) (node (lf 117112149942421) (lf 1130512367248523272) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 129751768203276) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087250813060) (lf 954870334929666092) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16577355943) (lf 7896017198347805163550) (lf 16577355943) (lf 16577355943)) (node (lf 761931) (lf 1130511268542185492) (lf 761931) (lf 761931)) (node (lf 3162371) (lf 91270471270436) (lf 3162371) (lf 3162371))) (node (node (lf 855771350710796430) (lf 116561319460942) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 7084333445201925619756) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 1107975678689460260) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391803) (lf 8560262117887677497380) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597579) (lf 3391821) (lf 9076689898154307928120) (lf 1597579)) (node (lf 95119098552453) (lf 5829855753602429288464) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 7822338316140471222316) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 882806692436803640) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268778629) (lf 98966985793588) (lf 10268778629) (lf 10268778629)) (node (lf 15772000427) (lf 7822338300747308433424) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153036) (lf 7896125303430559924288) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127393965) (lf 1130537662727225452) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206178758790) (lf 918821190502998046) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148170899) (lf 7896125281440327368728) (lf 12148170899) (lf 12148170899)) (node (lf 65426781003799) (lf 828747552983023628) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805928259798) (lf 91268994875406) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10671546503) (lf 1135014320159031342) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 8265105202209998159902) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 1130511268676403222) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 130854232637496) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 8560262136579375169606) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 7084261372214724771856) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663171) (lf 810743595673223214) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 972885282054144068) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 864770297789153296) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 7084261376612771282968) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920488879339913230) (lf 1135019264605536332) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 131407344877742) (lf 91268592222216) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161191059) (lf 810740295393411107) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 7084306415907579953182) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 140747891376140) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 127553281785876) (lf 2072827) (lf 2072827))) (node (node (lf 10330573028832560988168) (lf 918839882200670272) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564861) (lf 7895990182247599030312) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 16845946950) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 129756868477016) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 9003083094431732973676) (lf 2617368583)) (node (lf 3825541159) (lf 9297915697060171284496) (lf 3825541159) (lf 3825541159)) (node (lf 15503909063) (lf 954858784151945262) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 1044943975603830854) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787525) (lf 734173610880778264) (lf 112709673787525) (lf 112709673787525)) (node (lf 131404458746023) (lf 6420241640352802766872) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309182611) (lf 698139315229851656) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 8781713103371979554824) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190675) (lf 878297596391964716) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 6641611579735509680158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384981) (lf 1107970730014720014) (lf 14564384981) (lf 14564384981)) (node (lf 9335178535360133824700) (lf 101165136543766) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269907) (lf 112155421147203) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 7896125290236420390952) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1130494776941264932) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 17181868148) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 8264925050528321617936) (lf 92919941079177) (lf 92919941079177)) (node (lf 1777801) (lf 918833285265195060) (lf 1777801) (lf 1777801)) (node (lf 15772246187) (lf 1130534362850115672) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789794823) (lf 954852741401444376) (lf 43432789794823) (lf 43432789794823)) (node (lf 385041) (lf 9297942723055982067736) (lf 385041) (lf 385041)) (node (lf 134704738771093) (lf 1130531058946473992) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461493) (lf 17181016076) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 17044108140551) (lf 1135001675037114412) (lf 17044108140551) (lf 17044108140551)) (node (lf 16577257623) (lf 864777995108745246) (lf 16577257623) (lf 16577257623)) (node (lf 1558297154291384394) (lf 1130522263658627092) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3227907) (lf 129753378816036) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140077751713934) (lf 123151745400899) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 8264925065921484406828) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 1130504672680280102) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 1153055656032239652) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 1106053) (lf 3195205) (lf 8560262118987189125158) (lf 1106053)) (node (lf 417827) (lf 963886874261880899) (lf 417827) (lf 417827)) (node (lf 532543) (lf 7822230229749414133804) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 972868789379727398) (lf 1990887) (lf 1990887))) (node (node (lf 9740061028098481635332) (lf 3441021) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 7822230214356251344912) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302231115) (lf 954862082686828596) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 1062977065811017832) (lf 7315693645) (lf 7315693645))) (node (node (lf 96216999387275) (lf 1008913529116033048) (lf 96216999387275) (lf 96216999387275)) (node (lf 532525) (lf 7896017195049270280216) (lf 532525) (lf 532525)) (node (lf 9003002018649834406036) (lf 1107970729612066824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513849524) (lf 8560117989505461846028) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 87421443301523) (lf 878307492130979886) (lf 87421443301523) (lf 87421443301523)) (node (lf 1107989974287171734) (lf 918821190637289502) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810587) (lf 1098963531162615828) (lf 1810587) (lf 1810587)) (node (lf 3416479) (lf 118758396592166) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 3408207) (lf 8707908139066776682552) (lf 872488965)) (node (lf 125905692565637) (lf 7084234350616960499728) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620231151800) (lf 963864884029276204) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 1130531062167699512) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342651529) (lf 756694357259911184) (lf 11342651529) (lf 11342651529)) (node (lf 1417261) (lf 1008885487811280912) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 1008911876090347584) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 140753461534830) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1140957193) (lf 954870333990141982) (lf 1140957193) (lf 1140957193)) (node (lf 31339638579221) (lf 1008889885857792024) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215052822) (lf 972862741059141644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986815033) (lf 130851414065166) (lf 7986815033) (lf 7986815033))) (node (node (lf 1253401) (lf 954862087988478004) (lf 1253401) (lf 1253401)) (node (lf 12953526441) (lf 7084324435803647606824) (lf 12953526441) (lf 12953526441)) (node (lf 6241820749) (lf 1098963531296833558) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 130855037943876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3473755) (lf 9003056051943247773766) (lf 13221601413)) (node (lf 15503532199) (lf 8264852992934283558928) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910645915652) (lf 7527136368864564609070) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927751) (lf 1130533261996294212) (lf 7449927751) (lf 7449927751))) (node (node (lf 3020038157) (lf 79170072240144) (lf 3020038157) (lf 3020038157)) (node (lf 8707709974640019669132) (lf 8264852997332330070040) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15034056848) (lf 963886874261880910) (lf 15034056848) (lf 15034056848)) (node (lf 7449976937) (lf 130851011411976) (lf 7449976937) (lf 7449976937))) (node (node (lf 1677893651) (lf 918826693899681832) (lf 1677893651) (lf 1677893651)) (node (lf 134702859493557) (lf 8264898036627138740254) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973401685) (lf 738675560569667598) (lf 5973401685) (lf 5973401685)) (node (lf 1711436585662906428) (lf 17181081620) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 119309428007063) (lf 954868685058244672) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564851) (lf 7822230227550390878248) (lf 1564851) (lf 1564851)) (node (lf 794719) (lf 15838961772) (lf 794719) (lf 794719)) (node (lf 3440927) (lf 130857453863016) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (node (lf 3825541157) (lf 774698305979777040) (lf 3825541157) (lf 3825541157)) (node (lf 1777863) (lf 8265096203806836424750) (lf 1777863) (lf 1777863)) (node (lf 860263) (lf 1130534361642156102) (lf 860263) (lf 860263))) (node (node (lf 7527046280383705464964) (lf 774708756306296856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176664260750) (lf 7822194189957278826520) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 46734814781461) (lf 1130493675550572552) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566579) (lf 8707529812508821061644) (lf 8389566579) (lf 8389566579))) (node (node (lf 117110136316053) (lf 864785697394393132) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819308711) (lf 7895990176750040891422) (lf 12819308711) (lf 12819308711)) (node (lf 15101272277) (lf 16845537300) (lf 15101272277) (lf 15101272277)) (node (lf 141304224555201) (lf 130851950936086) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 156136825651212) (lf 1008918477656555596) (lf 156136825651212) (lf 156136825651212)) (node (lf 4094074925) (lf 7896161319033439420456) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818520) (lf 1130512369127571492) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244337) (lf 9002758795676143108132) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1153055656166457382) (lf 1597573)) (node (lf 1466531) (lf 1135023665269669972) (lf 1466531) (lf 1466531)) (node (lf 1581247) (lf 7527136367765052981292) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 1062940781927301158) (lf 1925315) (lf 1925315))) (node (node (lf 9731907719) (lf 3359103) (lf 9731907719) (lf 9731907719)) (node (lf 1044936279962468516) (lf 7527136352371890192400) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1053954476615417994) (lf 8265096207105371308084) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 1099005862830047336) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938911371) (lf 774708756708950046) (lf 96217938911371) (lf 96217938911371)) (node (lf 335889) (lf 864774696573861912) (lf 335889) (lf 335889)) (node (lf 1761367) (lf 698136016963354636) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 8707836057283482812428) (lf 2023543) (lf 2023543))) (node (node (lf 10671562903) (lf 107214061289518) (lf 10671562903) (lf 10671562903)) (node (lf 35737953542169) (lf 9298077834343338311710) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 10403102742) (lf 1826971) (lf 1826971)) (node (lf 3547567) (lf 134151559610406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 8781713129760258621496) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 7895891089861657165840) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 8265096202707324796972) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 1098979474550980664) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 878296495001272336) (lf 9597722763) (lf 9597722763)) (node (lf 7315234853) (lf 8265105194513416765456) (lf 7315234853) (lf 7315234853)) (node (lf 43435743043599) (lf 9298113881832055013440) (lf 43435743043599) (lf 43435743043599)) (node (lf 909415) (lf 140753998405750) (lf 909415) (lf 909415))) (node (node (lf 9731956873) (lf 1134993975838007326) (lf 9731956873) (lf 9731956873)) (node (lf 64325255864341) (lf 9298113859841822457880) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415255) (lf 1130533258238197772) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852466233) (lf 1153012773601722382) (lf 7852466233) (lf 7852466233))) (node (node (lf 31337759301641) (lf 1008905279020367907) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703129) (lf 8264916056523206393896) (lf 106115288703129) (lf 106115288703129)) (node (lf 761933) (lf 11141341222) (lf 761933) (lf 761933)) (node (lf 3277079) (lf 127556637229126) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 9076843038133824847960) (lf 7231862348606289805445)) (node (lf 15503515783) (lf 6641584550441164013584) (lf 15503515783) (lf 15503515783)) (node (lf 117111747289221) (lf 8265006131814288850990) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 1130537660042870852) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167489029) (lf 963877532305375248) (lf 5167489029) (lf 5167489029)) (node (lf 3154436111) (lf 6641584554839210524696) (lf 3154436111) (lf 3154436111)) (node (lf 5704933395) (lf 1135030259721961550) (lf 5704933395) (lf 5704933395)) (node (lf 202317522370664) (lf 8707601867903835865096) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 5704458261) (lf 1008898681950502947) (lf 5704458261) (lf 5704458261)) (node (lf 134702859460773) (lf 7084324430306089467934) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973401625) (lf 891797947900542990) (lf 5973401625) (lf 5973401625)) (node (lf 141304224719037) (lf 8781478922788425629716) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 828746454143238280) (lf 1008911880586788928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466539) (lf 7527136365566029725736) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 16375832692) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 130857722298476) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 9297933711458680799248) (lf 57728185999397) (lf 57728185999397)) (node (lf 15637995657) (lf 9298167915131978907694) (lf 15637995657) (lf 15637995657)) (node (lf 128108541542568) (lf 1130538759688732742) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1171471) (lf 878297595049787416) (lf 1171471) (lf 1171471)) (node (lf 3154485265) (lf 6641611576436974796824) (lf 3154485265) (lf 3154485265)) (node (lf 102762089264516544363790356) (lf 1130504670667014152) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566517) (lf 107761535320076) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087250813074) (lf 94568939372588) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16577405095) (lf 7527082316872943042590) (lf 16577405095) (lf 16577405095)) (node (lf 1008925627905638552) (lf 828747553519894548) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304157438144) (lf 7305739397988488773654) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1288081174635470870) (lf 1135019264605519939) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8389107757) (lf 9298122875837170237480) (lf 8389107757) (lf 8389107757)) (node (lf 15101305049) (lf 1062939682415673380) (lf 15101305049) (lf 15101305049)) (node (lf 3424565) (lf 8707691955289546227748) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 8707755016679445807160) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 1135024766928781398) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564831) (lf 8265006130714777223212) (lf 1564831) (lf 1564831)) (node (lf 8929278100447367282850) (lf 1130538757541249062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432581) (lf 3473791) (lf 84122371432581) (lf 84122371432581)) (node (lf 90068884478223274941366282) (lf 8265006115321614434320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 9298167918430513791028) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 140754334580840) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 783705509597364358) (lf 810737553727979550) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7717953587) (lf 9298023787849274884120) (lf 7717953587) (lf 7717953587)) (node (lf 65426915254295) (lf 16845471756) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986798679) (lf 1153051256375050252) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671546515) (lf 1008901980485607470) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 7896161313535881281566) (lf 3825639449) (lf 3825639449)) (node (lf 2056395) (lf 747682760361295894) (lf 2056395) (lf 2056395)) (node (lf 3227913) (lf 118759604551736) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 1153052358839484472) (lf 4630683653)) (node (lf 10847144907794660253730) (lf 6346391609265000529936) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 680003) (lf 9298167914032467279916) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 140754334187576) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 878300893047848976) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 6346391613663047041048) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879339946054) (lf 954875276826361932) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449927759) (lf 81372987424776) (lf 7449927759) (lf 7449927759))) (node (node (lf 3422740499) (lf 783718697226534947) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337364) (lf 6346436652957855711262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 1130537656284774412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338862694456) (lf 90169885884436) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48932092846101) (lf 1135006073083625524) (lf 48932092846101) (lf 48932092846101)) (node (lf 516157) (lf 7527055300772736909352) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 13154607172) (lf 16980386013) (lf 16980386013)) (node (lf 3375389) (lf 135253218738246) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 9076897081329353392216) (lf 2617319431)) (node (lf 31338833174565) (lf 7822176171160722800656) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027664488512300269574) (lf 7896125293534955274286) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257831) (lf 140754334285892) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787531) (lf 1134996725959720976) (lf 112709673787531) (lf 112709673787531)) (node (lf 96218744414351) (lf 7895963151853741735960) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 9298167937122211463254) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 1153012773199069192) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704687637) (lf 1135014319756378152) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424759972) (lf 7895981169550786134046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288921) (lf 1071941932995690510) (lf 6510288921) (lf 6510288921)) (node (lf 9445872513900345131196) (lf 1153051256911921172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 972878684850667656) (lf 1135012670153392192) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056363) (lf 8265006128515753967656) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 2097307) (lf 15101321431) (lf 15101321431)) (node (lf 3326245) (lf 135255903092846) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 7046766601) (lf 783705505234534416) (lf 7046766601) (lf 7046766601)) (node (lf 15638143173) (lf 7896071253637961613364) (lf 15638143173) (lf 15638143173)) (node (lf 15906726091) (lf 1130531064315183192) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603750411) (lf 878307490654584856) (lf 25840603750411) (lf 25840603750411)) (node (lf 385065) (lf 7822203197156533583896) (lf 385065) (lf 385065)) (node (lf 134704470319253) (lf 972862740790706184) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 130851279847436) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 963864889196724268) (lf 1237015) (lf 1237015)) (node (lf 16577355927) (lf 8264952079822667284510) (lf 16577355927) (lf 16577355927)) (node (lf 778323) (lf 891797948303196180) (lf 778323) (lf 778323)) (node (lf 3187075) (lf 101166076067876) (lf 3187075) (lf 3187075))) (node (node (lf 999886538786652302) (lf 117653516173379) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980123837) (lf 7527055302971760164908) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 1130538757407031332) (lf 843877) (lf 843877)) (node (lf 3506491) (lf 8707836070477622345764) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335443) (lf 3457357) (lf 8560262128882793775160) (lf 1335443)) (node (lf 125905692598437) (lf 6198790635077291409424) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197744825) (lf 7896125292435443646508) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258149) (lf 891813891691561016) (lf 7047258149) (lf 7047258149))) (node (node (lf 11342520453) (lf 112163272884259) (lf 11342520453) (lf 11342520453)) (node (lf 11745452171) (lf 8265060158517142978576) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 8265060184905422045248) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 1099009161364930670) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1187857) (lf 918841536971112478) (lf 1187857) (lf 1187857)) (node (lf 16308936883) (lf 8265060162915189489688) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 882790748511567884) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913385) (lf 101164599672846) (lf 7986913385) (lf 7986913385))) (node (node (lf 118208171532423) (lf 864790095440904244) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825541145) (lf 9298122870339612098590) (lf 3825541145) (lf 3825541145)) (node (lf 6510321749) (lf 891797948437413910) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 134152767569976) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3211609) (lf 8707836089169320017990) (lf 11074084997)) (node (lf 11745435815) (lf 7526983229984559317008) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 7822230230848925761582) (lf 1728707) (lf 1728707)) (node (lf 9003074085041038983332) (lf 1130522266879852612) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1140957195) (lf 878307490117713936) (lf 1140957195) (lf 1140957195)) (node (lf 846771849111306380) (lf 7526983234382605828120) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843405) (lf 9298113888429124780108) (lf 1843405) (lf 1843405)) (node (lf 131407344877742) (lf 101164197019656) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013723795) (lf 810740302842593320) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 7527028273677414498334) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061472918) (lf 698139315632504846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056435) (lf 129752305074196) (lf 2056435) (lf 2056435))) (node (node (lf 10330573028832560971784) (lf 918841539252813888) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548467) (lf 8264925063722461151272) (lf 1548467) (lf 1548467)) (node (lf 1135030266232471756) (lf 14496784472) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3490077) (lf 130856380121176) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3309923) (lf 1153052362329145452) (lf 4764852231)) (node (lf 2751782921) (lf 6420241635954756255760) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575395639430) (lf 963865983540903982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 1130531063107223622) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552868493) (lf 711652308504789016) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384938639) (lf 6641602569237720039448) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 698140414741495816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 1153052355618258952) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235091) (lf 810742494416699427) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 7084333437505344225310) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441764505) (lf 140747891392526) (lf 119311441764505) (lf 119311441764505)) (node (lf 210014640652382) (lf 108861718052886) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1269899) (lf 112163272900684) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 8265060171711282511912) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348696) (lf 828752501791981604) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260711) (lf 17181884534) (lf 3260711) (lf 3260711)))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402149) (lf 9297942718657935556624) (lf 128104447402149) (lf 128104447402149)) (node (lf 1908873) (lf 7822338320538517733428) (lf 1908873) (lf 1908873)) (node (lf 9224444023324234301610) (lf 1098997066737025112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43433863667727) (lf 954870333587488792) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362444841) (lf 7084360455804573614104) (lf 4362444841) (lf 4362444841)) (node (lf 121510330671253) (lf 1062934733338279944) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 6789140486433576091660) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47830836387863) (lf 1135014320024813612) (lf 47830836387863) (lf 47830836387863)) (node (lf 855785096216887446) (lf 7822284265248361283614) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1827037) (lf 1044920335634071572) (lf 1827037) (lf 1827037)) (node (lf 3260675) (lf 134151425392676) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 123158389325902) (lf 1335331) (lf 1335331)) (node (lf 1135012671898681516) (lf 9297942734051098345516) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990885) (lf 882796796832153638) (lf 1990885) (lf 1990885)) (node (lf 3506497) (lf 7305739406784581795878) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1138821) (lf 3227973) (lf 1153049059096592422) (lf 1138821)) (node (lf 1351843) (lf 963886881576763476) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 7896017206044386557996) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 1130522264866586662) (lf 1892547) (lf 1892547))) (node (node (lf 9740061028098951421958) (lf 3473789) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 128105521160357) (lf 7896017190651223769104) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 963869282075787316) (lf 15772262603) (lf 15772262603)) (node (lf 8389501005) (lf 1130533264412213352) (lf 8389501005) (lf 8389501005))) (node (node (lf 87420906365063) (lf 1134996726496591896) (lf 87420906365063) (lf 87420906365063)) (node (lf 368657) (lf 8264952076524132401176) (lf 368657) (lf 368657)) (node (lf 9002984002601856041108) (lf 1130538755527983112) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1103514964915290292) (lf 8707691942095406694412) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10268893331) (lf 918829992434565166) (lf 10268893331) (lf 10268893331)) (node (lf 1107989973884518550) (lf 7822338308443889827870) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1827027) (lf 1130537656821645332) (lf 1827027) (lf 1827027)) (node (lf 3449251) (lf 127554489745446) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 8781695115361749106744) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 7526956208386795044880) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441922748) (lf 1008900880974069804) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 1130533261190987832) (lf 7852564517) (lf 7852564517))) (node (node (lf 6198790635083801870468) (lf 878294295977984016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3020251149) (lf 1134986279256702992) (lf 3020251149) (lf 3020251149)) (node (lf 130305886822541) (lf 1135012667535769664) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413527748780) (lf 140754334629998) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1224988445433233416) (lf 1008893184392585246) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864371) (lf 1134990677303214104) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038389123694614) (lf 1044920335097200652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986683961) (lf 134149948997646) (lf 7986683961) (lf 7986683961))) (node (node (lf 13745439023113) (lf 954870335466537012) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 7527046293573482151976) (lf 12953526425) (lf 12953526425)) (node (lf 8389369941) (lf 1130537656955863062) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 135253084520516) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3490139) (lf 8781713137456840015942) (lf 11074183301)) (node (lf 127004935774343) (lf 9297870661063897497616) (lf 127004935774343) (lf 127004935774343)) (node (lf 97926681115943859833552900) (lf 864786791201767470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 1071964473856475204) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167521805) (lf 107212048023568) (lf 5167521805) (lf 5167521805)) (node (lf 1062952877763625100) (lf 9297870665461944008728) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 1135023662652096590) (lf 1728595) (lf 1728595)) (node (lf 909421) (lf 134149546344456) (lf 909421) (lf 909421))) (node (node (lf 3556941843) (lf 918841537642201128) (lf 3556941843) (lf 3556941843)) (node (lf 101716973625493) (lf 9297915704756752678942) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603545) (lf 747682759824424974) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711436585126035516) (lf 8560027921910960783380) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 101715094446217) (lf 954870336271843392) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564843) (lf 7896017203845363302440) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 16846258284) (lf 6510338079) (lf 6510338079)) (node (lf 3473695) (lf 134155988795496) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 2751766537) (lf 7822194185559232315408) (lf 2751766537) (lf 2751766537)) (node (lf 1908935) (lf 9298113871936450363438) (lf 1908935) (lf 1908935)) (node (lf 860201) (lf 1098987171132375110) (lf 860201) (lf 860201))) (node (node (lf 918828891648401546) (lf 878296495538143256) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1071961176664227982) (lf 7895981166252251250712) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610181) (lf 747682759421771784) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679221) (lf 90169349013516) (lf 7852679221) (lf 7852679221))) (node (node (lf 117110136283269) (lf 878307491996762156) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819308695) (lf 8264925058224903012382) (lf 12819308695) (lf 12819308695)) (node (lf 123709622493337) (lf 738675560972320788) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249042656) (lf 134150485868566) (lf 17249042656) (lf 17249042656))) (node (node (lf 1279072875734794252) (lf 1008918473160097859) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 499765) (lf 8265096200508301541416) (lf 499765) (lf 499765)) (node (lf 193520556802136) (lf 972867689868099620) (lf 193520556802136) (lf 193520556802136)) (node (lf 3195187) (lf 1153012775078117412) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 7305793459875714990136) (lf 1138823)) (node (lf 1351717) (lf 1008923970718318659) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 864785691690139692) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 1071947981182058534) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325703) (lf 3383707) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044928033423917192) (lf 864770298527350800) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679437) (lf 9298113875234985246772) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 1130537662458789992) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911367) (lf 878296495940796446) (lf 96217938911367) (lf 96217938911367)) (node (lf 532497) (lf 7822284261949826400280) (lf 532497) (lf 532497)) (node (lf 48934106587207) (lf 698139315498287116) (lf 48934106587207) (lf 48934106587207)) (node (lf 974963) (lf 9002983962463372509196) (lf 974963) (lf 974963))) (node (node (lf 118208171548823) (lf 954870335063883822) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543157) (lf 954849988058923038) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 16845553686) (lf 1728715) (lf 1728715)) (node (lf 3383707) (lf 135251071254566) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 9003074058645175894072) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 8264825971336519286800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 9298113870836938735660) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1130537659237564472) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 783715955024183312) (lf 11476770955) (lf 11476770955)) (node (lf 7315234829) (lf 9298122862643030704144) (lf 7315234829) (lf 7315234829)) (node (lf 61028197556239) (lf 8265105220901695832128) (lf 61028197556239) (lf 61028197556239)) (node (lf 909391) (lf 140754334695542) (lf 909391) (lf 909391))) (node (node (lf 9731940489) (lf 1135014319085289502) (lf 9731940489) (lf 9731940489)) (node (lf 64324987297813) (lf 8265105198911463276568) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 1071941932861472780) (lf 135804116164807) (lf 135804116164807)) (node (lf 7047159865) (lf 1153040261392826382) (lf 7047159865) (lf 7047159865))) (node (node (lf 48929945346057) (lf 1008905283517022260) (lf 48929945346057) (lf 48929945346057)) (node (lf 101716973658265) (lf 9297933724652820332584) (lf 101716973658265) (lf 101716973658265)) (node (lf 1024093) (lf 16845684774) (lf 1024093) (lf 1024093)) (node (lf 3375385) (lf 129755660517446) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3408225) (lf 8781713147352444665944) (lf 1105927)) (node (lf 8486285992611741450374) (lf 7084306408210998558736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 9298023799943902789678) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 1107993270875504708) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167751181) (lf 1008885487810928656) (lf 5167751181) (lf 5167751181)) (node (lf 7449468967) (lf 7084306412609045069848) (lf 7449468967) (lf 7449468967)) (node (lf 102158438002440724053245970) (lf 8265105231896812109908) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986913395) (lf 9002749773083725561864) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801155093) (lf 1008898681950724136) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702859460757) (lf 7527046288075924013086) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288981) (lf 972862741193359374) (lf 6510288981) (lf 6510288981)) (node (lf 141304224653533) (lf 9002839851673342902292) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 972861642219094152) (lf 1008911876090257472) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466523) (lf 864783492666884136) (lf 1466523) (lf 1466523)) (node (lf 778319) (lf 16846323828) (lf 778319) (lf 778319)) (node (lf 3195173) (lf 134156257230956) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 6641611572038928285712) (lf 57727112224777) (lf 57727112224777)) (node (lf 1777861) (lf 7527136372163099492404) (lf 1777861) (lf 1777861)) (node (lf 7449976939) (lf 140750777180230) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603766799) (lf 810737553325326360) (lf 25840603766799) (lf 25840603766799)) (node (lf 385069) (lf 7084333434206809341976) (lf 385069) (lf 385069)) (node (lf 102762974726248130400632852) (lf 882790748243132424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852564533) (lf 118756651761676) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230218758660702340) (lf 107213927071788) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16577405079) (lf 810734799580200990) (lf 16577405079) (lf 16577405079)) (node (lf 778333) (lf 1130504671472320532) (lf 778333) (lf 778333)) (node (lf 17248813248) (lf 8560181045397803286550) (lf 17248813248) (lf 17248813248))) (node (node (lf 1288081174635470862) (lf 1135019269370642508) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1024061) (lf 9298167911833444024360) (lf 1024061) (lf 1024061)) (node (lf 17248821469) (lf 1071946881670430756) (lf 17248821469) (lf 17248821469)) (node (lf 3522869) (lf 7969885242734605287460) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 8781541992974418231352) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 1135030259721961539) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 9298023798844391161900) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 140748629696550) (lf 1876069) (lf 1876069))) (node (node (lf 9731907717) (lf 3506559) (lf 9731907717) (lf 9731907717)) (node (lf 11745468587) (lf 9298023783451228373008) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601153092) (lf 918839882334961728) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127590573) (lf 1071986464089030764) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783713206245908618) (lf 864780749256523806) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11289920812058490978322) (lf 918817892102406168) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 65426781003847) (lf 738675560435449868) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880279) (lf 81373390077966) (lf 16577880279) (lf 16577880279))) (node (node (lf 118208171532435) (lf 1008913530592428078) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953443865) (lf 8265096195010743402526) (lf 35737953443865) (lf 35737953443865)) (node (lf 1663131) (lf 1130494776001740822) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 127555697705016) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 9076897063737167347768) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 6420178585559972954128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 7084360467899201519662) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 891820488761327684) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 864770297587589136) (lf 13624500363) (lf 13624500363)) (node (lf 130304812884133) (lf 6420178589958019465240) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322848423038629232654) (lf 963882476215320652) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449731119) (lf 82472499068936) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 783718705078321192) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 6420223629252828135454) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8191327264458147414166) (lf 1107970729880502284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693418338057388088) (lf 101165002326036) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48932092846089) (lf 1135014320561684532) (lf 48932092846089) (lf 48932092846089)) (node (lf 516147) (lf 783718699374067752) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 16845930564) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 17181491270) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 1153056759033544792) (lf 4764803079)) (node (lf 22542605918217) (lf 7895963147455695224848) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736546106338197510) (lf 8265060175009817395246) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577847527) (lf 972886381565771846) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 1134986279256612880) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384971431) (lf 8264898033328603856920) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 698134917183275016) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 8707691939896383438856) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801122309) (lf 783720896249823267) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857885867424759956) (lf 8264916051025648255006) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210438565912) (lf 1130534357884059662) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9445872513900345000124) (lf 1153055654958497812) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 972878684850651272) (lf 1135012667535679552) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056347) (lf 9298023796645367906344) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 2097403) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 17181818990) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 7822203192758487072784) (lf 57728185999369) (lf 57728185999369)) (node (lf 15637979273) (lf 8265006135112823734324) (lf 15637979273) (lf 15637979273)) (node (lf 15906726059) (lf 1130533263338471512) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789794827) (lf 918841536568459288) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362461201) (lf 7895990173451506008088) (lf 4362461201) (lf 4362461201)) (node (lf 134704738771141) (lf 1130522262853320712) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576181) (lf 134149814779916) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 17044108140563) (lf 1008900885470511148) (lf 17044108140563) (lf 17044108140563)) (node (lf 16577454247) (lf 9297969747952281223198) (lf 16577454247) (lf 16577454247)) (node (lf 778315) (lf 1130512368053829652) (lf 778315) (lf 778315)) (node (lf 3195139) (lf 118758262374436) (lf 3195139) (lf 3195139))) (node (node (lf 999903581552459926) (lf 117660831105102) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058221) (lf 7822203208151649861676) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 140748495478820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 8707908128071660404772) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597587) (lf 3490125) (lf 8707836081472738623544) (lf 1597587)) (node (lf 99517145063557) (lf 6346364587667236257808) (lf 99517145063557) (lf 99517145063557)) (node (lf 141300197728441) (lf 8265060173910305767468) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 1130512370469748792) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001391241) (lf 878285499884830736) (lf 92919001391241) (lf 92919001391241)) (node (lf 15772016811) (lf 9298077826646756917264) (lf 15772016811) (lf 15772016811)) (node (lf 15906480325) (lf 9298077853035035983936) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930598572) (lf 1130537662861443182) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9346855575561) (lf 86866653634590) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466515) (lf 9298077831044803428376) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 1130511268005314572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913369) (lf 118756785979406) (lf 7986913369) (lf 7986913369))) (node (node (lf 14429708439) (lf 878307492533633076) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 9298167906335885885470) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 1044920335768289302) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 135252279214136) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 8781623065464292442182) (lf 13221568645)) (node (lf 96218610196615) (lf 711647911196475408) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 7896017207143898185774) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1044942876092203076) (lf 1892455) (lf 1892455))) (node (node (lf 3020005387) (lf 918813493921341456) (lf 3020005387) (lf 3020005387)) (node (lf 1062952877763674276) (lf 711652309242986520) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679505) (lf 8265105227498765598796) (lf 1679505) (lf 1679505)) (node (lf 16040935598) (lf 118756383326216) (lf 16040935598) (lf 16040935598))) (node (node (lf 14161207443) (lf 810740296400142376) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 756691604051656734) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798001593970114710) (lf 698140415144149006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 130851816718356) (lf 2056427) (lf 2056427))) (node (node (lf 84122774184073) (lf 105558351282211) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 9297942731852075089960) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 16846094424) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 134154915053656) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3342691) (lf 2617434119) (lf 2617434119)) (node (lf 7046766631) (lf 6641602564839673528336) (lf 7046766631) (lf 7046766631)) (node (lf 1630405) (lf 1008901980485697582) (lf 1630405) (lf 1630405)) (node (lf 16577781927) (lf 1062958374113345606) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835717) (lf 878288798956634136) (lf 112711552835717) (lf 112711552835717)) (node (lf 855780147877691534) (lf 7084324427007554584600) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 10402988040) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 78074720927756) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283283) (lf 810742501865848876) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416606375) (lf 7527055295275178770462) (lf 12416606375) (lf 12416606375)) (node (lf 15101272279) (lf 698140415546802196) (lf 15101272279) (lf 15101272279)) (node (lf 210014640521278) (lf 118757322850326) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 156134677839884) (lf 954875284275494988) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362575917) (lf 9298077839840896450600) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 1130504672546062372) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309863) (lf 6789149506826970382372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79790579942186610048679940) (lf 3375485) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 7084360451406527102992) (lf 101716168335497) (lf 101716168335497)) (node (lf 15638143113) (lf 7896125296833490157620) (lf 15638143113) (lf 15638143113)) (node (lf 1941613) (lf 1130537661385048152) (lf 1941613) (lf 1941613))) (node (node (lf 81604190059559036492267526) (lf 963853888912908312) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3020234769) (lf 7527082313574408159256) (lf 3020234769) (lf 3020234769)) (node (lf 134704470204565) (lf 1071941932593037320) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 7969732107153134878732) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47830433718279) (lf 810743601377476654) (lf 47830433718279) (lf 47830433718279)) (node (lf 1107989974287270054) (lf 7896071241543333707806) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1810643) (lf 1130531059751780372) (lf 1810643) (lf 1810643)) (node (lf 3293443) (lf 135250937036836) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 138549404860494) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 7084360466799689891884) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1130511269750145062) (lf 1876163) (lf 1876163)) (node (lf 3522881) (lf 8560118003799113007142) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p37420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5431b8614a39b13a422251cb8c92147422c4797810a0e16425879687070e0c1e28384a38f08048e347db8fb61e8643687a0a39300140d151c78c86017c11c47dd83021f741aec8610f590d661ae83bd06b147163af91c3a0e207b28e0c18f0bb214e28dfd1bf18f20fb45ff51bf87c60f741ef8c0aa37b46f479b81b31f2946f60d881b71e7146ee8dd91bd1ef209ac7cb51bd84de09dc7ba51bb9d823af41368eb8a3733f6c7c0832f1e8946de1038043044d1c2e1ce839915f91c1609b81688d4f1c2c2fe87048d471a9c2fd86a2a36b11ec2f951b38dda1bc465651b18c7608ba8d7c37b06de0a328d6c4f30b3146ae33986baa35302b407051a78daa1c0a8d2c6d50c6e1c0a784c36906c60f62782c41306f93c0e09b81a285633c2478182b11e093c4e2fc85fb0d753c3e40d888310493c2e19f81689e133c24787872b1e153c26397872d1e250ac63948f08842707fc01782b10425468e056811081cb02b407251a18e761daa8cfc69b0ecd46762079118a3370f1c15f5199857e0b1c14c80e2a32f1c6c1bd8536a32b0dbc29b5193815a038a8c8c1dd01c5463e056811286770cec0b4518d84160a64010517180ae45c28c5d069076205a28c4c40f0841415616486bca06f193422bc43108ad408e81b872b0e52408a81bd0370e5e41528c3c6590d714616218806308b1460e18c83d8a30307140d1501d8e421c7c80e517f87820f4c15e517d8412196c30a517b80aa015c8015179a11e1e4213fc27f0cb601a4127517785921afa8bad17515161bac54251758dda1bc4555517381061f3e3e7916b90fa1e4a3f2c86d0fc91f5e3eb916b010545c6218845722df020c8b6c80f22d721ec3c8488d911a223c41651698022005c0895167852e0b7a8b2c3f3225520c643a8830a2c7185439e86db0b311f5e10087d704712206327866c842f07fc87d82168f0b22043c2884f0bc121ce44287350f0f1e1c43947438b421d0a221c42f08853b8e01780371dc5458643d880ea2bf457c7c382531ef1457e134825f1ee545760ff8212a2b728741cd8a4ea2b30b7c35e5157847e1af28aacdd11b7a1c8c6e05153885e186c22147d18f3e1f428a8c29707b1453e14b80b30221453637e8756a29704dc0b55149890a167c24c40eb831e17640fd40e781ce001c0755093882a424a8a3c40701fa07ba8a2c6f90dea18528a1c7130eb945061f6868d0e8d1f1642a88570ff907de0ec81f68ef3148c87e87c48eb316ec3ac41738e761d5c3ac86d50c6218520b6c16d001205ca215c207007a18e41a48285045910a621583bb08511dde00187790eed117603a845ca27f178c89ec7610f6741bc426453390ea1eca22ec4390a66197422e513b8c3a084a89cc4fb0ad944de316866ca26b0c841ec513386320dfa898c3f907f608ba897c437040e012c010512d89a21662895c2970579355e6ab8d550b31202e425880aa25321f43e75127826e1f56023835102dd1e0e3c187d48173077405c511d816a044a3e5c21b00411e363e585e30f1a21623e0d11d0f81449635482e48f8f1e243e35123909a178a845c6350d41209e8458826a24319cc35c511f8b86168c25b85e31047208c88ec88f1099058e0ae81630041446e3058702a2330a5c17251178b6e140a88ac43908b9444e88085e2a22310e4330845ca21f201c3cfc86d0f3d44361fa8426a217223c41147a790c21e9a884c6d50e011fbe3c687eea20f1cec3ac510590fa201241ac88f1069440e3db884e8f131e244135101a0fa213a87fc835111e21fa41dc857107543f63c38838a1f7202c42587d2a1f316ec25450f787e6430241ec80510fa20f287ac7ed10ea1ee2879c297216143c60ec81dd022543be37683e90e8943b686f90eb8ce61a7a874c6570d71439e14b82e0a1cb4394394872b1f2943967cb872d1f71438e7ce8fbf0e5e3f1a870c6050c161ae286fc5f90bf61ae2199c313066543762e79084a1b71e2c44450d983ca1d1c05d867f2181218e446888f10c51e3e3c7888d0ec1219e3c48866a14b0fac85250d78ebe4356837887ea1a72244868d07d216d433e2e790cd8d5e1d72865c3f3084142de1f390b6a1930ec421050c7875a419a862c387079a0ba2861c20b041a0f6285fd0bf0835430614b82c2a17f1ef43b050bd8912166285dc73b07f61a6c3ad50b98e3e1c747dc50b78b5e1bb43a250b5a13a106a859c7fb0f6f220c3db50b184320fdc15e41f9821e07e23f5c8830fd542be21d843d0b3142b62a284c909dd42ae2648522a153113401050a783c61d140a186e30a0942962d786890e8d428e18c90a1852e0fdc1ec509f8b5e078a84ed07d0ff5426e3c788350a4542661d481d4a12f16bc3a2509582ca075a849c1d9031a07da848c7cd211f21ec3eb508d81fa41d2360c0ef0d623c9235fc6bf0c061b0242dc0f120e904667928117822e003c08c47ff8f1a1ffa3bac77510b617da845c8691129422635890878ba61d82842c6af0ec1420e09b8020a10307640fc507f89a2141283ec883110141ee0f790798ff241de44787c0a0eb1744357840b0ec241ce0f79071912e1f2642b87c8a0df223c446506d884241ae1de837ea0d30eac833c3f1084141961fb82be8f7b223444787f88f171e2c3de50638b86178a830c5a307c2078a82fc5c7080607b22f3c0a503ad17962f3856f0bc9) (ReplayFast.packedGroup 6 0x5ba94ec1b700014a6e30d9296a53318a4221915d091e0a940725297888a110c2d284c9252b126c40e87f4a4bf09f492f51d98c8e4762949c2870c5e4a461a3822ca51f191c424528b86564a2a946c62908854a2e3138214a513121c33e528786320e02942c4e924c54a0e0419179046d4a06330824ea4ff009408f927d80a2142c93dd16d01011e6e3b9879b01a147de0328129015a47da93cc02f0556457293bc0350652085293ac05f047120ae418882aa4e718e411652718632104c1c0526f8afa14e2936c3f7218149ae0b2907e831306240a05269881e41a23c1c80d0f060852933c4e90889499613492638c524574930d0fb0889497e32a862f24bb093c11682d70455496e31d822ca4b30f1c161525780ce070c0535255807a089a929c64304c608da928c05504c6487a927d08f23c547de3268063211e47dc11b486b85ba21aa36ec4150701136e26d86dd02814876030921ca49b0e9c210524b881a108a924c5170bc21f9c427520580ba142c1689204a48f0c641a952458cbe093a921d1050885490614f8614a47f1c4c591523d8e9a1a9a91dc4ff089d48e6301869ca21f18840548031055e03448878442a46f437c44052358c9e4896315866ca4370d2c280520d881e10928f0c5b10a05473e3398846a397057c0a051978c4a1112252c239094a11623d0c3bb070d04063d081008fb70b343ed514d882207ca8a1ca83071e2a3a7efc31f028121b64368feb04be3f7a3d0c7a10ef53fc68ed84589fdf02a43bb4fe99fe23fbc3978fe8a277122405c50e59bc637942cc50c588264312871c3cd070d407632084569fc7016c1668643046d3c2e25291e290eb21d481b488fa1c248a2441c41510fb175c840487b8c9e44823edc1010fb608da43ac8170fc208da436c27304b63f8a435c65b049d21a63d3800290bf197c8cb485d84ba483242bc1d924490b4e32282d290ab4394871484b80a2486a424c05523c1211e21b91ce8a57018c295433b8862472a09cc1390675211609c8f0a90871c7480e41ff83fe44ea420c73b229920062e59142842b07fc10a4441885e1102223c42f088d08ee100823a8467080411944598862116211bc201046d08d6100823483f3105c0fc4455886211523dfc8010f7d1fa642b87e89053215c42a481f90ae20a23fbc857103d1df63fb877c8f031fdc3c047998fee1e623bfc84b0efd20564258814903b21a440e47a590d21e923f6c8750fd91b4e44186d28fcf220c3f347e391061f8a40dc88310351fce44787f2852b21b414a431790fa0c5a3cec87d0f391dce43d87728da721ac36945f790be17da41fc85d0bed15ee424857a9057210c2bd47f5908a15ea3f9c83f0af51fa6423857a8fcf21042bd44cf9056133a1dcc7f507711f8e3f983b8862f1f9c18b477d8fd20c5a14ac7e30529000e3be80028ef71dec00147738ee6000a3bfc77f00051e063c08002a3af1d2c31891d68a17017428551e380c6478a8d8c2072361084e3118212a06f018c81b4ee380663b8a075c1d901d51d6639d8758a28f17448a350cb881e432a898c207226105060ed81408dc31cf437042a384160a8a127c209049d123621d848c845f081c117422d840e08b2114c207045108ae103822a889f10dc227467d8e7e19f23abc73b0ead1d5639d875489bb10f426e4227840e089a0fac1d903e907ee0ec81fa83e707640f9475b8e761d6a84bc3ef212d42ee2dd90baa4670f341e3837e90c30084303824e8f5b134429a42c7867e0f62160c2c1077e0b1a3d1c14303a1060e0c180ff0f5a21843d15231806a4732917c169002e038216dc6730d390b5e20990a284ff082413f82d705b648b23f0c7f70fc148b61af83d8a457184c304871aa453195c38d513f8b8a44fa913c0a7000e0452912c41503e520be441882ea39b10bc30d91cca43b10c490e511180ee44428d6c13b0b3113f627e91ac888b10bc2224239840208e2911c2010c8608e28efc3f907b10b4e100850b05a6477a910c11f010547b631891eca43f009c0d98084a43b144c22c51d98402476241cc57b107221d4421521b8c86478290cc0712229485e0928082a42b197c38d52138cea1662908c6730e961a72907c805010914c609981ab030114be298852e8fbb015c0d381330a3a1f748f147f1911e1fc41dc520d8402048c166800122f208ca8f0c20104ba4782905c62b010d142e32284b308ad141e283857f0a15477603191dca41318b444052078c9a018c218854d23c6129422c52058202204e3d08812a40718b4900c6510cd947fe206837d077a10823d4c87b0f5147768ee84a523cd47f61a5816ca3f7181c3048020a3f30d841ec51f785920452295c4312396478c252c52b10291276252849d0b3114be2978598a3eb015c8ee51f38db20f62325c74b0ed10dce1b9837707b1022610080550c95021e33986a08003021c0008088a3e310bc0158444a3df193c35e51d5a3aa1a728f6c6d50e961c028f5c7b70f8545ae14f83d8900b45ac40251e9805614f28f3c2010c97192c11c51e58daa1c6a8f1c2010c9a08e28f0c2cd046d477e40a852b046d477621886490a221162407c80f035a21ec3c88084a3b74414408452b90961f7a294c52b0a5216628ecc2cf046d475e34f91d58c161c0229ec42f0c4a139c222453b8a76161c29e51d38aba47462688538a39f)) (q (ReplayFast.packedGroup 6 0x33445694151d0a04b4721826719f9354ea0581db03ba0764a06942f28363a5c6f682cf05a200bc7068d5304120444010811d0c0e50541278e8504a2390aa0dd40d03ba076408d81db03ba50b41048021086e506aa17d40d03ba076469782d102363432a05d42f281634aaa14d42307820f4c161859703b60f242c281dd095210dc010820905c250aca16940d285e50a4695542f85560abc6f6542da85a0b441668e0ea85b165c2c685850b26351c1678d56a85707740ec811aa85334646868d17059a0ab4a06542583b60774a12542783ba076408d90f10592047494154258456081c2ff8020a847076c0ee94210042397e3038e5ea843182430786b8a83f100c20d541d83b607744b4896b0041506e0ec896f12d6243c07e8d4b092a3432a0cd41904a6099c67354199bb209746715417a82e09a412f8dd8a82f37ac1298e08a82704b48784e5f8c1a1ae2721c4371c8618a415580310872397c4998283282633f2a0ac8ad0872397c13481ff12661f4c051838519fa015c041541380ae4b42a07c5ff086e503c157896b092a3784115827d28231b2c71f540f9a2e08ac13e86cb1a4d50360ed81dd12b62564010540b855a345a0f5c17d03d521062dc83f910814ace3308077256550261a48228a80f033c0f25405847a0ea4148540382ca0ebc0e95401887a10e429b53ff8c6618c428053fd8e7e19e42cc53fb8416082416f53f98b464c920cec197033a00829fbc5c50b461f9a9fac4d10ab6140a9f9c29d05c94fc62cf9386a7df1bdc37d8614a7db10542ec93eb833e07da9f4c6050bf21c1a9f3c5a3279d4f9620a818d03e507d62ec818f03e94f8e2ec818f03ed4f8620a819b03e54f7e2d193cf27bb440c2f053db8b864f662d193cf27af440c2f153d58f8217929e9c1ef27a31f042f053cf87d603140f253cd847a0b8a9e5c4c90a8e13ba9cac40b27290b9e1d4824305150b8e17383c705c545062cf878522814dd62e69374a79313243f953c7847a0e0a9e2c70d06fd4f0e2d29294a783104c9dfc23d277b48cc17053bb8c5e08ba9dcc71310f14ede449875ea6231c4c26484850b4a4c443af539f8b6a4e7a9dac5a121dd4ece26c8140a763103c86453af87ea1d9497153ad87ea441a9d5c3f527531d9421353a785c2223c1bf50878816421a9d2c76708511fbe3f78738a74741bc844c40721110f961f2821107260cda9a5c14326954e8620790c6a58b1d943ab91070c624b14350539f8eca441a9cec5ab0e8d4e6e1a5870289bb1b6c26e539987e24c3a439c71310e6425a9cbc735262a1d7a9cad07103e144960769124a72718d411453058b624c129c8c23d05c14e3e32b86baa71b08a431c86350eb54e2e2d59140a7130edc19a5387890a126a43cc4c90a8a148a3f7c7ef10f14e161248f04a70710149abc5cb26ad4e06389937f880a1d7a926c40d24994df64459318a6f720ec2915379874a108243bc82910ed223626485450e2613bc446875ea6ef1734837937588164d5a86bc5cd08161c4c86b9318a6db03649b65373a0de42162e8840b21094dc610c8352a6df1ac43b0536d81a600829b5c21905154da618c8356a6cf1c340ba8382a6cb16d43ab47f78fee125a9b1c485092d218e43186cca6c312149afc6af09714d7626a8140a6b7092408482dea6b304bc16148338f7e20ca9abc7130ebd4d564428744a6a70fbc2d7867f0e8d4d4610c8354a69f0fcc987534d89a214da9a5c6e306ad4d262ea85610be54d1e24284b8a68b16ac343934387de1d1a9a0c16506ad4cfe3338732a67b01bc01052f18bfa4bc299dc0dd05854ce62d390eea66f175c849533587ea4c3a984c41726114cce2a485e4a663102c839875ea65f209c25a532d8b9e1214990532b817619fc16153298d6e1d82993c1551ead4c960a581e2a64741f487753218ec2209c25c531f879a0afa98ec14303c54c6e2d386eb0e8915de2bb849aa6331bac84b5317a1aa1d1298ac78711254c4e264876326231fa444b530f881e109a986c40f05c94c162ea9304a6174c0424c5309821621f2983c3b108514c162ac85f2a607042c1725301903a1eea41dc83b112d1fde3fb8888a5ff18e411452fd87d243bc0a588890f16078a97dc48d0b314be6443881d09354bde3db87b0a5eb0a6c34e52f38c621c0c978c60b0d394bbe2069067873e419a113c047044d4bb620581f10ebe4bae0ba92e98e1a0e02973c23d05bd4b963178228a5c710341d38424a5c30154326808522da116296fc62924f13c0e0df8f02a5bb099493c52db80a2048c03f52d9836249dc3e78000a49f493c3c8508380da420a96bc64d046d4b56383870123bf0c648ef52d3905a13c2968d279024a45ca3eac4fb0fa94b3e014812522e64ab2966c2dd033e046a965c1250001490e9218792a41f00ac0db920f0a79487e013921f100a47328cbc4eb232d129628684a4a59312e43fac7890fe921ae037886aa58f0c8c10a52c58c161c1a961c64300a21e44960d08f04714afe3ef838501054af61338627065e01fc95dc7cf04294a4e0239292a573176484052b78c5e220295ac62d05022202959c63b00964972958c0470c720d4411652af8be204c426252ad8c3a49e2955c63b0096113a954c40d218d4a9e3fd841aa54b00ac04252a382761372950c60b0bf61c1a910c02500a2488294fc137068e) (q (ReplayFast.packedGroup 6 0x1e44847884a9c67356c0ee81db225e198c71951819c76119471b4e4f99be0c446ad8795024a00940ee81db225e09d4320805701061e448b092110a1a47f471d81db03b2223c72787250676386c8c08d98a3fb337c1888d5b0f2a049413a80250c8245c402b80830f22458490885c90f26441430d844508861694264848f092247f46de92af1ba947f635480ed25911e560ee81db225e09d403f867f1a4a347401586c91a5e119490287951a42190402b90a9a2de48423cac02b08ca48143ca8d209ab7337c13a831100fe19fc1e983c1057a1b248548d251a2e34bc01484651a42190402b920501061e448b092110f2a34743198d5a8f2b015c320827522e2020c2e487930f2a441468684ad253542a666f8275062242a48fe8057259e36a2854c4652152379a902c11d21e23a928fec2750cc6165c2c685850b26439496786c900aa01440298e631c0235346ce886b06d60a4a854c275259e1b2402a80511cf238148878d4ea0ab04946894ea5824604946864e6f8152048425992049cd7195c8904e0d84d24ab2188c07f07a6076c1e081dd1c1a0c446778633225e0af43648cff0ce61ca46808d090e961a7a719c07f1c5b120470bc6592241384e2a081a5036e06cc70d8d71008e3a126f9c0490e09356e24f8086862309d42a0807f07a6076c1e081dd0e5e1ca43918e6b225e0af46ad83111a6638b46f892cf00aa0db47084d5b84ea34dc6f992cf0d9201540288ea11c26443c6ad431183ba076c897843704ea0c448f68d3b1bee4b3c36480551c2d0c460ee81db225e09d427f8e6f1c6634ec6fb8ea506224ab2737c74b1cdd3a960d781b306de357a737c633086e076c0ee869f0d46183c8544e6b8b0a164c70d8e4b1ca639ac7274e0d8a8201fc21f872f0e521c8c73782751c1939be2c2859319d634046848d051cd718c48f686d50e964e6c2814e0d80fe1c8c394872f0a8200ac75291fd1006423c8b086c91cde41547068e6b00ae48442a680849cd739ac73351fba3f6196c32b8e12a3f73a8432f8e0e9c1b383432c865d1d41415602a823705f6020a737c07f1d4a1b243918729087e15042c285930c7e19043218e6f0a023834735c58d0b2639ac70086d510bd39be03f8e0d1cdd3a9601587230e52186c3c99105088a1b242a28ea50c7e1904321802b0c36111426f8e6f087247ea752c6c90056186c3c99105088a137c752879122c2484482a8e6e9d4b3a8475291ed1d39415632c867308721b243c8908f0f26441430d91fb00aa415411b521180ae1162706c5410b1a164c0ee91151c1a384c29c8ea11a6e4b349108d5a9c1b11748908d2f1c1a368a8fec2750056186c91884450a7a137c6d8921b024a4b2c04181a52422015470891fd1ad14846908921b9a1e34cc1a5816d034a070404280531a21484696581a5035e48441b5816d06963692908c36b1abd47ee01591e90886111424784df1d5b3ab48908e9c9d5b18c470b8ea124223ab270bc6310daa47b47528e1723cf19cc8be4e6f9cd639bc8f68e669d2f10dc21c84809d0b076c2c2859302d6486c0b44e0d835e4b2a6c2d27b067535b611082bc99fb015c1358cfc9a57098467ec1b7010926260ed81dd23f51f960ed83c9079e07640d181c506fd1e76188821280ff37144c483c107a60b0c2cb85850b2601fc3ce87e519fa00fc01d84a90a06025c695847d282134ae15784951836298c6958121282634f2695c4e91b7933f603f8cde8fcb01fc23d8cde8f3b335c365847d1a4d01fe03f8d128f2b015c0ee81d902360b7468c825d0c9a509a03fc07f0de71b2c6e043118fa60e14965407f80fe099c31192790fa60e1467e8989004607740ec846725a2488402b80551a9a3a14700407f824a0abc4c4802307820f4c161859703b616142c981dd06221e54128879d225e011c317821f050e12a437987e5092a386c6fe8d710362015403f8791211e479c72786d50e0e11e428147e584a230043f28d691ae235b402a8621072a490c03f47e58b0a164c0aa814b18362b842b485028de716142cb84a90782164c3ad85090fca30046108c1b0de605546c247e5892a386c7258d71065a1a1c605479d8046376402a8251024a3a5c2388de10c42110c40280828f2b0c4409282af00f633f41e083d305861e54a0c8a4924120f042c2875b175e1a1c25f8ba68f2b4adc67e431199fa26241e083d3058638343ce92b70c9e093c16482710712049415783c1079e34ac3ca92090fca0d54188838f17451e7667e827d0f3a443e0ee81d91d0b0b7408d479d9c1a04941578989004635140548e850f261e740688e97892a11c46f04e8580a209c401180829c1b383413e82811bb9383667e864f1c1a18bc3364e43892a443a706cddd06da37cc23c92b51bce1c7c6f84ded879e164c1b694090dc1354e2e393d29a57049401185970b1a16142c980832596015c0db90e508d6379a67ec6c71b9126261e083d30586076c0ee942319fa081c89794250042354c4c482af1c8526262c2859709520f4c1e48d2b1d2e37b41708e0d059e033c4c44ded84fa1b247424d539b8a0f041e982c30b0a165c0ee81db19fa44bc25482070042083ca1183c9281e0b84a0d4cfda8460f041e982c303b60f240ee9429281650746a982e505c208240108cfd1bda390e3638d2e9bdb10dc24a8db499fb502c6958ded018e) (ReplayFast.packedGroup 6 0x1a82729c0cf018a251c25f88a69c47370470dc47d009937b601882ab0c5237b48ae4e138d9234ba6fbc03b02e1376601e94249a0b36a41328db099b7336c6894cff8b2e16342c285931a420aac8724cf59bb20b346a24cf18ce647ba677cdd9282e3f8c6f54ce794a2033c5244cdb855636a266cc3d3079237da4a1d0c71285335e0ed81dd126224cc0104bb9875e0a2a5d8c62b0fa3195433647a9810645e48ec43118262292a026c311009a370202dc2711c4501363d4807f07a60f041e4862b009a0af402d8cd719fe1f442338cf10cda09f41708e6f285633623e8ccff03ba076c89783d30792195432986511312339c1708047059e11e466d8d0519e233bc2c685850b2633d429a850309d21444631405b88f2016c75283d30f520f2417281dd03b60f0402682bd225e34042cb858d0b0a164c5d8863f0caa194ca168e3b1c2609743e88bb70d5e355a5d8c05b1d4a0f4c3d483c905ca07740ed83c1009a0af48978d01040e16142c984671c26093ca168e1b0042088402385031c76097402a8bb101062ee43c88155211e36049478d3c9c7734647078e011cde351a70dd42d1272263412e8e0f1c0212cc6a34e138f52016c75283d307920b940ee81db0782013415e8207043609f4010942d026222c26fbc2e128553406012802b1a39016e1e083d3009a0af403f862b0f52016a61ec6551879016e0ee83d30792076408d916f05c101363d4847100b634040264ddd87820f242104d0187a60f2425e84bf23ba0b947528d0119c7338c17c82ef14c1340675283d307920b941e08d01285a19541278281084135e688d869e9a03076453d8a3719d729d466ec5a30fb7418c9b9884c809b01fc238805b0c561ea41e981db079216142c981dd0d421834307860300421f6c66e84790cda1404140828705c20134a158ea5285a33ac1d583b102d933aea15813119c729741828a7099bb1f6c238805b19c609448bd8cdc99c701fc3ed81dd03b618ac350860d0c1e0084011847100b61ea41e983c919c645bc02382e108f2119ca158ea51af234043c98791220a45846ee8ceb1c2638ea6eece671d3a142c6ac4d018106340402b8e1c9af300043c991051af234746758d329af335e46758e471c6e49fc6a54d799cce3a7493f8d5899d7465c8f48d7899c701fc2c283c10fb607740ed862b0d4218343078021004611c402d83cf0b2601341aa84790a0205b40d2847919c6345c6f08de71be24b2c40291e899c7415423c846719c634043c991292516392c96f8d328fb707740ed807f0c561a84306860f0042008c30186a308e2016c3d483d3079207643a5847908ce1f6ca1582e122de30f466e8ce3022604746808ceb1bed3406041800100ae06dc72b4ceb9a761e4c89487dd1ca5338e66e8d1b1c3a386c6ee80570c524b4266ec26704e2377261ec2810cd91f6e09884790b1a01fc351874b0b0a17cc26247d180a24afc424405b8f5233fc66b807f0c560f4c0ed83c903ba30f434f86a30c1a183c301802119ba1f4467382e10c8e50ac66c80a90242016c67187db04a2096ca0c940919d5338e259846719e11f463d4807f0c56335c61e86a30d3e180c67783d307921f448ee82e48fa3123c018824f285609f41408cd919c633ac0548121055618a496e87d101a1337667f83d3079233748ee8cd905ca0b4468051dd897e43c2680cd0107820f3c127827d0502338c675835505560cac5f84cdd99de34043128cff07a60f2467382e1059e50ac66c812100b633746738ce3283249e484891d899bb340467785850b26011c66d850909d612fc53b4c3d99de33fc31583d3079216142c98cdd22de339c17082cf187a0a1ca0492931a02336c28484eb17ee0c045dc4c3d8c5645bc67382cf1a121d2c675820719de16142c98d0122f64774023821f19b61424275832d1879477631581db03ba0084a06860d060e1a8425f88b0a2f70f041e792e5284a011c1ab516f8caa481266eccff0c5645bc8bd924319c60aac66e91dd1a1133762c6859305020db41b584791a0a337429c8cf50a2a2eaa8eecceb0e96340423c872d19e945ee6718cff19ce5064167864725be1f348478234a2df338c31f86550ca6339ca0c8cf1059e018c96f9091046d37b63e9880b08851ea690d87a899f300a40128d168fbb099c96f47a980fe1ea41888d2719f200940928cf90fba448431f86590cb645ec70480830f22509c84788491aa11f76339825104ba099c1388e091bd6388c104865b0c6a50946f6800d0c291ea603f831107a6076c1e081dd057a44bc8ee921b1a4e38fc01281250fba39cc8b7825104ba09c493d8e091c463a44435836b1aa2367c02881af0a2a02043c98791220a1ea429e85311d1a4ac46be516f8ce61f74092802521d239cc3398e910fca461c72d47e580ae45bc8fa47dd824a00942328e5b00ae448431f89890cae196c0238e911c1235f412e87dd0106367c3c887e522c21434908527b84ba09c4704836d1c45490e128866ca43721ec03f51dd862201fc1e083d3057a33e4233864f0c6a4774673920584fa19b28eeccf10c9e18d4336847919ea09448ee8e6b1a0947f63648e4686230c443648dc89c9f046c0984e338d9239e26adc05108ca353a3cac6c91cc50c461888d5b1c9e337c3ca8125004a01fc13a8e3308ca448431f865b1c020154a1380831a9a)))) (q (q (ReplayFast.packedGroup 6 0x4a5a1e7c4a303ba0f3c09580e288af3714011802b00521b2412dc1dd1c8e096c6f743cf83ba352c12d8d4485a704ac878425b894e091e15c80e880f3013403c806f048e251402d804d00f201bc123825b05a6009470942d3809a013c02d864300fe1f5a12dc04d009e01fc6938e091d1200943d4424780f23714339804d00da01bc6cc804f00fe016c12d82471a4238046ce802501061e4484791c6848f016c03f804d009e366403c806f00da3714339825b05a639ac12342d380b600940418791211e45841698d9522ee494a169c05b0676478c3548dc523f6448212dce5b1a4e38246cf80250c9a14ac0418e910f2245cc9c742479a2234642958d3680f3366403c8e5b1a9a016c6908dc524421e448478fe31c0236b43ca4079848e3664026804f00fe016c03c864105a601cc12d8025010645c43c98791220a458422b83cf0d9235521e7c0731a7e1aa41e74457809a01cc6e284b3079e36b46d143cf8c82013c1188dc5067648748fd83cf08ae448473c4457846247ec6e2846f2242391a1e7c23123f6371431a8005002a0f3c2c9861b0886111424784df1092115c13c822d06920db437091e71d4121268fd8dc50e563ab222bd1211c51096e320805b1a1a344412d87930f2244148b0845708b2487425684b11a4a11bc680929b1a390b4e320804d009e016c6e283d307920b7c4248d01004a343468c884b05a61f7c69788150ce611bc22c938f1a4a144469b4849809a013c03f805b01061e44847884923c6351a424c04d009e01fc02d80830f22423c1e483d305be016c7f186bf1c7501e6026804f00fe016c6938d51004a020c3c8908f00f2367c0398e090c9a212203ccd511a4e01346cc807b02ea01e47378e890cb60c468908dc4848f3664026804f00fe016c1e983c919f2020c3c991290622091c67fc24905bd0c4672d8cff03fe378a123c04d062201ec147824700fe013c02d8cf901061e448b08dd91bd637349678e129bd746ac6e24dd9809a01ec147824700e601fc027805b19f23714041879122c21e4c89480131bd6349c6a88d9f25be4b44737833b1c7e189c7448e91239e3a326e6cd450a1637ba6d2c4b322e10c4603d807f00b60c448bf807f00f604c41778a489b330f24026807107a601dc16f8dc51286016c6cc8d550d9235426ccc25b0f22423c4a2884b251e3a224a2ce090d92383a12dd2211a2501d6889874680b73714128807504b625146d28989009a01dc128807504b636944c4804d00b62514037807307a616341e4859304ea396c6cf8d511b9a36641b682e51d1214fc74882d11ce5373672d84b31d1236b632d91209b4b09d41338dea84b7096c66f4d998ce601d412883cf0b26251402d827504ce37ac31a8989009a0054002917d045a0d241b686e080b709d402d407580ea0944315920080eb366412d82511b4a262466f804d00e601d403692351b9a37646d6825d1c01376612e8d469b5b013403683c900e60f4c16f807f096650b40988a749b3336641e783c90caa0e1a4c4c0431311369612d94190caa366631592429b2318cc6f380491b22127c2274d9189fe36363948df09abf1dbc3ab4d05832607425d8c1bf014d262631a82b90455096e12d8dad00d22624128804d1bb2341212dc98904b636c24c4c2511abe072c4c4836d176245526b4c4a3232126266b48d5f04a2252404d8989244935a60488d5f84a20f4c1e485850b2635a46c6806500d201ac03382df1b2a34fc6ce825f04a60b346cf8d91246a4a4c2158da308ee357c6d28509096636642758c5a9b1b35a412881db03b201346ec91cd1b1a068c1b7917aa39b505c1b58d9104d2367a6ecc2b91bb145ee2c6859308da11fc29a4d699ad23a160028039009939ce28e8c5c9ad335a4097808d009935a6239817504a216342c28593014e11ec23e846900d214dc74285031ad2097c71f8d7d1cb645ec7394d698b261614281858d02ea14dc7028e011bfa35a48bdc51309d206ac59451738592423c11b512f94be033c540511b87a60f040ee80e301ce010c15f505583b60774104807700413a76314803722e64572729c2570105388e2e981ee91c3398c6d18e0f11c239e270dc5af2685373612e8e0e9a2f41e420d4cdb80ee4a0266bc5af0e8d25266e0825f1b59251612e82751c1121a64348158928719648d548e1835e144c970407f809a344c09081251a82019466f404d80fe0134689812111c101fe026847300fe028c04e83d303b60f040ee89430042081c15e8cdb1155250e026846908f611cc03f80a5014609441e983c1113e344c6dc8dbd128a0af44a180cf11592516128827b240e36b24a1cda91bda36d2470d4131a8101fe70d804d07a60f0403f820704120af4a0b893111c20aaca0982091a320f249fd8d0d059a24da470c2071a2e033c0628945097e229203fc04d00fe00ec0118e2311c2344c6da8d631c1a1f4c40591cd08f636f2470c03d1b5101fe711804d03b6077401088e104e609a403f80a70bfe250a03fce2303ba076c01088e104e6013403f83d3078211ec72b82bd1b6210ac6de87291b99250e6d48db1074608b2470c5ff009a01fc66b822d1286229c30685ff0b0a164c23d84bf0986028434e895111c237546de874b0aa214044a44943809a0f2408e80a7061e250a66bc3d307820af466b8e531a25395e30685ff097e) (q (ReplayFast.packedGroup 6 0x238634d875890eb031c0f2484b8a2e1f9a3eec21905251f5e02182b9045d1ea631891e68f2b10540fb459380aa494a295c0492475142e01b8629088901e60ed81dd00f111d631891d4879f1d2c118c5f10ecd01ce1978214809f013c0398cde825f0ec4145407380e63a146e2808d025d01ce7428dc500e604be097804c80e73a14118805b1b8a16342c9806b00d2024c048806500ce14dc03983c907a60b7c0ec8a4b143a28cc52b817d1b2a0b3469f42478c5200dc123431181ba1a72118c47b04610b4e0318794848f465c1978782825f04bc6b44231809e337a03bc0370c524572039c11d1ad201fa027c07708ce371403b8231048e11c4039805b1c6e0b4c026807f009e020c3c8908f0622163403985850b2e164c6e28077046211c471b82d31a42091c03f805b009a013c041879322521f748728791211e18ac1e78e6323b245bc70042d380b637140ee84a31ad204ac074811d1a9a0ae40288de30052020c3c9910503ba3a74169928c862301bc70091d910f6398a039c23100ee076c0398025004e0c446808cf91a1e11d49498d251a3614ac0b883510a1514ae03b831100e600940138d0f1a0211d46928cf92526346c27f850b8e5a34ca188c073005236a46e2823100e600ac0ee82b90a5603a2123c029005607742388d011bc2128c123407380ae08c403b805b1b8a0774039831108e2128c6b4812b01d2047415282b901061e448b08dcd1d3a352c2858e46862301dc327831080e7371403b887b00e50f3e327867307a60f248ac92350c9e19cc8ab804c80e7015c02d807f01061e448b0908f009a371403b862b0f520f3c32a80730fae17d43228d2f25a248146e647d780ae020c3c8916122e211643eb8da30a2611e473c47d7896634fc23c85131a9d1ea602b807f01061e448b0908f009a01bc03687a908b21f5c8ec8d9508f2144c70247d7809a01bc036845108f223823d4c6450c9a383a1e7c4511c7650b496b42d3891e1f5a118c005009a010c0208045004601dc02d83d307920f3c118865510960b4c172824f050221d402b8cd90f5206c467780850f2e1e448b08dcc99df391c6a5812324f91ea6002804d0082008c6c087a91a7a19146d24cd99c523524424c64510911e5e12d81b10f2e1f4a43ace371aea378c6a68e1d0c52048c96c42d3800a0b4c026484b80ee08c432a8310846308c41e78dc500ee016c43d80051c02008c7078cd90c8a351c424c1231b4908c61e7800500ee016c6e2823100aa212443d8cd9285a212c3c8908f23b208dc3268e629097001402680410046020c04281230f5206cc6a7484988f201da3cac64d10e9115e34e80df0d3d0f3e233807684b718a493b408782aa05345114079840e010c01040779b8201e403d8dc504b610e403b8023005600a4013905508be0f3a03bc25b00f2371422b80770f2a33bc03b8dc5094610e4228805b20aa443c02280410086352c6b88de100a2048c8c0808303661e4c95e9129010e392a3cac07904b6115c21c879520aa01148fe479580f2096c22b807700b6117c6fe884900aa352c0918083285a212a03bcdc50946016c002804f00ee01c48c8811d08be020c6fe92c31a95115e12d807900b637141e983c903ba1e5422b8005009e01c416f84a3128635a4074811d054a0ae40418e9d19ea212a22bc79504b601e46e2845719df0f4c1e4894305a60b7a22bc79500f2016c424942d08ae014442589458246020a425c791211e494c4a2484981da115a3cac25b00f21e5442480770246115a424c43920aa010c0208077221e1ea408e805b1b8a128c23280e7054a048c6a292851a9d1ea60918d3c8f2b01e412d843920aa01043308dc50f2a1b248908d808f2b016c12d843920aa01e40218dc50f2a1e4c88291290946465c91887a900b637142328de71cfa021e0ff8631054a021a3d4c4651c651e5603b8083000201440d98d5b221e115e36485970b1a16142c982d31aad0f3e6f08d710c6a262415c822f068e0a4212dc07904b60f3c011802b0052009c22b452b894e36d222bcdc503ba128c07482b91bc2359c319844f08de13fc6c68de6879f371429583cf023a35a21e7c52b0176016c6e281dd0f2a015c0418793220a44a425180e90f520a940ff8457079d1ea602d805701061e448478793225244146e28673017616142c981dd01d20a9415c81ff08ae33bc6f082090cb610dc319844f08de1a746c891450a091e5602d8dc503ba128c6b4812b01d2353415282b900a2378c04187cf03fd14ae6e286730f2a128c295479580860104002805b054a03643ca912903fe36a23cac79503b607643c988110106021409181a51b72190422c850d21e2068c69e81a71a7d1e560ee81d900ae01540288e011a9a0b74088452b8086010402280bb00b6039c08e852b0f26020c02b805500a638dc6ba8de31c02367430d92d906d63872295c05b1b8a44a42958d711bc2187410a86a1065e18c4725452ba20a371422b8d75232e399c31886a088af016c02b8641010645c43c891610a56116212dc07904b604746e285970b1a16142c981230d92355c6b4800521e1096e03c84570f2a02ec02d8dc503ba015c320917101061e4c3c891052252458422c86c90f5214ac723825b094e07fc3ebc2a501d114ae2e4861b0a56110a3d4c5c9017601140218e471bde186c946852b890a) (ReplayFast.packedGroup 6 0xa5614a877a8447088c22b830f253627344e88e89052e04741d183a104922c4c9758bd50ed64b44964426d89921de2111d29b061e115c4e689d11d120c64124824b047a4b2495e8bd52342088c69d826ca63f1abc6524457861e4a6c744932b1d120a5c8739329061e4a6c0ec931f13a22734873829705be1ae432b845722aa0c6c0ca8386a6530c3c94d8e8926524cae76c8b80a6530c3c94d89d1139a3a24873829705be043c86f831906fe195c95e51c38816174c8e19086a64b1abc7eb531f8e7e19cc71f52eb87ee47ec97552bda5921cf439f861488af180c2fc83f708ad3b6620592bc9dab3b5412f8ed8a5d735b405352e786320df23c7c5cf0f1d3a26187929b189a0bcc187929b17aa0e8474452ad87de4ab290dc3ef24354b864458748a5b307dc0369080a5370fdc8fec767084d47ee01c80a69a770fdc69d4f218e020d5278ec3cd05793a2618783f7023a10844e889cd189a4a6c96c82190632090c1228d9f06a63c74149862d1e422e0474480ef1d6635046a1812523fa0f6476f861500821b548c6813707013c8618c8d9f04320a4c31683f706a60c3c21089cd13a207649f691fb23fa32bc89c8b130c2a153436a87131f813c7618792d907ee4a6c1218421189a047414192e117023a240778f211e3a1c946d252e184320fdc18c83531b3e0c3c21089d127da32bc8fd8b13227215343b58fc2a3f7076418c815b2126162c8fd52d987ee10846fccdf918994a6e1fb8421189a27344e892d904320a2c146831906fe0df46cf83530ca24a6c03386d50c5a00ec010861503ba47f296ec0a505154b661fb84211bf30bcc5ea4d5d8ada415a69dc2230c5a0d52684cd5d1a12047c69d426d9c6a3a541368df8849f197c037824ea5af0fbc84f87bf26f93ae675c826b04c23dca75ccebb04aa3ae2968c07d1a154b3e7dd8fbd0d8a3ee2913c065244d4afe20392bea59b15347e1520787de481a964c11d05ae42840ee804f00fe008433f80df223547ee1fb83d923f605848c6514f80da453a22bc221057e115c15e52bd852e0b7c87380ed0d524af47114cf5844633d2922c06924894b0e00780e2a57f1ac474292bda0e2421a95bc5cb05cd42ae2a390aaa56b05d41c352af9cb62f82956d09f212e3c0e0a18f02a503050c940529b863604dc1a9529787c61d12947c76b1f414a368d08dd6a50b1ac435f8fd6a50302ec0ef527f84320b0293dd0af02e549e68f58e5aa4ef1dbc7d05199847a3432680d1991a02499e0b08352a4cb0f8443a52538afe14da921c5cf265149067198898a477351497581eca46b15fc2c784a8a44308348115125a10e4494711521b8b5e1d1c86d8cd8a40f41f43db83f70b5e34fc66c8747079a4caa8fec73f05360f62742c5d31d0947ee1fb83d906a608848c650a183b60c6c85051ef8b5e0fbc8ea81e2a3bb158c0ea5155821e455270ec0ef080e38728ead0db212d3ab63718eaca39f42040568e72a39b1c041ab51b18e020d628d4c0c7103a4e1a8d1c3cd05c1465e1cc839b15ad460600d8112a2ff10042018b66a2f706740fb51738ce60afa8b7c4891ce545661e683bf07a63a428abc3cd077e0d528aac10d0041444e7d08fcb0e5e3f0a887cfa11f961c947ee50e586aa0d5c023822a92ef25dc4bc8614a1231a2460f50558ba227f2811c31b004140861f685af1be2436c3a34fe3903a4e1c6524f038dc60d6a756c1651c8d0a8e243848905453a8614e82e89d23430c92083d89d1b010c8d44e89a29e468c8584e8581de07ba6f3cde706b539f61ec90c30536185271fc3f71c7d39e643a8bdc9ce707dc840806d0229113e022844e9cdf0c2417b8bbc9ccf424410a46db8db61852731c0b30545396e0788e4b8ba207ba723c4490ad2141a721cdd505ad38fe15f833986720f6271dc4d30a0138de14d92889c671ffc20d4e29a12e050c37185069c3b17340f74e13880607ba707c7fb0f6e21d2704c41507b138161cd841a9c031a1c9ce4dfd853a343a6f8c5af279d37be14b90649bd742942d790db279d379e1e682c48dbb0c6436e4de3852e0afa6f0c26725a134ae02a8d2a9bb309a49674dcd806e499242ec05510b90b9e204936e80e7189c039408f811e0b9a0f5c5cd03d537060908e429b4b174c9984da387ce4c926cfc3f726a1367601a9266899f10d4267477d840a1df218bc205062d0a5610182949a9f0fac6a74d458ba6351266cc3ef19b1366601b928c9b2b018c96b4d918c7250226c6c035232d36060338f029aeb097c7f1433b80c20cea6b8c41110f935a6811871d0e4a1c8c81041f983b207e23ebc6350fad14ae31b852a9acf0fd49cf4d5b809646c26aac40b20ee41bc6aa4d5788224f8a6aac5d31a8a07b438681750a7135462cf85e29a9f16b4a034d4d8bae159c2f94d4b8b5a106c85994069a93168c6a3c3e70aaa178488193f89a8b102c3af4d3f87de16bc3db907d03c64d2c84b4d3d8b4e05341f781e29a6f08f47824d338b524f3a43ac5ad10e934be2e285e09a4f21342f04d258b8234862d185e08ef31de40f64869815200b44344d1d8b9a05f40f64d1b8b8e178c89f884d0d5241dc8ce80ed03dd34662f08d118f661d7a687c41325cd15ee24285a50af534360c6841506f934061e683bd04320afa67cc2e105ca02b499e4cf587ee4c7c1aa4cef87c64c6a66cc5af03c9))) (q (ReplayFast.packedGroup 6 0x2e02868c14b03bd15e6a0e90d1295a15e2a58c3f5084152be2079378a95b103c1fa9378a95716b49c35343a70e2f8287ad0f503bd15e62bc83072685525620683a508451b9e37386ef0bed4d4632986148af315e49a8544b877a0e02a11c0ed2817105495c52f78b721c1a2bcc57921a20fd42089378a1a3508c97b90d12896502ca418b9ea91b08f48625483882608f41d294830f92225c6a290870e1a1aa49de5483874a102c2e98e2303da03b40ba947ba8f6343a868d2f729062d5c1118c0907de434420194a2a1a34bdca418b5704463024a118c15081a0e94868949329294346a418bfb25ee2d5c1118c0921a21f0c8a38c26a9074bdc6f89483291951ee1e68d36a5ef4bdca3d944ba89630d2a09d4130f7151ee97b822328f631dc1818c08a8f70fbca3d94a7880a528e86887fb28f30e3c20d522f808248ba196c3ef0659503e18f8d36a5ef508ca3c8223192a0f9c97b8411074a503c636823d20da528c3868b33199a052c2e781df0f6a41bca5354a9874a10a2a3cd42328f20e9420882231be21ed4837947305da310411e906d0e1a32242e794a78eba1aa417083bf084141b611e841120d952960768d0ea8f30e941118c090b5e0f9c87788890f16427ca3c8143031a02940e654a3831a47faa50c1430bcd35e63188d78a847508c5d6424fa7ca06341278d0ca55f102c957549f857a18d4a4c437186e20b7a8d4d1a9110d527618f83d8a9370a5c86082bf008618bc1165499807a08b2a4bd23b292b21fc85b5493a0ee41bc91d83cd224952461c98c08a91f0a5c86c88910f864492a46c22318122dd46f8840b0f6a41dc72d8c88a9171efc44590eea91342dc86a9356a90f18b433686050e05521631782c0a9071efc44590b6a90343443e1432d8f6e41f484f832d212d51fe38691d2a8f316bca3c542397de088c5e486ed284551f61f385a902aa078aa3dd473182943661f785af0f6e41f486c512588164492a3ccda31be22ba2a3bc03b02d151d694d90db1c0151ce37691d4a8e31bac8ea546f8bf21c0a92dc7b703c5012e025925aa8db1ee43f68330a8d718b43815469a1ea0cd2a33c8890f16368aa32c0090022029a970c5af07de4b8466c546385860afc939c04324e551862348536a8bf0bec1868bbc8447088c9779438a8bb010c0208352a8b7105c21054598d5e173c389906f0eb94e3e9c787f8a8af101486e5199875e4662a2ac3b50ebd43961fc90e50eb5514e1ab804706a945f672f917ca8a3006c00680e0a4cf087c933544f8ba6102c0f6544d87f21bf42dc875a9c47102c711544b860632caa24c67f288f1124a22c5b70952163c284544380ce07caa20d42b007a0d4aa1fd23b0ff150f61f89188a8771a8c7e945238ae2148aa1cc30f060e3052a1bc6a901da0b8aa1ac55b09a250ce2249116a86318c434f542f841608241705073a10e102c2e99072a85b044c9fd542b86a650241155429a1ba2e4aa13c6350d3d45ae39f916aa84b13442ad85b708921402301c62b0cda180c34f419b833606540105199863246623c7c78f0f69508e8ea8beea83b0c341838baca25b16dc896541b800a0452667c553199d505e3db93cea82b20ec28f54138a6606e2a08c70d0e61503e1768c3493cb27944f48020a477174c205923aa81730d41768c6ca47741dc837923aa8130d4c31c8356a80f10541bf477d8fe21df42fb4e0986323822136c5cd0a8e09b2872c3550c6a43923b1c8970ec50a8e15183d8a79703bc6d2539f8816396a9cec03b02d54af695e8b66a737225c3e48d1ca71f41bc6a253858c6a43aa9bec39d00fa06f29b9c7b520de4374613536f80ca029a84ed09d212d4d461878c1505da31329a5c41121014b5e0a692d683770e740dd534396ae4afc5fd533d8f16225a8ead1d51be14cc620890c6a5c31efc970424f849e0e0297bc0c518693f8e2c885830a0537e620490771d0915e62bc82ed05e62eb22bccbbd05fe2fea24dc5cf19490c761cd890484470c3c1118df90cfe126c85d92ef063a32742d680c70af2115c97b8e898ede21022bccfe30f75126e1118df90d3619fc37e86e3063a4bbc1878b1319564bdc64e85530b52115c06387bb0f722074418849b0af213ba6fcc3f71bf208646f18e889a0342cc20d431d9bf208649778223061e0ebc4e889cd2662367c18e8d010d2e1a4430a80a50cd20a4a998d2ef061e27344e88df9075e08641118d010d224fbc74482410cd20a32744d2ef061e3a22680cd0104460fdc47092ef0edd1de62e687789a0337e408e83af04320fdc68052f7a6622c4a964c76f220d4b0e97b81bc9c7f16a49644df99bf2088c39d8e3f0cfe013c16b5197861e4b0a71fcdf9052e465c11184131c7d4b0e1868bd4a3f747ec01c92c2a663053465553218b9e4c82975c5a907c24b260a681e2a32f4bbc111873b023a37e499892c925d60b5c6d88cdf04e2465c5ea52eb852e4bac032806905bd4b269988df925de088c39d830f13a227349645331882637e2964c31925924cae0c89384867b0f3419e82be9cdf465c5ea839d162537e69778e6f1bf138fe39d83f71c7e0afc2c283490eb54ca60a693caa5a30fdc37d86970ea94af642d8c5ea38b1c340ba91c488af031c0f042238446104c22b529b87de21d222bc30f08ae3a2617d8c4c9a771c4c6d2477b87de427a22bc40d0445) (q (ReplayFast.packedGroup 6 0x19fc027418989b20622ab4c19325cd559e316862f06a95596ab28b0f0a9632a2ab2c5510a862c425cac5490a9e2e5219ec3f70679558e4988303128134662e28d18aac305d49e854f7875e0594a7b555faabe28d2aa5c2072a95557e6a78a3caabb556c45782eb1155556e18182f712b155666a78b4c81b7036c01051cb8636472a0c4c31b0311555ea2e80e2aaab311443a8a70aaa728d417e9528aaa305940b380a6aa9f20146954e7d87ee39f2aa6c7b703c9552e104828aaa931edc6a7444f8c66113aaa3c12302423ac2aa2c72f1de12ca62aa8b28a7a3171c9e881ecaa87100c83d4b298a92153c594433986820ce2aa0c5490a9e32a2a9fc18f0ac614daa9ec06d00de4b9aa9dc303166954e61768c4aa047430c81183d89f170b441668f8aaa6f20a42f155358c0a17e43804f21840e08347904ac18aaa153c56055338a9e2e625dcc219177154c6a99953105ee0c2459b5533946e28ec1788a32aa632d741798b3a9e43184c3008f20aa5f33bc1f190b4aa5b171c201952b8bc61f040f7552996762d3417f8a3a9b2b097c6ca55258aaa5492a93cd1703dd54962a78b0ea813152457353d38b8e100c9e951cda8124732a91c8290bc9548618182f706122e82a8fc5550e6d54761ef83e314d944968379077052e104c892551b8c2217fc3834e799eea4b947cb45238a4643ba66bc3ef0f6e41f466c8cd7017639e2a34c6f128d1546617390d51c01545e2d68da2aa2b43543a354678b5e519c852435f87b20d7c16f50eb8c5643aa87dd0fb04b5544e2c9917924a1541631c870299a754146698c94aa0b1bb4a82479780561e5a3e7c0850f9e4572a7cc06d034552cea5994f918ed506e003941aaa23001c0028112aa1f00f405346dba15e1b6c2cc550d875e087c04c828aaa17173c07994fea91f16e4280540f830e503a98ad3150e6d517e1d38428a2f717648bd52ff87e6103ca475197a5fe037e06f9196a5ff4bfc06f934f28bd5426327915e9d0b102474247c78f8e4d1aa49c4132925541e1139444aa0b1bac64655038d5e309aa0ec2111f014bfe06f941c8eab4bfc9c9875481bf094406f54f9883253e2a80c3e30e8d458e32e9162a2df1c4c82b45898b1245baa7fc6b7268d1d261f48748a737102c9cd9356a38b104c11e840b0ba634dc8e2837ea9fb437c16d5091a122330c3458c34a1231a1c84848e187f62382a7dc4031a2e396aa7cd4b307362c1aa16c019002650b2a7bc5690bcd53d61fd83d8a9e708f41d48d0ca9470f9ca5154f182aa3d02a77c5b7089212a2a56c2bd0ce651d631a869ca8d30f9ca34947c822300640098110a8db005c0088114a55f17ec3814cd38de2334a73cc67f0581383e1f3814b28da368a2bcc3ef28e90cc6020816881bf15e470782970446037c5e483e7295a0cc45a293431cf21ed483b92aea9b34bdc3da433184462f241f38579052e0cc45ea93431cf242ce85994b88663088c5e483e70af20a5c9a18e7907f6493456b839502960cc29a1c3fb0d36518c85d43318e76105c1fd829703b20f6418983e70f761ee440e87ed066a0cc4371820f21760afc15e8bdd0cfe02ec2d69342a95b037c5f7822317920f9ca5694a717a952b62bc94c31c1d037e707857929b2037c11194e729d61aa45ba8b8107ce1014a56841b0ff241bc3b085cf172553b6190837ea9d708f4a74c4131db1539e11e94e18826439a85fc405217d1b660638cbe81bf15e436c83fb077a383c20b94d9052e088ca7180df0436539c13c90e705be1aa408694e103360e1c9f6888e81bf383c2bc94e30db20ef420b94e5021a037c16094e921ce19cc72f86b90c9e195c1478387013a066aa74c23d1c1d539e20b823d1a6e0dfc873819f111d539614b8d0e81bf15e436c8e0f077a0434a718417023a08f48738e5f27da223c1c3819b01be1312a71c4170c12183c35c942e8db315e470782970db20af410d820729b21dbca7146d983b2383c20b8579052e539439d83d921865364111876f0db21a443eb8417047a538c87380390d72193c14754e5a9b21dac707857929ca105c11e90e721be538c10d80df05b6378aa71c29729c6105c14b823d1a1e0c7c8738e5f22a9539618789cca9c7105c0ec8dd707b153864fe89b313a228642e7840529bf22643b054dd802e002407154db802e038aa6cce0f29ae15e297bd07720de449236ccde30eaa441c10e86d925ed535e1f994aea9ab172c2e78cc8a9a70fcc3b39494a9a31aa43ae54c38ece4d3a95ec3dd2971383e70782fb2579427e20693789c1f530c3b794c30af2088c84f83fb11c253446208c4d18ae0f9c70794b8a9a3530c2bc909f0446534417b8c76a9a30bdc1f383fb11c2327443a87b520de4adc9f68caea13f530c111909f1882313463694cf87c2529a84fc2f7044631dc65983e7216e16bc99c887f111232ac837878b256e21d484f8da3195e32740a18b1309a215742db85050a0646948e05339a8fa436c99c489987de2262a66c38d1a02368a44cc891113238ce1968e32a997081c104828ca987530ca2f546982aa51a2a64c6b10d5e317aa63c16d029a3cdaa62c03901c5432620890c8a98715e420894c187e64de2a5fc31f070152f620894bb87e6109a97ec5af25f952e62029478a96f1fe4a5ad06f26ad50e62ec91d28af315e4a1c54b3871e0e5458954ad871e) (ReplayFast.packedGroup 6 0x162c2c887d71c8200ac68f8e8f0e423a4c42e850d2422205c3cc808510be14b40d68da09a3f00ac044827d04f23894128873f0e7a1ceca82870104320d4426f8d7f036202143c9910524e61104743848f0d491f5e044827d04f2389439e873b1c56197caf48e928677022419d8e2b0cbe1f5c395872f0e4a3a04af38ea88faf022419d8e2b0cbe09e4aed8e308677022413c95ef1a46022413c833b0fae578c75547d780ae0224128873d0e7618e43eb83511a3e4a943c991050e02137caf24d1f836206b46b0837b0e4a36223ebc73d0e76541219dcd231c9a0cec0d281b7036206b471e8d731b3613ec893433b9a463934320805704a21f5c19d92108faf205c3cc808525961b2c0138d1f1c8a35cc1a887d68677022419d8d9b06f6575a19dc50d0e7a0cec90a8e509a47022413c861890bb1cf490a46198e5657ba252c047253d02266d78d9501121294685873b074a1da2252c089278a129491186cb0fbe0e1402a80250e7e1cec30c871d1a6a348c74d4619894a488c128861900aa022436486cb0fbe0e14012885d2be6195c1d090e90fae34c2af9c73f0e763f4469c8d238572509a42ec73f0d720b4c7514619a4461f7c1c287d9220a129404482511a4621749e2861900aa57b40158445254a1b2436585531cf6396470b8e76abdb39343948e3cabcb186c8f8485d8e7a1cec42e845f1cd21ca472c4d2388de488c3ef83850fb2441402a84a50e7e1cec2328e39004a1b2c01591531a463984247863505721a92911c4a504a2015491153c58e7a1cec42ec3492a09129604482871b850b4e39e871b0a1a33a2044c0891b2a0a42044c669040e18bc9a884a52bde579439f873d1c5618541698e390056380c0ba82510e7a0224386871b0a5a067c0c98e59036e217446f93959a8a3c2e2e993948113380c73680890fbe0e1469584791cb10b4e78582d304a24f14af18e18a78b1c4c67442d384a2385472f82d31d453c2e128873d07860f2c39d871b0a1a33a4aef8e1899d33c2c8c244a5abda36541038cfb0c5e12941e583d10ca20dfa252d35119e633a49e28d070c9a018c128873d094a1c6a9e2c3cb07a24f129a8c73f0e7a10e49a855f18e5e1cac73f55e78c761cf439d95e6abb71cec38e95db1c5e13dca9a55efabc638d2118c73b0462576a169c6af05a557b66ca8663052157ae24a8442abd31c843938e8f1cea579e27b8700abcb0f441e5837cabc70f0caf0c3cb0e76577e21087689d5f38d43928eaeaba75754ae98e20abbb1cfc8c355db8e4a1c8c7104d95851209ec1428d951b8557462fc871a9c571cfc39e8207086e18ec30a4d959b2a389e39f8e270d92461c7154e2788721cfc2ca873d07ae162c2c182071c4e458c30a86592ba1575e3928e50aba31b243928ea2a1d31b2474c4e278c6a18e4365872b1d35365639f95d10d7e0b247138d9521d2575a6cac72b0d9636547308e690e5e39641e78e709b2b36543ef8815230a143439586cb0e5e1c944478fd11d023abc1e78ea89c4f1cfc39d86cb21be38d471395d98ece12f434e55d78e4a3852aeac72f0e4638c2ae9c7251d0157463648e2b0d961cac74c8e9f0e5e39ec1e78ea685a70b3c16946198c36186472655cf897a4aaaad2c3f52b493bfe1568efeab9b1a1c03a55cb8d161a2454f47638f921d8a1b8c3cd06e1567e20285a12b3d57262a7859d1a5d571e358913eab8b0fb43448074ab870fcc86c55c181e254b2adfc5d7082207da939c02b0c42111210bc629042d1f3e15682670f9d485e1a49272804b009412e92169ca700a472955bd80aa097404151858c9a4612addcf751f06095c75e55b9912241f470d55b78b6e12a2abdd57b26fd56d62d88500ab671abc59355b18b8e178c3d98d448b03163c2c08500ab5f17549a64d118b8a3442569c5b70a01085e10b844695672acc569885b143956b606e82c0ab571a2c5d755a9a7ba0782ad3c5550bc945ee208917aab4b1d943ab507f8b62156483f4de787ee08646f355a38b5e17748809096a4274ffc34e873f242547ae8f581ecab43368c8f58d1cab3f0f8c6978d19109e216483e87ff252e1c8420d534186320e8c9a0559d87e64932944c5db0edd1be634792888d2b1a5437c875aa8f30f74a3c559b8bb656663b788e0ab2f17042a485e0ab2b0f9c0f141f1881607c2ac9c4091a3141b61d2906c88af16b422b4cfd805233f2ab9c3e12ae5503e1d4940ea9ab1714a6a52438812490a6a6c5b11a9901ce0198072987b18b461e53f987ce4fe2a17c3d3009e19fc1e082c29a37102c68d52ed8ba64bb2962c5b525894a6601b929899f350bc67c488d8b96223203ac5a100e9564622591cb004156261f0958899eb18b467a558f8812244a89ec5c5227a1782a04c555281156361f581e4aae70facab9558b801e0014074486184122182ac4cd0103c906260ad8188ab0f436c9c5558588063472ac1c7b719b202ec1fb82c3079a34faac0c6610c2955fe2e393d6aa8f213c2f14eb3aa8e3acc0928ede889f129c227557d854219f2abdd537112d344668885e2aaf317149bf5577878a0eec1aa413b827605aaaa9c2072aa555d6202913eaae70fbc60b55719cc638228e5c4d5239538260ec8e089a970fac6a5556f9a7e213aab6c3e103c9554e10582beaa77167c2ce8c52aa5354a4a9d83092aa554eea9d8a32aad7))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd63ba8d7b0e821d9a4c7c5af131e17942f1854f0b8627ca4c7c3ef109e41f498d89732b860bec4c74da7887210f42f285e3266615542e389e111ee54fc48e47759af610dc2f585ef1b6e36d485747158b9227f2292c3f1084d114e05f86830ee61dd40bf84530e2a14926d0c4050835367646982231365281e2a48a069b371edc83e8e290ef536266c485009b2f436c70d4d8b8f6e41f43bd84eb212d361621b843d0b6236146c4c5031b0f1b8c0a191ee9b0b10dc21e95b49b0710dc21e87b720fa1dec84b81430dc614222f6c5f11baa17c42f485ed1bae42ba6bfc67f0176486a273c4e709d247ba6bdc4371f51201630d880523e11f3e31187ce888f00d4314826521f6111a1b2c365245935de339867705c935ce5e2814d159935be0298029035a09ac0424d6b80a636126b0cebf02463c7a69cc6fd268134d61f686890b421d1a310c6310e96469a169c62105a534c66988f5d0a2a3ed2698c5130a223da229ec6230a79341e2148421101f0fd43b347d78b6a569229ec2ad04ca4572044c84f20c5018604480610096203c95883490a7a117c23884731c560f0c1e5873b1a0e577c3eb4d079ade38946768e1f2baa197c6fd925104c6493a3ebc72f1d2914f668384bd0112203c3eb806100960d2471584711cea14f473b95d30cae1b1473d4d078fae1cec698480f8fae0224030863b0b061cec2c8880f1b2a1414ae78d071a631d9c7414d07811201843eb880f0c7636542c185910a0a573c2388dc30e761ca442ec7671d55203e3eb806108e2203c42e8e24901f018423887d71a0e1f5c4074d078e56348c73f4cf39a0e33dc2888cf2901f203c7474d29836e36fa685ce8f1c4a203e3968e748faf11bc03046cf87de42d470d433b8e4e3a4a100c5552b3d018640787d700c2022419d8e391cba10bc310862f1a164a4c9e28d771cd23634401866d0c7e193c32886551cca39b4701866f0d9e08043ba4d0b80c2387c6988e591a1619443938e6c9a1701843eb873f0d8e1ae4732433b8676203caee8e8b0d8e1f5a5d8c0671761203e36587d780c21f5c730873b0a7a12f43b38e70900b2014ade47d781121cfc39e820708720cec3eb8e411d0e262431a8d29101e18540188e0b0c7e196474582cf0fc211a467d47e184ba049402a92828faf1cfc8c384390e7e16541eb858b0b06081c87486c90c6a458c7138ea3278a1f8229ec73f0e7651d2169c0312bd5018603085411a6a342c03085412bda01842a085910b061404685853d08a202241698481007a1f5c39486410e76361c918880322c23aac3b3921d0986495c6d342d385a6342a691c7291a450b4e16980611a471cbc71747d7811236541a38d610c6a35cc11342d38e52018603082d31a161f5c3958e208faf342c16980610fae348a255c4ab0fe51f5e03087d69a471cac71a4d0b8a7a370a30cc057004e06c404242d39a7208c66918dd680c335ec9e280611a463aaa030c2311ba635ec29e873f0e7a348c1698d0b0c82360c38d850d0a5a0db403080631afe461435d881705921862030cdff1ad6365c6c680611fe1360e6bd8d230cbe386432b8d7b0a7a348c1698d0b1aff35ec9e28d231b12018c6bf901d1b0620426c4cd830fb135fe0318d7b0c82348c6bf823a9b0744146c54d7f8d663a9a685ce411afe3634401908f22c2342c31f865f0cae382c74580631b0640da685c73d0e3614341b691851c150b4e29e80891b2a17e41b6847b05a633ec6c48e0a85a7342c70c826305a535ee118853d08a2022439e858b0b2239d471e8e810c824f1473f8d9b1af636542fc91950e35366e228873d0b22162c42f8e0700c63634401908f22c240dc8c2850d111e39ec6c1c6b70475358601e8347038e05bea32816e9a7339fc69ac6391ac108c669c8d3504621c746918d82846308c469c4d358a7a3a543868d35278a3aba6c5ceab1caa36346c54d95808e4a426c1d3c51cfd34e629e8e751a463a52118c70d04623aba69ace950e3a3aaa681c6af13ed14f623c8d030c5e14f46b08d351c7a39fc69c8d7b25261c847104d398c92015c6c6880322c21c4c22c4d358a7a1c7c681853d08f21c343178d610e4e47d440891051c9a38bc69a929309d2361a69ac02b24e611046c1848f1a6914f623c8d030c5e02246b08d95005614f49008fd11d023aa44c491e91a721f4440681251c2a1e64ade4d9588a21cf42c585911ca2194442f8d891bfd14f63178089240214f26c4c25d05a514f633f84790c5e340c044866d0c9e1b1c29e4d839d3639dc38f8fd09ac3022439e873b2562358229ec0891c9239ec74c8ea3005618848fa8811220a14f46ce8e9f2562360a681c47d1a0535ce1ea83c326b1340e31780891ae6340c33684790ca233dc38f8d069ae718bc044873d0e764ac423c8d619fc61c0269ac73f0e761a72698ce711a4717c439d87668fc31c7474f46198fc208ea19dc2070c5e4d42044c33b011209e413e8207101e18e46e186191b9d347eaf8885d9c5e1ca4710433b867636ea407c73f0e7a10e4ac0433b8676365404482792bc6342a3ebc3c3079617c421091a08677022413e833b0e7e1f5c31f86451d1608f436147d7811209f413c833b1c4a015c12887d70c7218ec7478e410e421cb40158e931cea2174286852d2422203c6d047d7811209f413c833b1c4a015c22882510e7a) (ReplayFast.packedGroup 6 0x10ec21b8905063a24a43fd87b703c6077c4bc859b0b5a02ec0b489e909520c8c34d8e571b3924a630686070bfe184417c841b283e265c1ff8929061e0c2c18288d312a225dc085823d22cd25e621689d1015628641f08157087610dc21e8e3f03c6077c505859b0b5a02ec28489e909521d2c7a2442d885a25e44cb83a505ea2542216c6070c1a10b450c83f512f2265c97789b302ae007c00686bb0d6249344828169072a3d32216d2ef136616bc4bc899721de21fc837842c92f317fc00692ef1c9208b44a889b307ce055c6be8a190b5e1bb485b888511121fb43c583e503ce25e405d91649afb26cc4a883930bfe003411686070e760fd433686671afa432c7f5821112f135f63338157003e00341d3830102d225e47a38d7d052e094c1b28f489c93103c71ac3a51a0d369e1d584289ad7101473b4a11873e492a0abc157120a28440a589b29423055c0a18e35038a369a3bcc3f11c91114e1fc8356838b10dc21e86fd0b7214220abce6108a6274472a85410286055c05081cd02ea158c2b48a11141613240c6892908061c4c3bc415782ae0e8c4d941579caa072c0e28e61023a06942ff8439001a1844191856914161c1c1d486f102ae3b1c7d98f6712a208b46b58f7d1fb2095c1b68f8c9cc336747308e549cef0f74a5b94b89ce31c4c8698d449cdb3f9412e8ece88a7114c46991970ece39a61fa924c88a739542a081431cd2282c0aa89b3075a4e844cb85630142114c50881cd05ce1324389817526f539a62b48e549cc305542b48a0a9cbb10ec21b869b01ba43e272acda7028639445058e5502aa26ca72ac6070bfe10e421b8e611cba0ebc72a4e658bb254fa72ec8d3028617fc30884371cb939860a185ff0c2210dc72c88d31cbb367411181551416141c72887029cb302840eb4e55814219b42404e51886e10f4726c5b90a05269e37589a69c930c641cf83569c8b0c641cf840d06f939064ef814d019e239a71ecd4f1c73440c2f24e359416053448249df93be053447b4e2f881244f24d3c6ed134d38ae1ad81c906a938669a3910b0f6936d675c95ba9a13228c46391471161337e0a695a8931f1034a5d489d8e1a201e83790ce8f671ecc2ee457b8f7e15ea144c28904590f2626184bd1c320f24463898f0b6a1cec44e43c9879211f44c7873b097a201c00a8db519be43c46844cdf8c1a181c35c873b100e16d400a843b087a006c2cc85d70226337c7628ef5023e3c9266fc6af1c162772403c015001a201c8c88cde9c53181c2ff866c9c33005400691910099337e8788ea519bd280e0648ef2931f183430386b90156280c357898f1c31389e2ea85348793130c1e4860d0bfe12f4713869d1c5226f44ec86871b8a270c30686070d721abc82e8e99100d38a625e830f117a230c46c88c707c6380443f906f28ad389e1e484c31c521abc7134e2993860c3c4634e278c1a181c35c873b1c333f5c6e488069c17031c77d43c99c160f24214496b8d0e1a244b54e1581e24c821e4ce0b1c2a10841e483cb100d38561e083c3100d382e21c8015001a10dc24084c3074e0e940534e079a623d7a701c26904a640126ffc5d50a6d37ee20892b89bcf103c8b34dd3802a46026dac00d0036038a6d3c0ab1431366e15592e09b2f0b7408a4d8b882e4f8a6c4c2ab1e19085e01b82169b0b10dc21e948e9b0702ac50149fd93be154447b49e1882e42024c7c60d0c0e1ae43578dca913b183430386b9098610e400a843b087a006c40385991f6e3f5c2eb84b302263caa403c43b087a17ac2f785988fef053479c47e39b2e1dea3bac31907ee4dc238ad5871a9d16f61d1956889cf080c10287e285a741bc92141bb8b5e1fdc70d40ab81560b4c0dd8a0b267236743ba83ef0b5e1d0430685ff003e0054006801b097e27942de89fd0d3a1214700868710fe22246e28dc70f1642bc3bd85bf097313943f942d38bda130c25c84bd03760b4c4ef44b98c221d040dd85ff0e021dd427386eb1f7d0b4e2bc88c8837706ec2b28d84837702ac00f8015001a006c0dd857d0b0616142db89e50eea0b4c44880ab0b5e183430385ff0c2210b44cb84b90e2a241443f888921261e2c4948d4f224a25da216d24313f906ee05581bb1b0610b444885690ab6241450892fd0e2626cc9bf92ef13a11e7e1f8877386320e7c69f44b98b5e183430385ff0c221c54444878b1a9e368c25c47158c1a181c2ff8611271643bc25cc97705ae26ca216c437087a36220ddc42d0375114e2e789fc885b02ac2ad8565085906ee0558d85037610b638a8a10837716fc0dd9055125106ee0cf9400815716bc06881bb01561dd421b884f0f6e41f46c5877b19b2425c70d814301761b8c33f9445097e23246f5898f061e271a0ddc7750376213c169c7b720fa336424a8e1a837716bc068c5e50bc616fc2e385c10b8610e421e892113ee15546da40ab8b5e369c44e87750b5e10b421b884d109e214488588350f6e41f46c585330f0e1dec66c90971c36277c0a1803501760b4c37186250cfe366c40188070a8215a42ad879f21de1b9447b89e1134205142e081bb13ba114c4b580d11bce02a40558947096e12e43f9839d0d8a145c39b41bb8ef6051466c80bb028622742168df1017a25ac3b98de7024a05fc0dd89469b77031c9854db5aa7e23e26d3c5e30b7e369a6bdc6eb2b45)) (q (ReplayFast.packedGroup 6 0x167c0688e5f0b8a178c426906f22160b9c458919d01da4d844634113802a044c2f681570b46076405588d90e7616ec85785c50bb2178c46388cd28b22132089c5ed002a231c0ab8cdd1145006e1da81e4802b034472f8439002a006c4308113092a46746a08db909663722430c1d9092b125445688610e76237c2f681570b8a034447c85550b4626ccac989a305ae263246fc5ed02ae168c2f681570b8a178c403c807109921862f681570b8a12544568e550b46360c2aa85df109a41bc866449591ee21842f68157115a27442d188df0aaa12542f048ed881a25aa46fc8df257e23b2430c8ad120223dc430870d082225bc4b04973909a41bc4aa496f873e44ca430c41101a20fcc00f8015001a006c9bc886092c317b40ab95a7109a213c83787b7130225562e282e692031c34389890091ef03441f985ed1cbe103c14b860d11ee076421384210ece243e39d836491ef397c0688dd32339239e20794c101a122d620495c6915b5674068460d881e439a24ac84d20ee41bc0688e5f002a006c089919d1a1212544908e85131912569cf9243122510ee2f685a302ad10962e285e281a317b40ab8425092a183421d85a301a2213c3db93f911ce22d445683eb03c638fc0a181c51191239e2f68157084a125430685a301a2213c3db884d20de10ec9e793f912c2168c487896f12e643740e283b526391836473889f27b623e221dc5ed02ae10ec24ac4950bda055c212860d0b460344426884f20de1edc47b88e727f225840e2814312de078c484c3b521b923de2f681570b46125421280d1109e1edc25f860d0b460fac0f181431ca215046a78e871d4e23da068c5ed01a2055a306c5a30c1a17fc34f80ab12fa24244aa87b712b7213cad349559a9e56344f780bb12a924963578800892b12fc24a490f9c7e0ed41f590dd12dd23f61f58e3e892b10942f68157092a27f4006801b01d2007c0b5860d0bfe1a8447e8f3d1de63904067897291fb23f42a8868b12e523f634588e6892b17b40ab88fd0b8a1044006801b01d218342ff86a10b4610942ef884f0f6e243c24a892511ce353c47b49258d5e249224ac01f001a05ac72f84371dea3e9479f849513bd24962d189dd13e625bc0678cde921f397c7e68fbb0ada17647518f5c91fb17b40ab85a3084a2494426884f20ee41bc3db85c512b6243c2058d4503da1c340ba896b11fa26824b5c39f250d23f69fc947d11f9256e2f6815707fe103c7ae913e924b178cae485c71249251e4a38fed04e23b324a3c26504ce3b5a499c40b1a39229ea0b884e90db21b4132826904a63ffa3a1c54f140d10962128d570c0e184438d8411074e0634802443b8b8a25aa212c9470e8617b40ab86070bfe19b4a28895b12f2103c1fa83a7084a10ec49988a70b8a03149ef95451dd510ee30385ff0cda00341158157237611ec4bc9451087610dc42a874b21f213124fbc54927bd256e71485a312b6228c20388b0928f251c4fb87430bda055c1ff8e298b46256cae388b093ef0ec44fb84209b3b43bc2a4878493ef0fd43a185ed02ae25e46ab896b0156170450a497992f2171c4b5c5a301564f5c6ce495b8b8a178c426884f20de1edc9f382e712b5251e4a3896a93d34bdc891494787ea4ec23a1c9470e8625ae7f59306928f1d0c04f8015001a006c1fa93b1219212fc72747439cd212fc05089f712d617b40ab89e90bfe003411586111c523a5c2a085690bba251c380884f1c5641f4180874312f927de2f681570b8617044e88d5713ed393e0748e4e9c570fc47638e2aa01b104472f810b05ca453417183bf06d61082802d44b24993fc62aa85e09fd717b43b3490f923a353c4874fe588121adc07993209f1b1e143a34e9587aa3a522f6c5ed07913d7635886af131912ce2598921131a03bc4634f4d907242aa13fc3f304fd3d26085940a9e8f421cac787609e3f0e9c8654ecf8b4644f2763c3c5218d212e42584b49d730fc45084901887210f448085d9033e14fa757c98111d93aae2e28d489d53466ca5d4ea79c724fe2752c0ed20e5278608589e09d47042c8404e9faa2a421a4d3c3bf06d60b7a4b5c96b12fa1a2c4f74955887610dcadb4743934e1d0a4a3c933128e45044aa46f38de6013a74cd54d109d3a5603082be9d17102c89e4e878c1a17fc350944d134109fe6f3827f21953a0e0a684569d030fac15781e49cff01841ea83c3057d1f9621c84371fba3b2c7d48fb700561f9273bc3e31c0139862d189b29caf561483c941e9cab02ac4844e49863250aa4cdc0ab13351f163e2841a9b3b23649f3897c9afb55244274bb987f6441a50cc5550a9e23f24d0c9a11a9e25824c0d3f91301282e991884e93d316842cf89ee93a3170c2e389209367177c88193f8932f3fec129900c92f302ac497487790ee1ce24bbc48525f12546030925c925310540c69286920b16a437890ac91a7078c3db87fb1b41166e3788f40895351f4216c83309dd0c761c98f7482af055c30686070bfe10ec3088437085a27441f080ab14320c744828d9d11a60e3c49487fb0f6e078c0ef88750b3602ec06289e909521a6c4bb4905885a27440558a1907c2055c30686070bfe007c00a800d0c22006c17c830b060a265c4a88977013e39744f285ad03c61edc3fd8929071e08f45dc89b2863b10b44e880ab14320f840ab801f001a) (q (ReplayFast.packedGroup 6 0xace15982b707b1281e326921122da56f24fec09b012200824f9c25d23b127be0378d9693bf02b4020800c93bb195c883867302e51a963d486730dea1a924a2c05112890c5e6ba917925b504d609a83170f5606024ecc59d0bc1272e44888970f6e1f244e549d190fe222483b878b139707bc434c77b10d233623d6c5d50f59036e0c3819101b5039609580e4801b003484149c7801a45ea4e1c00d2b2126f60068e7c936f003491049b3801a408a0cdc00d033526ae00691549347003474849a1801a45624cfc00d19f1266e00691e68f5300343d4419d801a06720b1c00d02c5263600693ee930b00349b64981801a46324bec00d228905ce00681728c2b003430a4021801a008211cc64300aa09ac11c80550c3a09ac01487d90fbe44a41c28215072a02124bcc767232d25ae023925e851300f4144496788864f0c22249618b4217147c6493980c214442898df506f6364a497c2d310fd248639e858b0b22217cae9491da1aa351248cc041253118de39e85830e76164438186a70c6e140a489cc05019e31f2480c9010d121a1c600490199061a2c60548f980c223e4676826519c923e6030826704e2377a47bc73f0e7618ac34e48f58c561a7a478c0551ca5239e2d795888d870b7436148df80c236aa46cc6af0d623172466c73d0ca21c6a45ec3e10b4655fc0f247cb89a215642804743829a0782308c00d05860afc05687ca80f30a5c687841307b234dc027806d0cfe01e415f45ed801a104c14b831905ae42840ee942f28ba0084a9e8cfe8a3b0f341df835281b7003406a80da88773d6c75e81a71e6d10e621c8acf071e2b3221cc39507362f0221bc14b1ae502aeab280aa82af003431a91e680f3003403c804c801300248e440d183ae0d840e740ab995632bc2a38b12803f007c760825d1f0d007e13a825f1d7500561d19270801b10ec00f85ed02ae02ac4e885e3109a41bcabc88590ffe00343938494801b17b4006801501a1003600f85ed02ae02ac4e885e3109a41bcaba800d0ac617b40ab801f015627449c08d02879314747d540ab801a10dc05581570ace0f22055c01f01560f842d18439001a34bc426885920de1ffc30887e52af252e420a818d07121c3494389b68c23007c21c85a3086e34bc42787b720c2050c00685691ca1181e2d1843d9a5e213483793808873150421b81d9003e0f84055854908721cec2dc8d851ca242bc37e81430bb226ac85990608873003421c843d1cca28522ffc415031a0e8c94344378bda00349f68437082a424c0c6857d02ae007c3a186070c221c6c00a87e507120e0494383bd2a36357a21bc5ed02ae168c9f6801f002a17fc30884050e861dac3808d191fb61c843f2401f801a10dc00a8439087a007c73289cb0bda055c30386110e361dbc2a4916e886f005421c843d001a007c73289cb138617b40ab85410ad2227c4e3401f802a246400f884d20de10dc843401f802a24642e985ed02ae007c25f8d511379228e08593e4913f1c4c255c5cb099216742ee884d20de20d43ae84ab0a3d007e2f68157002a22f42d185c50bc62134837801f12324fb44e584371001007e00a85c50b46178c4269077003d09de37585a71119003600685ed02ad07163fc941e803f4e7c4e1400d802a09dc00685e5109e1edc00f889f11ea1f9483088a30286071244fc5db002a4fe444f8e89133d007e00a8277001a02ac72a889f13b100362a0800d0aaa3952006c01f001a39446c286fd02d123262aa889f87361f962d187e484ef168c13b8a19119a0f84697884f0f6e0c3c44f8e3f1191233650c85db003e00340b5801504ee23d44e388bd029a358c79c856d002a02ac4ec873b0b4617142f08d4927be21344cf896727da0b5c83b89191d0a2612463c3890929230e0858417223122c61ee838d083522b620b930290c34f4c168913c8fcb34bc259c8590ffe12561f08da084ef17b400a876f04ee028c72f86070bfe19b44308fd6886f005435789c284ef09dc00a84c3092a047430386110e3622b4286876f1cbe10e421b8fd71f523edc76586450056015c90888170f3202041ce808284ef12cc08e8439086e1f9413b84808fcb181c2ff84790cda3f0c12887e4915b005493b48a3914600541cd8395133d228e00a88f5071e23c213bc0150986125472f8439086e11e43b78fcb1fae3ea47db8ecb1f4209dc01588ac8f2f09ac3cb4495892a10e421b86070bfe19b44518480915b015c322811d086e020c3c98791220a458422c850d0ada3ea426f95e51f95125624a88a38966397c7eb847910c31b247e544b38966130c0ab44b3802a4a2224ac2511d2e0a0414383c9023a218400a84b3092a23d2430c0150edd12ce21c84371f523edc7c88ecb1f02018c1828e9c892b00541e481570aaa03463b78fc2802b10ec2f68157092a27442f1884d20de034400a80ab125e0b9c68d899a802b10ec2f68157092a27442f1884d221641bc00a80d11cbe3974259891d05ce244c8ce80ed26c22482259c43b0bda055c24a89d10bc62134259843b0bda055c68d80d0896741bc7ae8f46892b17b40ab85c5082203441f984210b46178c426884f20de1edc173849507620eac4738eae892b00542f681570b8a168c2f1884d20de0b9c72f86070bfe19b4806898d12721abc3338fc482271d9ca5e40158bda055c00a81131186) (ReplayFast.packedGroup 6 0x27aa6a0c12f0e921a244a9847d299527fe15782ad1e0104be3a489ff1cbe10a41f8812f1a823aba758c14b1cd93abe30082090c26081c381897f12620ab47fd4d418412081c74b8753055a3b4412e8fe6825f1804005801d0c26081c097918b0e06350474b82ad1f0135061038ffb1a823d5a736c2ad1e69397e4ff84269a830ab46a049ff8e92082c10689ff07b227fc210820704125064300800b003a184c6d482ad126241a4097918b1d2e1c0c6dacd411e8127fe20f89ff040e08246da4e5d9cbe366e3768e5c93ff107caa589530d1224c24bfc9ff1cd924f608582de8e93013c3a490c284bf3f8412f8ff285573fb41558f068e931d2447ac2510c12180410482070cda457a3a4c3f10c02184c103874911ea24f44a989310e061bb46cd48f587e23ac430782090016082c30982070032532c757946b11ea03840948f991ef63e247e782df1e460cac166897e9d630fc4005801d083e462c75d89b512be3ac490d4d9b9b363df275dc6010c261c0c10391b88e930fc4104800b003a081c3a4895f12620a2c097918b1d7623923a4c3f10412002c00e82070e920a2c097918b1d62486c4838ebb13693ac63078601040e3ac275dc60f0c02052c34f8f3c8e930fc41ed893d12a616bc75d87bf11161bb43a44ebb92a616bc3078601040e0794758c69f1d0d04be1048207025d3abe30788f50c26081c7798f991ef63a1ca35895f06563f3a74ec00b00260064070804c9d33082c10683f32aa655ac1ec48b391aa1bb44594d438d360fecaa949ff84ce094c76948ef82aa23ba27dc20900260074106940703450ca67c08fa1065213ea4d1c09f2a95179e20287f920de43744ff44fb865647ba27bc175289d11b61f394cc8223047430786010412002c1068207003211b46a181110dc613dc2f3837d09f60d541ac83f907e203840df8ee71dd61a7c77982ad1d3113ee6a184fb0bce0834104837f12be268c9f6922a9347268c08e942c93470bb44bf45e789f604443718d43040e1034abb899d0606257a27dc1111a8611b408e800b040e00640708ee706563baa27bc9a31a86552a088c46d09ee103420a8413023a0444104800b003203847748e9d1dbd13de7578d4313460944236811d0c02002c1058613040e00640708d151dce344c77592d509be179c27d84f71dc23bb4771862924c2096a2f3c46d023a002c00c8eaf01c2344c10586130c0234544d18d43041a08241be83d925aa3bac77482071dce3bbc7588ee1065206d42f388ef11ca1bf48ea89069d63137c1a784ff0e0a3bb40df80370c523ac4aa791f09d5f11b408e800b0032038477b4ea38d1226d274ed55d059a260a6a1c11d0016006423689a307420e941d480e11a853a5e4af86ed12f5387647786ed120d350e005801d02d23b846a08d4302960c0c4794d43860626726a0c95f029623924d1c9a3061a24c24d1c46d0416083417f89a31a2a344c1818941081a0f641fa83f1127a254c30086130e061bb477b49a3823a002c00c80e08ea724f4376895288db0314186811d126211b41d083a512be25943a98d41134650b26a0c30d126211b41d2955b12c9268e9f68d6b12e91d4e08e84132ab911b623682fb12b111b61038d411eea00bc1048f831b6236cc186860f0c121804309820d0592104c4d1846d0fb244a4109915d1f32189c7ce87530d3d11b68f182351f26190c0928f9708da3af26a0c60f0c121804309820d040e0e240628e9d1a82104c6a189650d3e0e3c39d895f07f2268c1aa874b1ba9350e307860108420fd434f4d41818a0e24104820d1a8224349f6841524560dfa6a0c0c512b204740f480ef022238744728e9711ca35046a1800b003a103486183f102d2257c0a58f169c3b081c062895901de04740f481111e3235046a183891d5e3a8c4ba8e1d0f861edcaad8965081a430c1fa83f112f6257c194877a9d5f04740f4811112b203bc10483831e52064c38989749d3b03141c4811d0412083474e837f081a104caae89649d3b03141c48e9d0c12184c38d8ea38e1a08241068d0d121a064c78293cb12b13a7606288e50712002c00e820d040e3a641ca895f07e20d4c1aa81430dc605ac8f7944d12f53a664728e9787362592748c689120d3a1e15782ab1ef539f648389b5071a275272fc9b50de2283272ec6eb1349395e12883b28133026410d828a9cab1bf493546538ca64862729c23d22653946728901f0e3e40ba728c7210e4e4142727d5cb14c61a1c5364d7b8a9e35ea720c3b51d3138ae172899b05bd38a6ae1884e9c330a3443689308f530c642f6873d00c23a543d48354801f003c00280e29beb10449d54d179a2e07b26f9c31907460d5a6efc5ad018e56226e9cf9f1f2a1c8c7cb4dc9882e21f26dcce1910e91be614f86f89b5705f42a593d09b43105c08581f29b2f18b488447c1a73e1f048314d938a96178244fc543113d361637884ee832f13640cb85389b07152c6924d73880a0e6c3ded3570f7a12520abc29702ad358e14b911902af0b7c86081570579234e1f088d29abf14146f985009a5f086414b867f20c934762028d0987ba16bca664d0380c23a546d588f704d2370a67fc5d710fa00340fb4cf987360f8c72b4ced8f6e41f4853442d885a078a672d077228d337e1f0839b1433340471f4a15880a3462254c5a902aa12a2136c17d04d9)))) (q (q (ReplayFast.packedGroup 6 0x2434104839910bb3a8ca0f478d8412082c17082df0d523a921efc85d0f1a01344b2820b074204441ef88ab1136343c4b480ed121a25b4201941f0ba241ea44dc3a112be01344b283df0f1a2564200841b0ff241dc8378d6b12ea4fb4486886d9c460b44843478d87121e344728111134622aa3c6c39b009a2592188c60f0c02082c10382bd0622554a3a4c4150776104c30786090d720824009801902361d242f3cf8b0bcd1d26384820b040e262c3c68911210e1d244488d43057a554c40d8987017619fca5547bd8b5a56223c6c6af13151c2639d840d1d320132380c5c70f1a3a122f3cf1b059e3c922c0c30f05f6260a1e0c3e710e90e1eab1830905fe25921adc3f91c1108061f085ad03c507f635891c281d326741ad84df068626bc4da81fd041208340748415040238740c683870e1a48ac1e084fb8ff241bcabc4201868626bc10089b481d30d6c26f8343135e26d40fe85a309f60d0c4d7835b09be26d40fe80e908063a5a27dc7210e5a28520fec5a3113607f48f78e5f10fe2224445907710521ffcacb89a90782245420185c71b5207bc82f8059026627421e0c209041a10540cf88c706f90d6e1a1835b135e26d44d2854f2b3d0d6e00e800b02e2397430086130e1253c41c783e1141a101470c43438016007427d894b068615640b5835b10da156472e86010c261c047a0435b8782252c27d83430ab2236c30086130e020074005816b041a081c4b8835a8783252c27d83430ab2236c1c48907080a179a1a1c343078216043de84191d620eec75d48db8c02002c00e8613040e05ac8d847bd8782252c27d86010016007430987bc8b030f044a584fb0c02002c00e86130b021ef6381816920fe3974763458187820d0c76643c18686252c27d820d040e241c202839b0b020f041a981430f7a0f84105820708361fec3db8ec103bd1ef620283e112f6106c6a587fb13d61edc0ef80c5098223521e0c4fb12960d0c483839b0b020fdc1e0897a8b03241c300800b003a184c3818169136a41fc0a58e5d1e9d0f061e183c11296241c1cd84fb080a17546a58a1913d628342d984d10b0216621a1c389129613ec300800b003a184c6cd84fb12960e241f089f10686241c46d8403283e54bc70c87fb11f61b8c4ff45e7943228321a1c40509f6179c1f0838908361fe44f8870d0baa248c2688d5512561ef41a1834520fd248e1f0841b0ff241dc50c894b0c020824005801d0c260834103816b0e02248c1ad944f07764ad24f8d3ed09f5179e27d85e7080a0e241f0841b1c321fec37187b720fa1dec0a1907f26320f8420d87f920de27c42e7937e8bcf10142f349978dc6265a2f3c38907c2179c20d497187ee0d0c1a2907f060a239496b89709b371c0c0b4907f1b3621b450685a911a5252e27d894b07460e2430086130e063b5c72e83e11dbe283470c83ff08064f8c4914edf87c23b7c4da947d28d21edc1db92a69dbf0f8470c933907fe100c9f189149daf15842ea85b10f9641fc0e0845f2699252e4a584fb0ac2180430987030c121804104820725ba19b442a4e978b5e0f84103841b1c321b3cac487fb055e335c74b49ff8f6e27fa4a5c94b07760824ab484fa9da7335c3e14ed187524b72766c3f71d61366e6cd8ec790da47ba760c0bb0579394e1d08e529d770824105874928420b82758c20d040e3a6e1aa8d8706a5284e0a1925a8f7b10141f0820d040e16bc70c8f0311a513ee20286130c121c6c104820d0f7a0e241c7838306fe05d427d83bb082a252c48a89a926ae41c4a27494b841a081c74d47bd880a252c3de8a12929710141f0820d040e16bc7578e1911a61b8c376814313520d641ad83a107ee252c17e89749d5f10143de45818016007422494330b020d3c0b44ea38ff23a7683b906f1c213a6e1a981651e413a4688095969cbf168494b4e19a13a106a50cc3e1143138467119437210d36d62a789d88ffb54dc3fe4da98b8e15546a0c5a10bc127fe3bd8997828641fa4b4c2090416105c49e43df87ba0f7c4af48ef8b8a1d82475d3f911d522ce2a889d890db21b447788fa90db05340a589a490bb552c02680a310ba0c3c18288aa90bb22e418389648ea70fb4ae647498e92256418289828e930bbc17c8964809b1034026412f85a20b3c79640e98dda2452026c04d0e760f0c8fe80e925de1804026873b0c1e1a7c09784bd1cbd04be30086130e761c0c74d8307098622ca074d2ef0c02184c026873b0e06183c4bd8e9701d21a7c74d8687097a25a2074d2ef0c02184c026873b0e063a5c42e40e18146552a026c0e100160064009820b041a0fd41ec804d01d212fc74e40e18c02184c3a4812f10da265c6d483f1083e03843818d410ea63a447ab814b1d451d4e6a08e1d0d123aba23bc47308f6141a070c12f10da36a41f88d41132e1d2430082090c26081c0e583b10e0603843a98e5d0a0e11dc8af40e18c02184c381800b040e00644ff80a101c136a64cb8749041608341ec82071ab30ab46d44997a5de21b409786010412002c10580130c2608344cb83d9009a3a74381812905be503474b8e11059a35624cbc6010c26107c3818e971a82265c49883b11b693506005801d038e05a24cbc209040e265a436c12f10da11f410482071c3121b66a08207041221b412886090c0219b2757c2071d6226d272fc6890d16) (q (ReplayFast.packedGroup 6 0x458427c844908de117c250849f1f823ed477c8fd1243a084c7b481c11efd13e6013852b1fb21ca47e084f92556164a039c0730b27020c7bf444f809211248a54073804a3be425080270a564aac0398fd884733e7c331807b004e113c77c823908be3ed402b8dd904f23dfa11ccf8f052208e47bf92b10b25129e7b489df1e51113e2278f9e84f3009c31d823704f23e7a227c027094214ac2c9427988de24ea11bc2791b2907fe70b8fd080e713e4028c7291f8100ce0418f8e804f11c47e480271efe1b247ea864d0c7611c47e4849f08de19cc7e0869d0e523f743a58fd8804f009c794847108e60c5c7e88ec901063e3c7e480331f6a015c6ec86c91df23f54056812b13dd00ce0418f8f1f9208dc33082dd2355009e23080271efe020c7c784711f9209a47a1803300a225146ec87a90f263be47e891290c66129c22781ff00e60a947ec86a5046d1ea623883178d963f22013cf43062e009c230464d8d963f4218bc31708c311cc764431788e23f247a18123062e06c40d38f9f1ed20dac7c78d750fbe0e14ade431784ea374418b8f8f0c9a3ed448a846104f21ea47e0464d84ea0c5c7c781230d9649f47e88dad1fa9164e3958fd8846f1b247ea408381063b2411b84691f69020e0418fc9046e124e2338fb4810708dc7da86cb01061b247e882c912863f52041c05504a6164c8478082846f124c11b862388fa3b2211bc4930c9a018c01482371df200bc09287e10c4623c41648fd119e23f5211bc0290926094c2388fa70c5208dc3c887cd100625148ae8d991e520a94247893e846f1934031908f23b208dc8bb8fd48927018c7e4861d09263b24017897089273f24364825312f638343e687d3211e45844058d75206e461423985c91f4e37b4285849309224d1c26487f492f73f244b8cef90c9a018c12989711d924b04041c0290c3a1e443e68083060e45724b8c61d04a625c43e688030d963f447ee84731f4e00dc03b850b042a0a9426f86f123ae3f624b8d08f23ee35d479448f191e245e4486493f8256039a49dc72f1f811ea63978f9e8f1f04cc0d481808643076c4c2942e8493104c9fd829705be09244b891190f520c84354896f1a1e1e3ca1783d907e624ec984940b27ca24fc56c8bd71ae62fb249fc97b159e2b3449f8ad692f716bc4bd8bc117922f1c202854b227925ee2d78d1d1b462f544bd8bd2930f4fe44bdd1031b0524fe20285c529bd24ee20993fb052e0b7c124832112e21e3ca1783d907b644643d4896f1a1e25ec49d8b47294e2ce249dc41327f60a5c16f8249064225c43c7942f07b20f6c88c87a90d5225bc6878403130e262c49d893f0ba61d848e1923b0b5e225c3da87f910fe078c3e4849519de04cc71181a900b2272a4c5c38f07bf0f7ca0f4987979650fc95e497b88264fec14b82df04920c844b8878f285e0f641f991190f5225bc6878b3b17ae525c5e0478f852e343c20993fb12de446435482df049225c405d80dd064226140ed83d907b60fcc3c782b519b2335c3da889112f6173ca4985c5167e4c245f0497b8826524c3ae87610e1a10141c0819516751e3e5eb8bdf17c616b40f284050f1d25d61c787bc92e3104c14b82df22321cf439f90df22f90c8620983bd063e0c844c28d6292df104c14b82df04921cec1fd896f130a076ca4e496f87f61cec2098297285e44d46b147a987ee1ea24b6c5a30806257e2e385550bc24f4442787b712be25ae1f082cc92bf06a4830495988260f341908e2a9297356402742b380c20aca497c55d1ca91d0e2d48742925717149c0492380c225aa482c15512090dc61e28370804b0154012491580c24aca488c06124bd243602a89f2920f00ec5d847ad8ab21eb20cbc5d9032d23ee206896e8f9716c43e544a587f234e20e0c1c109491a562dd869483e3174c0f846e1878e1b82144c62f051123ae3498e3691cb01846ed48db80c2379246ac0611bd1231e39d927a86bf104c1af48af87ea4b12017c02f1bc122ae3158cf48673018419c47c5875e499a370c3d51341182619086e08b034ac416043dfa9261fe2193d33306234ddc42642cd8f8a1782165cce5109908361fd869b2675006649790b680270f7c105820d0032004c1f995530cfe013c16587490c2504be0978f31059a402a165c2cb133222ac17d88d48597082c10380e987e60af405d95530cfe486a009c01907be082c10383112aa60b0483283db07f602ec0748013118e2752009c0e901760d0c2c082f708020bc430480dd00260e241658953134639f2165c0bb0412081c66c87b50f7e222c84b832706561fc41658f728c1323542d7838f2b1116064638998862300641ef867f0c1216043a483108b0319fc027820b041a184c188c31105f2160445746138e7653d2188c31107ee03a417c83431332264c1858e1b126e22243c588eb07520382304c67f07be184c05d88db057619fc027820b041a1cec30448dba4362752309c3df0416081c15e83df0cfe0fec4ea83f7133a4ce44e28e1b11121e2c3bd81430b5e368c47986130c1e180434e46138c02184c3818e46918f16bca458cd891570fcc188489b8416083439d83fb2aa619fc02786098e920f6200cc60f0c12082410584130d720b82009c00b0026007400c95890f7a168c4f243df809a25941ef8931070e0bc44558959009a2594498896907c2) (ReplayFast.packedGroup 6 0x142a290c5650abe150441b85210ade13e42d48a048a4315942af85210ba217344fa4521906e150421a843309f22814415850b8a8210bc21a814d09d913e621a843102fa1482235c83708d513ae2ec934c89c70fc48c1425f9c06097a270c555161912c6209823d05c221741e683892389114e18c8452894f0e142b98fe489470c84250d1030781127e2d58424892710cc21a87e6852b080c153829488eb15c42b7846b8e26147a230cd0103bd01d61f7807488ab16d43ad444f8082536c0b544438bae066c0fb401d806e0072215c413074a4efa1fec40d1a6e4f1c11e83cd0e1a534417043cf880a0f8cacf85a108361c9c39693172af10e1e0c693e5039a040c0838162870b10241a1c6b7227d0cae69e85511c710c862cf8424862f14542888f6c84f3042c171400b801625ba137c00b0641099e00589fc81b7002c06d42638016277212dc00b19fd08e600585ec8457002c308400d8016003210ec00b138d084e00589c28417002c36d419b8016066a104c00b1355081e00588c6833b002c0ce41638016058a0ffc00b13190726005898482e7002c4234111801625f2074c00b02e5038600586148043002c010404d856608aa00ec50b0c521e0a009d1f30ead002e47a820b002603a400e804d001627342d188f3041215542e28d191a921784389899d109a27241d093ed01ca245a005c0e1001607fc4ea860f0c02081c4b2869f0d123a1c90d400b840e226c4b2894b0e761d2400590c281c30d0c44d87491d7501360748209040e3b4200ec1c9009a0444109400b809a044445c89650016007410380e107520e84479899d07fa05a40a58e6d1e8a1d4479e4213880a22e42058409122e25a44c141c981d210140e4840b0812245ca71898283930ffca6040e9841603a40ff81c8841707fc02640e981d2082c38489408417084c4854013860a004a074c9531216082c103821301d22502109c1ff12620bac49b84130f1907fe152801281d303a402641c9926225041c382eb114a25a449b41c18b42418a072d06f20ee174c07281ec82571c4c012412399de21fc837938282031dc47e940e5a6ce3512042c4d10ab214e2041c4170c25020610e8de280df3b2c12e8f9080a71c4c9ab854d2629014611089b6806b01a401e863912a1009e02c80a9020100960378f8f004a3f243648fd50cb602047e886730d8600947e480531f8211947da86411fba17c404080271f4e0144764802b006a3ca44a281230f261e448b8910522c212c425695e522a6484424785a50992131494a80bb02610206012831680a700947e486c91faa01bc7c780511d9202047e8872f1f3e020c02981c0810700947e487291fb21cbc7cf806f1f1e01447648035004e3e9c90f8f4301063dfc31c8236810700ac15687cf0aa63732040c025004e01442a08e2c80df00947e486c91faa01bc7da86cb03fd01be0418f7f00a23b240128fc90d963f44037812502463be479480430572128c072406f804a3f240288ec9004e3e9c015845109021b2c7e88fdd079e3f643958f9f0be2201450384df09d614347a181c90ad901460128fc90d921b2c7ea8fd11fba19cc23d8fc10e523f64318874b2bb100d60128fc904ea09a41398ec91efe3e7c2158fd9004a3f2423d805080671d2c23a402f863e4eca012c623006a3e7c0178f8f004a00cc7bf862f050e24344408fd4804b00bc7c785930fbe0e143ec9105005e3e3c01a8f9f004e3e9c94982871e8636347ec9217004a3be201ac02f1f1e01540138fa7005609840198f7f006a1f643ef9105070a205469580851f8206940d881ad1e863da409b846b0faa3ed47ec9185206e18942e4844323e212142d284e31e9900d6249802f1f1e09848f14033806600be0378f43004e3e9c01a827d1efe18a41418ec905023e7c128820908ce3ed402b802f1df204ac3c99129010104ae0138fa7005625146b784a68103009c7d3803504fa3dfc31482831d92119c7da8057005e3be401582811f3e094429e80771fa20a94251920b127e3f544248f2880df009c7d3803505063b241408f9f04fa3dfc12880810fa60e1430c8492806b00d47bf847d1d92009c7d3812b1e86099c2338fb500ae1e5c12382391f3d00d601a847d1d92374409281231df23ca4021806f12210206135825a806b084c23e8ec9004e3e9c0958f43006a119c7da805701021e4c8828d8d1fb218b43e84239987a3f62109c47d1d9204ac7a181b1034e3e7c0e0c36b1ed104ae0958655004e3e9c23e8ec908f2119c7e08fb51a62015c1b58f9f04e2483c89b8fd8825704ac9498f7f0c46009c7d3803706d63da402981c1101a1e6423c8fc1035e099c04241c1804e3e9c23c8c3d1f8247a47ec412b892611f476480571f3e009c7d38dd104e20704037886b12463f547bf86450c52116401788111df24414894812b12310706794847d1d92015c7cf80271f4e11e47e081c108aa204440b91050f3247a467e8fd925623dfa0e0c1b700ae009c7d3802b095a12c40918271253a483c3c987911fb244148949161256248447bf85f50f9e142c96f84e112cd009e230802708e23f22039c627005233f4195826b2575009e01380730a563f64237805080e7009c23784a1093e3f0477c8fd100e63dfc137879d034a06bc2278f6880e701cc13c8f8e80e7009c3218263047201cc3c987912252))) (q (ReplayFast.packedGroup 6 0x86466b42a98f3a2ab421a8a4305524cdc51642a983762a8c2d7840507de232c68e85ed07361fe470c86cf11a642fc37486e50d060aa40a286b50ef9183e557879d155a10d452185d721264bbc30747df87360b323d4d31b220236d23cec5a3086a290c55190630d5e1e5c426884f10a644fc549906f0f6e219c1da8409219e079453c870d017641b452b86670d9a19fc18090f714d11e6e35b95748f3301d436395748f2f1abcaba47918bc61d5642c87ff25791c261f88319073e55ba37cc05901ea14f63db907d0a79183e51692fd150d17d63fc884d10fe106c6a0872d1cbd10d621a8a79211a2a8a29ec1bb07de16bc3bd81e51c0204cc016879a88670fc418c8d3f0865149e18c83a12389124e11e8e10886b124c21a8a928927149c55793350eca124c556452791964bfc5348475150e149c0a8d077289e054471145278b5e1ed443f8e811c35147e3aa941c89e31d949a744938b461f6c551446b9afa354221ac30b060a295ca758a6882a306ec376805925fa42dc8f78889026605443c5818119b23fbc3d544338f8622446a28431a89e10be386817511d9074e2b481d2837706ec2d18435086617149fb9546866b15040e841bb83760cd44e7842f120617b40dd87f920de0cd43ef89ce885f06ec3cc81bb066a273c21783a90616253a217c1bb066a273c217894f073210c423587f9092911ae0dd8927066a273c0d28405086a10cc83787f326fe4d5c2d4870d141e28243cb9438886306ec19a89cf085e253c1cc83e1080a345c24a90bf02ea1fe4354906f0c1e4dfc9ab85a90b5e16b43868a0f1412285c4f3855d01ca14ec66d8661284a1be4088442f837610bc4ca843111a2027c2358927211a27ea235c1bb066a273c0c6841527c6075429e8a0e886306ec19a82f7139d10be0dd8335139e0f84209823d0862234411189b1085e0e3c49390bf29e61aa48d14431837610bc4518926885f08f40dd8335139e0f848e2885d06321e4219ac1bb092610cc21a81bb0862240c19a8d57124e174c3f488970e1221fc2178a090aba0e9c6828165136242dc50b83f523120b9c4ca4335866a13c40dd8a0f0862240c23585270a8205d405083a703a913c60dd84938b5e285c0dd83f5086249344814475873e50f2218c1bb13f610c42498a0f0e261534867846b107611d2249c1bb13f61abc24985cf086210cc99790dc89270cd40dd840b0812249c7a48994866b06ec2178a0911a2124c2d689e709e2240c11189b107ce052c1ca89fb0a3e17d435788250f120edc3f58895066a20043719425141d13c60dd84f1141e355c493840b0f5113c60dd871313f6147c41390ce892706ec2788493104a147c4fd44f183761e62217c1bb09e2240c0a685a9085e10d4384882d0aa613b2384c1bb086a10cc3ce44f1881a06ec27890c7136113c62d481bb0de2055427887f5105a249c3848d57141d205e3718df2901b100cac448058cea441a3a2c71f0e8913c6217843502aa13c23fac42f086a183c96947e18bb206740fd47dfa8ae27ea3eaca0b0bc11f3e3c4889524851ea60dd85f513f51e763f987998b9e27ea3cbc19f032623723c9c5c3096d1e461c789b08f1b4f943c1c749020600823a8c417041207ca3a4c10727c11c862d08e9121dd1b6e38986da8e1310d421985cb0fe51b6e1ca87348d87050c3bc4527886a10cc2e588390a4d11ae21a84310866172c235460f886a10cc30746a590421efc6a746738b6a1d942f9464da0fa1edc3bd8997212d02162ea80848c8b1bf485d46238de23efa307c5d30fe506ee26181ba8a7b150431141bb8376106429e88c50b9e183a29ec4bd0376191429e89da8c8b06ec20285f48c87112c9fa4623880a188a31dc6f10951188e21a84310c4518ce389941526ad188e38993570b9650522fad0dd104e147a2b9c7e70ae513e620283e3073652dc20d41bb8c4613e46fa85f50986235c2178433097a06ec460462588124c8227cc4f90bea130c45046238bea130c45d4615906638fa300c7b72535147e2e7851e8beb13e425e86150c02359c33f8df51236247c2e785f48c3315942f94601886210cc4dd89c10b9e1abc30084b48c2b10bc21884330c2a275c4dd86191381185621a84310866185431189ed0b9e1abc25a85af0fe9188e21784310866188c6b880ed0b5a031c24c88192216173c25b4623885e10c4219892d0c3316ac34386af0b9e125c78784b48c2b10bc2198a010376276a29ec42f086649942d68dba8a4f10d421887130a4d13e627c840b086612f426189db0a7a2302308c6af264113e627c84c3118a174c21884330c21183e2188433118a22ec30794568c234214307c6af265d17b61cd849489f3174c21884330bda13e425b8601904a16b424945ed81e213e627c830f13821d942f645f5886a10cc2d680c7252915ce44893568a4341dc3e487f9112e507c393937e89f313e429085d3086a10cc2d787f30fce21fc4488573212d17b621784311f6e117c7d445938142073a2b9c71f1a8914862908a008a7b1abc70a45218986216c46b44f989f210bc2188fab08be3e8a0e9c0a103a5147e21884330d5e12d20ddc6870375142e1f192970e42507a235c7e708d513e62a0855f0ad613e447f85cd086a10c4389853d0a3d13e62af85650a4220bc28585410b9a13e429ed0fd11264dd2285ca050b52) (q (ReplayFast.packedGroup 6 0x20acacc8c9a90570aa40e08ca30b46418c426884f0f6e206c2e185a3018e0f0422b93f12292121463a867f0fe651342728ca89047208c9a3435d8302000e1ae8002829f154c0a748258b8a4f62179c82b16fd0bb634b869101c1070615482ed03820c1c61941c18382567447982ed8552070417682f3105a24fc207882507624ec41de83bf047a4e9a416c82d107620e499b83a9047a22e41f1830316aa149c42e838f180d22e66098b7f1be2524c3da484788264e4241dc30905fe304a41ccbab06062f4a419c307126120b6419893685e70704ace82f305da0704154830f266e205ca758b7e902f0c3c1868bd285e70aa417988170b5e20e417b8b651172388c3e18ed320fa20b241cc8471895205e46e82ec85e70bcc5e982f717750bce18482f318950bb6154893b10720aa40e08817127622f41764825861a0c1c5d542ed904a30c41768c68904b246c41d8825082241a448c85a105da23fa49fc2fb060e2fe249dc8172b3a070249bcbf905ee304a40bc2a9061e205a498c30f182524b617d830f1895249e1f381e48c47153c3114923801e463a48fc67f2469244607388f192223bea46ed337038123061f785af0d0e46a47004847908e2dfa45ec5a1081e431c212884f0f6e41f46f888dc8eff1dfc41f4817995e07044608caf102e31d485b8889105222f240bc8f10b420fdc0b285c50bc6213c83e8817212d23064608c1292332fe4a398c3e9077168441d891892372fe49ed8c5c9077171c41d49198bc64f644268df916a9245e33383930e7120b610c882c917322e45b280f3172123c6654954111e124561f687a88c030fb42e287a8893f127c300884e9223031c0628c1c83830aa40e0830f061a0c1c17d8cb117da30cca6b8c6a920703b46e448d791ae2d52443c5cf217d07060e0886b861e0aa214ac73d226906ee0dd8294804f06ec0134869837621a2373c1bb0dcd000e0dd80028f0306ec3c0483f837620fa2fbc1bb0bed1dfe0dd877e8eef06ec3bb41c1838212f44358b1b0b560aa434380c71c36221c40e9387164521ae435890291af4e7c61248d1881e0fcc14b91f9219521ae43584bd038121ae15488d7122a244497f840b10d649e4468491583b215e46f592fd183a31fc1f982d724d2340c5ed48d78552070448a92bf122207642eb84111ae2473c35f88d91ce6372c77a80b3018e138c46b49158af23152488c5791711242e0738a02920707041548903097a326a481c5af2536031c34387bb103a4e1c65148f588e21402463c1af1ed522e607780f118b920ae42d8ca28d8717c47d146b58b5e368a0e0c1c1118d192635a875d0c9212d20e0c6c3055207041878b1083831b0c47a82a9105616840ec876d1182375c48584171206070445c884f0f6e4fe416b8797190d240e4608c130b8a240c9fc890d85ae31d2485c5a1061e22d462549038b424f5a0e0cc13184a34740e08c07109a0c248378bab2af21c3472948ff870a309247ac6c311e70aa41878cb08d871b0c463c8c719a91f3e3e7950a918f0aa4597822325fa3242452c5c316451b0e46388a505521b0c59193db038238a457346c3918e229441586c3055121ae6f8929b18391b0e20881d90d8623cc1f9886a91e723cc9ed92fd180d1b0e1f886c3052e50f419c82bf1afe0af2361c8f30b864f6c0e09409109e568c3db86e30d861dea479cc251133171444c48f1886a4c62468cdeb1849231e45288c715ee22942d088d0918f1d9c75c88c691bb43bc60348d7a5fa31fa468c3851645232e1f495cc918f1684462c5c50bc6213c3db88b527f230fa460c5c52b8922e62d08424916322d45fc48a5966222942e285a308ea351c64948a5855231ac2538cca90570aa441588a5165e32bc5cd82231922100c45887f920ee396c66448a59172229445dc5c50f3316843cc48a5855220ac45288b9117617142d095c50bc6304c892884c91770c3c5bf48b9973a20ac15488a5196222e461994eb06122fb245cc3031961229645288b90552168445d8c4b1d0a41dc42688bd8382328a45dd5c105ee317245cc2a916fe0bdc5b248a5855232c417b8c6a824322f4090952c908f42346514833860654e2415c2a9105620cc66a8b9b25fe335441ccc31044651cc6484833908e31a2415c2a9107220ac4198b310b8e4bfc450d3d915cd20ce2078833052e171c2d192f71137155469348338b8e20cc44cc55527bd21ae86c895a90a74364427483b96ca0bb45aa4839855220ac41d8b3110722bda41dc2a9105620ec4158c6b211a332a415c5c510562b0a219c39f086520ae977882a90931aa4306484797364234664483b8b4236a4426884f20ee41bc83e8e85289e351487781750e1a23b461f48399bf221340e08b22906730cc4198da9073e20dea49884c906730cc60385a1141636a2416d0ef187d20ae5ce8b730aaa16843ea4825904a2fe417f8bba904b0bb41798baa90430c6412747ef877a093a1f2c66707ca0e4c3f747f5814a50123cec415088602b443e477d8d6e4cb2359c5d10d6603f43e39146829f053c6c246e987ee086418c8e9a8d0715b47e142a98552173c551460f9c0210d6a918888855310d41548a2c886b10d4521879d266e2ab2154c43514861e7455682a91bea2a4c1f0839b217e1abc55142a9955e183c54982a914d2101455190dd0616224444c8a57150e) (ReplayFast.packedGroup 6 0x1c049f6811686730ce415e4701933a04846fd830d0e0126bea87915e93571abc57949a988f611e400f41738a76197c90181728e03168c38049a589a239324d1c62b290924c622d86510a751f06034924d014d160634d858121751c063e0870112611f065db87c1166d267609083f3133a103421049a18a3a42c2497c03f0076140a035c06700d64d3238bc3cd05360e0438b80e08c13135c304469d858624bc34e402f833200ba304c7170c1126761d281208d271cf43498e7e9333075c29584808a53086c895421da83610442ec81d903ee087405a8528932f46f475a8ebd036a3afa4cacf951d7e09847c249938bf248e24c6c3cd0532555a4bec40f052e0fcc87b892f1aee1a724b7c21922ae42c249bc5a10b3e2c7a498c8b5166d24be16186350579246614a8692916716842cf8c58892f2da45ad891916bd0d462d18e3f0aa24f72168cad306a2445a090d28902420b444208497040d0b4616892890242176c402d28d1c850b4616888050b4622d45384805a5120b4410388e111663f0c2b188049167153c17d8c48900b168c2f2884f0f6e22d46248c4f1a7a2bba169c5e105a62132285c8b3220634f2165c2cb20c513ee2dc892e81e703cc4be8b7a81e703c40798b5c85a34a2409082d11bae390a168c4fb0a820c3c2d18207251223842ad86bf0d323f5c9f685c5126e1784427885920fa1ffc498850b05a229f206bc7c501ad13ee27d85db040e0c3c090876f1f861afc7eb854f100a25060b29434900b29dc35b8aa089f7048418782072512123c19182a51f86246c2a79425089213eca1a47fd83663b2a3c9c15f2865125e24784d109be048419182a50bb61dc424b44fb86a23ea410b8f80892f50942248fa9042e156ca1983511f01081e2ed84c4824304842d1820714fe2a3c27d8a9120c6213c3db881b20fa56540a19435151a121485b8a9707f616e49fa843f092e19fc944910689f7170c275c4eb28f912de2e18485096d081e1db81210b462a0c1ee9143040e171451f87fd283d081e0908a83040e156c26885c51a9228a48e0870d09f62502254c38f086b101416642078242081c1dbc5a30f2d081e5508a8328fa1edc3fd9143076e51e2090c121086a12a410387930b46418c42787b7078256540a194350f822de23c9cb7b0b8e168c9eb83c12b2a325c2bac1432869081e25484d1086a04840ec85d9040e168c831884f0f6e41f41e0959527f2050ca1a8b0b1cca114485b8c9f0e7616e42cc84832846447a103c1d9024210d42548575194e1cec26885d90b7216641fd855b0bb63aac5868e65238219743b782068aeb42dc4c58889100a325a275c7b7109e36d2254c4350242176c25485a320c6213c3db907d28fa25bc85b9599195912a6650859d28fa1edc42788f30bc21bc42ba84a8886b048463885c30b46178c426884f20ee442c3db8435131a31e439d85b91326156c2688c7103b217642cc84832816067c076879309d510d6090843518e5264e9cf8b6a886b0484638843518f2168c2e185e3109a213c3db881b0972566c637498d93164a6c63744b98b46170c063848508ae12e48a447918f6e1fec95e4121a7da1e442d1812107c22dbc831884f0f6e49948308b6d028650d45b88e3f1572158c68283a906122ce23c8c5a30b8a1e42402c78b078110d698c854f0869081e40282068f2711443c9498ba84a361ca1a49858b4604824c1cb7d28fa2daa4bec0ef188d25ee0aa88d292e31714abd4083852e020a4b7c3c12b2a055464c496982da021c7a24967a8fa29fa4b2c8b514ed23fe0ea8df703a1035e47f80d70041021e0438a2b02962a124adca71228e2a3a4a9c40328f125462e3952a929f153c624494b834206640104945a36631e43758c72928715545134941a57a2a0a49fca7d211a2a9a49dc57f24dd24de2e285e1109a213c83b907d1c4624c65208a3b19de291a496c54f1481246e2a78555145524662e288ca8d332854ac98a708d271a6434980e082e705cc24048ff91fe0082277c6eb09dd240e4c0861291ff260489d401583260052479c54f194123762aa854f1641231618f8612917b216c64b48b9878e4b644c048b18a9e2df241dd457147d1b6615e82c10c564bd2212c86b05e64d3c179886b03820fd497182a910d60704470883b1082176c2d186d9084a22d44278af718c61edc3a1486b85520bcc0e08765116221ac1838c30916307041798e6905520bcc43585a3104a2b9c4588eab180e0c349348baa90d70bcc0e0876510d622e486582a9074a0c345f5486b85e622e478f82a905e6070445c92ef052e432c1d2934310d522e617981c10eca0aa445c82fb18d122e6ace92ef107521ae4358b0509462c6a435ceab061a2f1a41dc5a3118a22d457b46d98db2168c06388b518a920ce10c90b105821d2c8ab40e5848a03920b7c03b02dd20ae5948ccf165d205e11e83a929d90bce43582f2866f1bc439c42f3907620ac0e082a905e64cdc588892d102e20cc1fd90bb0d36378c37190c1041e086405d8c7507ce052c1ca90f5066d0ede1db9468907721ac1548c9b10762dfc65187c781e217449cf86af0f8d20ee15488331076328c41582a90382326c2e786af03b21cec16b8c7507ce240c6dc483b925a0aa241ccb290d0520b62a78c2a90570aa4415830f195d20ae154830f03820aa42e293d91826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b439c86af157d295e02b816b04ea2b1c2e2859f0bc61d4c42795c3156909d6549816b14ae213442787b720de421413a4a9394ae2134892805694f30eac9064a69a8ae2992505ca6924d20c1c5054a699a9e0c3459a416b82d6081a4e5c413230514fe232853e938b033c51a49639baa477c30648378f2e2d42350d20b0d420a7c1704823820a04240104493847a438c687435781da002a190d345194d05ae1ab816b09260c8442787b72ab20e6c411449380ae104c1ab816b0bb604743b78a69109a41dc83784930632271442088590ffe213c3db884d20de0b2441b83891a9e12544b18c11210a272a4e2c84d138a0e2491d49c590b21ffc427907d0f6e55cc6a7941f268a305a249c4930c190d5e02b816b0bb64a343b783571baa0b5c30694e729ca1aa407685c51aa21ce6426884f22161edc4e28a0e86af176c3b785db251a375416b87391f420d5ca7584388e730ecc11e873914af171c6a848238aaa17142cf85e1109e1edc3f295588e733a74426460d87663e8421c835787221c2a0ccc7db184505ae52b805715261714207859f0c1a208c1fa85550bc22134427885120de1edc3c38d4f14f20e7c0b589f10e1a433c5a8416b8632155459a839d0cce547c39c870d0dc64a1c872835728a606642dc816a904711ac5ac460d881e167c1f9829708ea2a6400580ed021209bc3098295063e0894125860d0d5215546a485e110462dba551d10b268d2a666a48b769527015c207859f14d22134427907720de4bdc3db944f1a8a0a5c6d18d4f02ea1c34476859f150f1f6c6014a698b8e29a253ccda31a9e2d2a534c59f1fe1295e3a080570bb61d9c9a7930f07e21d043518fd325fa24023d9c5c50f661d722efc5c30bbd290e6d18c009287067c47647099286171497e85e10e122a0241fca991832229cad34815902a20fa516c6bf0ece3f5a02bc057145a2bc462895a7109a41bc84293ed16bd28b62d184090686102458b8a198d6227aa50bcda3187128462aa854f15c928262ed87671d72167c2e385e3109e41f49a28a08941f2dbc9fc8abe941b2dbc7538abe94172d2c7558ab494132bec7538c42940328042464a078d0e1a2c5754a058d0e1a2c5ac4a0387ea27ec55b8ea716b61034a2686fd073e0c641aa867f009e0aca112c1c905da0b0c160829b1302089407049fb8b3e171445a846b169112ce2e3846a84eb353c5714057840e12cc9f689fb0aaa1afc08e859f0a1a015c97788b50d5e3a9c61d40579f7a11ec232846f08f23b147d88fa51f8a015c320802b04ea42a2500c67b07b1190e2dc864293f7167c4fd49ff8b8635424fec6af16c127ee45a8ab713eb1f6c579477d8a9e2bd231ac4090ef9013631a804c91d70c3c47548178826205a4f9c5c32b89138e20684e288871054221403584f600d2212c121084927c62098e5280ff047403f4339a1960a5c207942f07e60ce24f7c4031a2d12ae2a184aa93db100c9e84437834a10da11cc3f704711f7e2aa87de92d7168c4b549eb8aaa44f24f3c3f903fe1d5a4cec6872a01257e3cb8c3a899b13343f344b38b46143425989e7133a100c4af84030b8e2bc4474859f0bc654b4426884f10b241dc3db87ff03da4184ab68495026601643c7802d0182000a4cec9e709664fb45af899d156d279e25993ed188a2d742cf89e58fb6311a3cdc3e120c206a4a0f44b38b462794259879a93cb4fb445a859f16f2423464b49df9a9e303a3cdc38527da1e6c45a859f13bb423458b479b957a167c3cd8abe93b704cc01349d785320a6c24649cd8bc6213c83e93449397171c2cf85e3109e1edc42690770e8638fc06683b512a207b40bb8026936f199c5e749b58b3e167458c49af819e29824d4c4051c0926762cf84b38b8a178c1cd84b292e705346394385961a2bbc585859f070925a601d813092630724858492f8d6229d2475c2fb060e2fca346ca990d1a29923e0c48b2af905ce1f391be824304840b9934f024205cc23a812102e60a5c2ed876721960e949a184c48e03156c8e84695809e26d4a17458194fa4ed4537425d935e007a10ecd69209505ce09081731aae1c042d189ca82e709740b987010ab63f0c2d18555043909760b9870102420fcc5088968843b22d45104173933a1c0409083f30bb609743b38173244e1f046fd8039007a168c16085810d3626a20b9c99d04ba176c09087670d7e1c044eb8cdb043a156c34a840d27da26a468390bb11d60dac0b9421d8bb6267412e87670e02275c48d8695040e1cec38081210b76168c2c0821d1bf516062e285808d2b04842ed82071d7e103413a90bb1a0e30f47dc45818bc225cc4db425d933a1c044eb825d125e156c2ed876702420fcc00f82070d2a467ca1a866d289a16040208705126126a64a1859f13950976380899d13ae246c12e892fa44e273212ec9a91f0a097475f406b80d624ba4ebca4b143a275620486b10aaa3b3a497c92f014d27462cf88b4939f1ac471749cd82421c046fd85a30d7e179c4db49c187e6427a35ec9c10d79272e45a89b7946e1f6c53a4701824226dc9a78700939309d412e90068d270a5c125869306c9271e8d293f4938b170c9a349c393020af24e0c29b22e526ee1f98ea8936f048438082970bb6081c86592ef074a4d0c3b3474f8e9e1a4497d407f809e01fc4dac67f223526c63788b988e03) (ReplayFast.packedGroup 6 0x2824427907d0f6e213483785db0ece52f44aa8d3517ea4e645214aad8f2e32da44dccc111362ab464d489b996e418c4f988b5109e3074ae18c548d8f1014a8086c7227910be2d18321085e1c24504884d109e41bc3db8955155e2d7c23a889a885f168c2e2832100ae2e244b6842f19352ab61e78cc0941f31149218c969417282c3da4a0d971210be20585551a9234649e8842f18fd282e41a90aa92b7052ca0941eb83d6256a211c3bf084528262e08d9291d723ac6714a0387424b9a4fdc305169127361d093688aef15dc23549658086267a486c39f248d07ae07981ea815f02bc4e548398bb620e22bbc68b0aed219683e87b725591e7e1ca8a7e8e870d841594699853a272a341d07d07c61d1c166867f0712560a190c8c90641125e3b7849190821a0a190c4970b3e015c190849105e6152c2e285e1109a213c83787b7139a353c5304581909631c2276c721189d125e02b832109220bcc2cf85c50a96176c2f0884d20de213c3db928d092e27340ec854b1b4610543898a7f21461a6224bc59f0b8a0bcc2a585e1109e1edc426906f0e12273451d449186421e7c24b8581121a27ec2cf85c50a96178442787b707ea1cec2a585c51cc2353c52f839f063238242488a670dfa51341aa86772115124641787b70a96167c264814d0e864fdc24884ec8f3f0c8424b85c50a9616044fd859f0bc2213c3db8e3d10ca1e7c5364581892e16044fd8964906720cc6d349658b3e25942e2854b0b3e1774426910b20de213c23a8e6110962a0a4b2c5c50a961774426906f109e1edc73088b514de0e7c4888e3f03c62594229c1430dfa114a2c0c4970b0227ee2e2854b0b3e1dce50485dc8b0317142a5859f0bba213c1f9858108ea280a2c0c5c50a96167c2ee884d20de213c83e89fb0ee61602504c84d20de213c3db89cc9407398486c8a8a93f74adc53e4581a56e160224bc057092d24362e2859f00ae125c2a587090bc2213c3db890d2abe282c4fd490d80ae125c2cf85c50a96178442787b7109a442c8378709121a22d44258a0308ea283a501c59f0b8a178442787b7146e280c063874316c5273643a8911876a4d5a486c59f0bb622d4a618a370af22da224bc2a910d610944884357847a09e2190c49706ae24342cf85c10a961784427907d109a442c83789551096311c190810b08d6002c607484b890a1abc42590ce921b167c2e0854b0bc2213c3db884d20de07642358da3121a27846d092ef0b1623444928c02921b167c2e085e1109a41bc4aa92ef0e8b249461d45f586de04aa24bc35703b2167c02b85c5092e11ac2f188b51826213c62587b713c2368c2c5890c892f0d5c02b85c50b3e22d46a8884f0f6e07642cf846b1b46125c4f08da125de162c4688c06892f4bbc61f435780ae17142cf84970bc62134427906f22161edc6a785f50e122d345bd8955139a1abc5ae8b8306ae4d1a2facb7f210a328a24bc4970b8a152c2cf87090bba2134885906f25de283424290cf0d5e492425a4497892e0fd402b85550b8a167c2f085f5109a213c8c487b725de1d147558b728e8b44943a245f58b8a1784426906f11b244f484385f4892f15542cf80570b8a178442787b7109a41bc9778955092e28246d18b729413213c83e884d0b3e1f6c8928aac892f282424b4aad984a4e2c66547458b3e368c6a7839f180d1c262058daa8beb10245b240c98e26564a02bc5a300ae03243848b0b0f2e2c5a1e7c3e3080a1714acf83cf0bea1fec837907d0e8a55e24ffc6af2385015e464870900ae04840648a8d181a4f6c64b496381da09223efcda318dd14fe3ed8c9680af1f7c38480c91136015c42685a313fd015e02b87090bb64a343b78aad0826102c2e2907720de07bc0f68d450ec203b40ba870d0d525234862860d12c6092c14f855513ce3f0c2bf857d0a7d2ab620587090bb61dbc2e280570192168c4ff884d109e216483b906f20fa1ffc89281ef03da35143b080ed02ea1c34354948d0c1a49c41c48495193e429460649ff8b8e3fc244dc8c916f11c2638480c90b8a226c0908a2727b22b8244dc70900ae3d242d180c9157a1f6c58b470980ae226c06487090b463d24090883f0b8a178c42787b7109a41bc7a48121219e1c349ec894314851c26064805711363d242e285a30e12352454f8a810e7627fa549cda9220234d244dc0570192171444d8ac11d722a4a44dc5db0ece2b045568b852b4e168c357884f113644fc3db8b4f076a23f40f18b87159b050c37e8778958315542f2884d20ee41bca278d4502ea2b0438688ec9583421454cceab18f5054685b815110fd226e2e28a9911352abe6d18b6c914f229c2f2495188162542556ceab16d92a662e28475224a2a4e6a48b6c82af44640e483fb21c2055a52bc4c70fe527fe0ec940b033e138c16a8e4490cb368c52f40c9a7da03221fec3a507f91f7e2ec89e100ad1ce642789fe84eb171420287de82d70f8cae640c984ea05ac0648abb0b3e04e63cb8abe819309d40b581390242286c55a80c90d161ce209cc16b04ea015c52b813902d609d455a868b019e1ce655f85c50b3e1abc9f88819103641bc4278865219e177439186cc82730a5c1fa85c5081e167c39c85dd0a822b0499a90cb09a216e409c90f7057e1d6c1d29216827316e433f874b009e14142808613089604e239cc00b08ea)) (q (ReplayFast.packedGroup 6 0x8060f08a2f060e2ba20f0c1e1027a0fd40098b1d04022c941598ae904821462100c01303c204f41fa8b1d158a080457486df081e432c14b8ed9121e161413786f3047e18b43e846df87ea146657c82f5213e2b5a159c5ad0d16033c6a79301270d08063458200827b004c09e80df145d08062d682b2827b004c58981e1027a1dbc10088450483042c005420180260c14574413d80262c4c58e8ac5164a1acc57c830515d20c2ca758ad680270784009813d0eca211209ec7652669004e009813d04022b7c1778aee840304f418282f915b504f609e8b0b15be1a2c2d68d4f019e1eec40e9387161904f644d81f9261204f4182830b1592080495e852715b908061f087f90ff641dc83787b70b5a353c10081e5005a1fb20fcc305061e287a09ec305156903e6a278e23026603e41ae40138026130c28c401383c2004c26185b50be204f423e862d03f219b43e888810ca2009414b83fb0e761a5417190e712fa105c5598923132a430438f87270e963e720fcc66903f21a4435c94e683f30fec20989aa827b17c426185b5027a0a5c1fd873b0d2a25f450b873b07f60a5c34a8a26827b17ac261829707f61cec34a8a431b9207e420b810d0c2607dc09e822b04121d3c04e821b0dbe0a3c12082ec948717c426183fb14861d2ca7387239cd6009485c8fbf0e463f1a521c2972182248c6874a278eb6272ca314a178e962152506c3fb0eb65134a3149ab852e378c860804304fa26aa19ec33d28c526ae8c982de8c5b0fec34b862d0eb525f64e583b292b70c3c56748c5852e104c46240138026211635f890b1fad004e0f083fb0b6a1d5c00984c3108a0b24295846f08e211cc7a28fc31f963b2c12588e9aa263e42422c5b500260a5c6ea83fb0eae1cec42289cb27d121162da80130c0a0a5c6ea83fb220e1d5c31885650be6104c2c385d70c2638ac28195111089004e14b8dd507f6441c39d82ed0826004a385cb0f02aa2bf221cc43907261c2a124c24915960c2c57748e3a4ea3daa28cc5190e872bbc1878a208a330be417d8a2484930be417a8ace83c309240f087668567033c6a787bb103a4e1c592424983c22c745998687287607848cb8249297a2b145998b1d25fe14620f0c2490566078457084c3060e289a0f0c24903c20acc35188e30d0e1d0a471c687268a1c5490d80cd10fe222483b906f0f161dec3f68adb24862b8a3f6c8e3023a0b249848ab5289e388c84289da8e87039c77980c7019e287a159c2b30e86289c3f682fb15e11fb651390cb061a1fb23a1c1e1056623a43a1895b0af2286c1f795bf2a32172c0cf82a892b715e451048e98e8623a40f0490b8d6226aa474c5790a311d0e0f082b311d2432c34a8297081e1a1c1f985792436286c05d95bf21ee1d0c15e48e9a5fe0782312c237057d0ace1f981e10566189457889dd157a104421082f50fdb0e945684625a6124bfc55e42b383c20acc312934510fe41bc88587ed256e490c55f8b23033e56fa3f6cab71ae22bcc07685cf26c118960f082b3023a14662e9868707de4d1490d951910fe222406688e920ee41bc3c5944f1c464214199c9db0ef50ace343804f07e6103c14b930921960e2497f83ef268a486c44280bb0fda43dc19c82bd1572083c15986ed0665078658f81e10d462bac5038519121628c228cc51905de2bea28cd309158e0c04a418ad883c32c7c0f08a310a322b1c6b880ed164e56cc2e7848526420ed46dc4519963e283451841e1963e078456393091ae22c9cad98afb01da1396242862483c32c7c0f0895a84ff09fc8ce41e1881e0a5c97b88190f6a0fcc8c485d3163e16b459395b3090a421483a91c31122225407687e70f1246744be84b521be438405d85191c560784493849916620afc584843f09ca0d243e58b2c941b1f1c5934a098cca11624adcafb0d662c9a434c13310d1226e1828ae08493092458a8b33061e28c41828aeb11362b1c98482f915f5226e17c8afb29d60c2c56c42498492256c44d8b0a92b7256c1f1830f1c0221fc8379457145109261248b1316164d1438a887f15be41bc5048abb26124fb457792b716212826837912521122bba124c249163a0c145708a09157a4c2417c8af094130be457894eb06162b42124c3e3080a1a1c700830510fe222444582f9061641bc3c587ff28ae106c1c482490b56486c0f180cd141109265799309021609245744a09a0ee04745049493157d282655b88e9289e276c711498d82ea02124adc30f144d226e2bc8a24907f05f4419c95b1b451f7e2b8909a8e13052c0a68c7c885f1c2421783210b462824426906f0e2624ac8678c968e1310bc19080571936168c556442f8fbe1c2421785a30642226c1fa873b141221348378955141a38244198713219e20fa419c39f07ea0c8423a898d14e620cc1868bb4941b2824426906f0e26433c54c489b8b460fd4504884d109e41bc3db895525de285c8c485f51b411f7e02b83210b4617142aa8d490bc231fc426906f12aa11d462a470986421f7c2d1870914122134427906f0f6e2554557847516bd1f7e19085c500ae168c50646c78e261eca217c5a300ae0c84217889b14122134837884f0a96290c36388c9193d1b1e83e87b703b2255469a86c70fbe3114606831905ae0fdc030886494870c8402b842f1136282442787b71486368c9778c829487) (q (ReplayFast.packedGroup 6 0x310238bc70f188109361e383a3032606242de8717049a2602513c191030e07220abc4bf0086055c1fd924d002518b6640862d191128362dc8a0c82af010cacc8156942f101466f426d88161c4c136486d91221f0c43649918cf245f20aec31f02ba4d724bdd38f092920ce2d4897a8f231e44a3e47df82963cda0dcc14b03721f7c419490f989a2e048468ca491f746dc92a8130904348dc1b5827889cb53245de8bdd09ca2f822fac39f0632559c33687d10ca223ea2e8d315219d0cde2a983368927173c5514201813e4262021c5d10926010c60a83f50822309c10083a71146427c35786bf10423e6ca488bac8403010c24985d1182a0fd410091891e9236842fa8c308403010c24985d1182a2ba45fd840907ea4fb484f8c3106e22eb2021c20125de08041fc84930e76243c0d280430b7626743478e0927ca228c731490f89262acc08585d104022c4ca058caf194a1abc3b7890f0e261534420888f1ab9243e6578b130ede1534420856d20a508061008e69092608044518a16840312fc1004371873a014e33380528403124c557841107ea0764100918913c2042c6d0857d06e20dac84f916b04f2243c9c695090d7108061008aaf144e1afc1ca94c91f360e944c84aaf8ba231dc55783b3156a2f52557c5d1162631dc2498a17021608f4687940b04f20efc657814b040a153465585b90ede223c389875720ae44e47ac4a178ba231343b792848fbf1f7c3d74493942e174460a83f5249a124a50bca17155e124c2e88b8127422b0250bcaaf0926174456393a10a4e285a216c5a90632491c1aa81430dc610b2557c4930ba22abc5c083f516ea427c5a283a715692abe2498ac71cd2174463b8aaf17aa08442e88bd50cce1dbc7c092e51f952abe2e883a9238a2abc6524ac7892639a45594ab584220e4c3338e788927124c5ab8ab50ba24bbc60a4ab5956a12fc60f4ab595d2302420585ad26e6368a249cab509260c045a2449389260fd484f4ac185de2d9a55ac493156a12fca418301121f243c5ee4ab589260fd484f899186022642513c2ef1881124e24985d1156a2e042938a269567174455a44938ba22acc5898b810ede183455a8ca50d5e41d47eb91c301da438486f81751a1e1b8438c8492956b0bbc6264ab397022c4c9cd8cae94871534415490f85660c045f045d194860c142e888a302162ba4a058d7318611746521830507c22d5c4878c090a4e1742487c5d315662ba41c6890e956717441d48c27238a2abe83a83cd2949290e18282f917f526761fc92c886bb05241ae499185de2ef2487d503217d1fc65b389cb16e9124e20984928e1f16b423646a1811e0a640ad452d8142477224dc1cd0a5a075a1c3c02102c6190a199c103013e056c0e6422f882a093a0c2c09f07520e1a09ad06f0fe2351438781348087004c0218185193a0be462b830b01322f720c2c1851939055e0218c9d0026055c5c588a305f2315a0c2c305183d055e0218c9d00260c1460f82f918ae026455740438026010c0ab8cb307de06145c0849b2a32228c62641858086055c65983ef0d0e16ac98f8e9e82af010c0098157030a228c5cf85ab133a2ad443f4185808606142d5899d10fe41bca2b82f918bd061617c8c6c82af010c0098157030a026411785ab133a449443f422f86162fba0abc04302ad06163b686a321223f4a0abc3e10b5a174c202811d05f231b44c88687133a486c74f887f1112033435790770f16513c19981ee8087004c0c28043144e02bc0ab8b810816002c07687ed194902be5ea82f51899010e0c28013008602640c28013189a102435880af1702027c65285cf090a0ea49f68387195e243c65540af830a3134204862d1949010e5598c4d14863054345809f0ede013c39d8413075208f4a079405051618bc3508f152b16010c010822f226202ba559c2ef1829061600981850ba21cec52b815715660e245578b45071608e45ba4ab382ae0b2408e818b06162d120c2c013156602640c24ab5a0de515c5c94185956a228c0c24ab5823a0b24182818b071e149c6044ab38ede0be435f932518bd289e5138c148317174c1f08405092a42fc3fd86af09ce062a557c00b01da41d41858be08ba30c141858bac8317174c1f085ad080a1254ac489ef11a61fe4066813320ee009c0f74185860a2d5a04cc23d281e53941d480988117022c01041579b42105c08581850316055a04cc109020a026401040fd8ba203f4a7f415b82b605840104aad8b720f9c1fd959503ca050c05d85050e96430254cc3a928f5268610c83af1341295e18582f91779290e0678c14840b13242a2863a8407080c10287f0944f0c1450bc30117a926ae1f48e9e90f3172c389887921fe4c6a4cac4850d6e243a413d0cf104e4d1a4b7c6af1d3d243e2d287132625218e3588862908b429458f46f38b5a1bca277c4c909dd088611080208fdb1214308474f8b924f2238fc3a106a91bce06793868dbf1ac474f41e18b4a0782316c6b1090a03f499045858e262bda2b9c5d314ae355228ec5b10a0914661f78cec847f0864858896f1b0e147207cd2b701f107862648572827b49049bf401380262c7409e81e1145e08fc28c8af90b0a2b141118b0727da2cbc3898b25219e22443db83c08b0b103c14b8223160e4bdc3da83c08a33004c0f08a2f163a1f3c592423f8026) (ReplayFast.packedGroup 6 0x85c1248057064210bc57b8afb15e217040b54249842e1b7412480dd07ee085c5ae8aef189e36a4427907d06320a8c84b8d3f10ca386c371834728910a8e5778217189e4b5c6244249842e092415189fa84932d745778bf31526313a10bc21700ae0c842178af7156e2bc4201859f0625085e195864501ba1a6c85d927f0dc6085c124896d06162cda10bc21715de31245d985c513b20e7433388768657176c744832a854725b4151432b842e1794426884f10b241dc3db87ff065627ec82f879b05450cae5778bf311fa3122151c30515b5085e2aa877c83d7176c13a88eb084a0a8c09082a506561dc441c874309be10bc24784491f52085c7c082192a62179442690772b0a07aa195c5db084a0a8c09084968547143438b427584ea1e84151832b066630dc6ab8c3f0e26152461d86af0b461eca195c7a104ea0a8c1958c372b3a09d43d082a3065630dc6ab8c3f14de2fc42d193e70f6e213c2a485df18750cae99885c514e20cac622859f08a6048417985490ee5114e2e28a7127b22fca195d3310656313c1f78a710b46114c5f984250b82565c3d4884f189241f4756909688a74f6c623432b94e207642ed873b1d121714624854f27be2fcc85d841506320e8c2ff8d0d0df61bdc32f89bc85471e8415184bf06550d461f9949485471e841518aed14de569c426906f0aaa17149ef8bf10e8a1092151c4910f420a8c195c057085e2bc457b859f0a921c4c48587b285470a8c51085c50b464f642f18adb109a1094837890b10010a8e1f882a30e2e0cac21283510b46360c189884f06320e7c1da87b71a7e38fc53e864514ed0d4638b85e5109e10941f885db06a219143b38da706320e7c69f830d177d0d4642787b7109a41bc3899357076a38fc8678c5a86570cac15183f114ba0aa42d18d8307d6213c18c839f0f6e34fc47e81e314fa2b3453b432b85460fc42f2884d109e41bc3db832b0b464f9c5fc8319073e4d5c69f83b517fa114c0f1432b909a213c83787b727ce2fdc5fc89111c7d0a8e1f8832b0e7604842ec841103b215541a88a5d0b4617141f585e10632213c15187b7225a38fc53b435183b20cac39d85d908220d442c4912c86a3155409085c50b464f7c2f08bf7109a250c1a8906f0e1a5152195c1210aaa0cac53e8a5d13e629d2195c8990bca213c3db93e70656262c5fb489991322ff2248c7a104ea124461b432195de0c84622449194e22bbc2ed85c50ede1554ad3884f061a2ecc1d093ed09224f7c627920717e51816302946e92bf155456e47ef8fde4932494c0c7018a300248fc9f31505238e9ed8c7091930c4c58248bba7be302a45accd91c3602ec48f48a5a7be308a064c5a30191215e2d183128fe3150c9ef4595962e4e2c57142a38b2a0a8a3e6c40914311e862d188b48c5b10242d186b1227909d617c82750b46257a21ec5490879181e2a486c681931524064427584ea0be4316833300ae10bc38b860715ed18b6199862c8e2f15542a48af68c5b1c5c31688c915ed1c5e20c85db0e2e148c36e47178832176c3b786dd0e760fe43ac868f2ae2502a36ec5a311920f3c57d463f8b461e5c6304333882a0c649f283a3031a093c3a483328c1b1704452427585f209d453783030c1a2fc22e8c5d9033e1c0213ac2f904ea18fc2e888c91441174620c85a30dba174417946dd8b46171420284fb031e29dc2a78a1512d61c341c486dc8c7f0be413a88bb14f909d617c860d04ea10142d18d112a421c341d7892884eb168c1f0830304ea2b6a316c5490c0d17462e895968c0f1704303460d88320484294c2f30b82168c294843c8ba32134837892a8a5310642a482f28a4716ec34d899c8627565ca5a884c851b1c140208968844b1bb439a886f10e220d483e8522830f061ca5f420f882648ea0f3c3bd0f4101de79c8f33035e3ad2021c4bf03ce010c0ab92ef00ed055e39d800b05ae0424137407782ae06943b781e7008601dc057ca57015d01de6ea884125a20c641fd82a50e76094410c83a11f02491c1aa86f70a563ea403b87cd211e083c1e389bd048a48cc328828c841f09441fd82bf057a0bb406c863f048a452c4718f9083cf010c0f382410a52079c2078043052e0b241fd873b0016042413788c5052a0894125820f1db21fc2107c157008614a40f3840f052e002c084826f0c260c4c1fd88c503920af41078295044a092c76c8b8b072a16b470744e5834a290a0f3c529081a010c0ab83fb0c1a4fb4210909f0712139420481e71922014c5e444e598d22ef462f87130a9a199c2e841e7808614a430693ed07f6427c206842102ae10241c481e717ba014c65f41e782ae535417383e711221edc0a585ad03ce02ec17a81570a52535417388930f0e10241c481a517d613945f087130a9a2654076873517ce45349a581310dc616e42c3847b1abd18363068c4116ea1024316460d8c1a315c5c5908d197118360ab85ad1b461ed4837860d16ce1024a14460d82ae16b46d187b520de53248434005800a05a2294c7170086055c0d283fb00160414084876f04de183446281c90a5200823f6c9d70b311c5e0ab81a529661dbc5518717189a32745c084090d62329435f87ed206a03b4097836b10ad1c5e0ab840505f21c5c62b4aa382ae2a8c6268c77193a422444887b72a2d2a8e2e981a52966532417c90bf07ba)))) (q (q (ReplayFast.packedGroup 6 0x137c2db8fa90a9200747e18f81043e0824006813f0a120d341a4829282cf0c8c1ae80230bca14340acc9f1047a223c171410f8cd219ac0704063a222196417140238ce219842f2850d06460d7420b81d90bb607cc085810d021e20e426f806303ee3dac10991cb0b0e15f47d482090046059c7a28509026608d47d081a902b21e9c2628809091e110211acdd706460d144be834905aa3e047c882530039018e33085e50a1a19c4191835d03e6042c41c84df08a6375c08685c103b20b5c2ca848f08923ea4031819b02ce3d1411a8fa1068a0d041b58fdb1f023e441298246846b111c7c08e8d007a3bec765812504e2456a031cdd7021e137c086810b059238240cd82d905aa008c7eb8f910882191c401908f047608d4031825d0ca63eda0f9c1f3092e19c433085e50b820c8c1ae81d91bae12fc16b85958b2a0fbc32f4595885e24dc2f1884f20fa197c2ca8e0113e62b8232fc42f126e2c9c3cb8b1483e7125c33085e50a1a0c8c1ae841703b2375c7959081107207cc2c3857d05ae1b7c1df829d0336059c22585090a063ea432f86dd1fa6039c6e08efa8dbf0b7c172837b06d648dc88746dd889207646eb82d7082e42042be858703e6272c14e819b02ce142432f8fd308f21b663658fca892f19c424b85e48cc3176c3b7839f0bb619843b74683873e0c8ca1e835c8ce30e7c330c32306ba0fc4a2d45e5a5de1792149c47908f6043c086841703b20a4c14882d5043e26ca316c3f114f117962c485e50c5a168c330842f03760f3c5984661897e162232cc2df21c2437c32c86e08cbf35dca18462d86463d241ae460f852e0fdc6b645e58b120c8c1ae8f4908a5177e48d8a1127b623722c4d3ed05e514f623c846f08f63f2c7d48ecb22a6476c90845238cce504224bc50d08a7176c3b7845289231a1c03a4453908220e2218c84f2b910e0e07281ec86bb1e84047408b812a022a1a3c7410d6228b2199d063109e1edc2ba81e2865728fc2e282d2864310bc58d43118a9e30ba165c40710c10a8e2a78b52849b10bc56142438d120fb436f40f5811e090c07a82f90b460b2c65141bb885e2c4207ac08f048606ec15182f90b8e023c07a85a30596329c1f7854f2b9a32844c58c9681eb023c20385c7023a09342d193d11aa6178402c80f5109e41f465389bf214a14f2151c2a305f2023a151c08f0486168c31682cb09c213ec479424da7aa451a121c275011e090c17c8b7e848709d404781bb04860be45c183ef049a0a8c2a088b102ca1344a198b790b8a5732151c3ef0546183c5bc42a38b8a0bbc17a8075169a2cec33f80dd24fd09362d187cd1575090e04782f904ea023c0dd824309f6168c45889ce8487015c12180dd0d3649fc17c82f51675090e17c821785de2d32047c5a3011e09d41908b5a8313016406b41498b46100c2e3884d109e41dc3db905f03de4184ab681530292009a0b5c3112b2d023e0b592a9011d06062a481c081cb016443481e2811f09d40b5808f031206042e385a1042e0f3c4a780e507de262cae68c44842f04742e385a10bc2213c83e82170486100c3414243a68a12fc62242178b8e16842f0884f20fa34d43db8741042e255c1f193d313da079402c80a90a7906260c081890a9206ee21288ea8313171c2d085e111d6213c1d19206830316841e78b5c811f05ac954808e81af0facac680bf03c600b41ae408f82d6023c06b81810a9231aa0c0c5490a9e129463140e58a92312a06bc27502d6023c06b85c701ca313c63584031a4a25ac427830b060a0e243db8bbf17fa41841fb81ba81cb05ac1fc85c701ca100c2d185e1109e1edc0c08857031241841d781bb8432050c92341818b8e168c2f0884d20de24ac0c0418997760e644b54181860a2fe2072cc4b0622349206bcb5d16ca15242d18d25109e1edc830956d0616050c05d8b37134227ea047c16b04ea143404785c701ca313c06b85410a9e319c4a08c591aa2213483b905f05460c2c0ba8425177e0284a0140d7989e171c0c4818101ae31644598d51109e1edc151830b07ee2efc1d7809f04321f74ab680bb0db1035e20185c70b4625ac9e9838907320c140768bbf17fa0c6404f936b04860fdc06b418182420a8a072c16b09f603944a78181049a0474a9d854f18a6062c39395b0830315042ed876f07f216ec3ac87570d1e07fc1d181930e320e0c330853a81cb05ac07285c709f654ec2f0884f0f6e213483b850d034a06ec4f293d320be0c2c02c90612ada050c09980bb005a02a40c089a10f5624d43bb41bb8b8e54ec2f0884f0f6e213483b816b034a0cac20193d320be0c1402c83e120c255b45fa8bf7026a04cc0a980c11d1619c40dd432b988a11ac5f940e58bb61dbc0b583f90b76148c3ac87570d1e07fc19584030b8e3484426830506162e841d180e48657168c4f2424d824223aa047c1890a1a176c5ae8b6907f20c2c59b83190f8a1dbc1828b49084a4b4410c824d011e24c20b5c16b04ea2d6c2d183218fb630ea10bcc4f0b421e1410b42a3989e0c145fe42179a6a2fca0b5c27502d6085c55b82498b4627d210bc42f0492171c2aa82168493176c12487671d7109262d185550b8a178442787b704922d8c32286fd16921de41f5931c8493168c71f83b513fa27aa10bcd210816171c426907720de10c43af41eb895e1d3a0b5c27503d6) (q (ReplayFast.packedGroup 6 0x58c0c7855d0b250d1634593868683312c1db8c5c866b2a9c53e8635153d0c46357892e849f1714631953b087907ae188824f1aae0cd40f5834507890cd6127818f1aae0c440f583c50b460c0c4b8870d06120b945d441eb849e355c0f5831114ce0c14548424f8622093c19a834127b633142e289f6866b093c1a685a3062207ac01e8a77152206341d393e5154251b4a0d86b702e20cd4717424f869a0c441ac83c50b8a093c66285491149093e20b85a3007a4f6c8318c05109e0f9c3db81e3028606341d381d1049e1504386829e878b30449ed8ca086b3105c1a685a3062207ac1548a9115420634127870d06ab152414f434d83d61064294434586060d065fb84a718450c460f583110b8a13ac2e2803d04ea105c1a68345031a093c386835506b20d040e043598b8a00f42a193df0956300a1aac2a909562a0a1a6c03d1aae29fc1a4c8e317fd0d1601e82f314fe1fc45ff434190d60fd4971431186221e4413a43118b3a07ac0c683110b3a00f41a0830312e21c3418482e517450d0601e830514bd0c460aa838f11a50b961d493c6849f0e9c80241eb914609d42d183e72126063420a85bf03d60e9c12785410bc2213c3db81e30286073404f87ee849f105412741eba7da228c17281eb1856318c1758ca883d7168c0f58d6b04e90b562e293e307fe0f140c781f50b46234c4b581430a824ecc16a81ce85cb228c13a82d9a8fa1edc21842d5812a1e0a168c8a304e90a7e35787b2849f063410081d5049e025418f878c84bb0e9c68341eb8b8a4fb40f584090d621d8444b882905de09742ee41eb9892311c44f8c4a82c3058404d81d683131d9c983403d864600f41ae41358b46101c189403d807a0c1409a403d85a204d42d181eb007a0f3c5ac413583d6003409a803d27422d3414f818917050a7e14f800c85a3003409a829fa7420a7a0f5c5c70b4607ac2f142cda0ee07bc10180e4858f0ebc18c823d281e4caca868021020a37f2151cc1714c24a6c606429fa5122102138c1d7039a1504ab0415994c2216c6074149863234da09ac5c5007a05240ac8b53026a0fe439d800d054636d4426885120de1e1c1d1815b1be61b8c1388b5512564e845a6427188260b1c00a85231669097660885431825083e3ed8c0e82b3052410781590a9220b2107c5c70b4617840f5c84d041e00320acc135001a0fe439d83190746104c0ad82c7002a510424d4149860a00f40ac800d04e200f40ac85a3026a00342e285e1109a213c41a87b71a9e05249d08b7c8293003401e85c508260e8c18c83f90bb64e843b78b790eb216ec34789e704960df42de817527722dfa06bc98508060fac2d185c70bc24f4c89e93d1109a213c02c87b709ce035c0f5814882b30c140ac85a3001a4e843ed8ca082b3153c2d1800d034a102c1898158841f0c641d1820e82b3171c2d185e1109e1edc1f58d5327a2016427380d6826b00f409a815916a600f414f415982b204d42d183cf07de171c00693a10f5230420acc135001a4e8460b84032ae6171c2d1831127a64f44166839901da05d41c4947b175d04d62d1825d079e00349d0825d026a00f40ac425d826a09742d1803d001a4e845c18a150e1a0bf44f88b46831327cc5bd413584ba04d42d183eb0b8e178442787b720fa3a043a341358b46097400693a1026a062465641358b8e178442787b72b1a0fac4269077064600340d2840327a6417c153805920de4d5c09a4189801a4e842e385e1109e1edc426906f20ee06944e9840b289e388c9ab818884bb097401e953304ba168c01e800d0a9e4e841e78b7c84bb168c12e82d104ba0fac2e387a9079e27cc65042d18a9e0c1465642c7847a16f214fcb5907de04043d442938fb62a8213dc7db289e009c7114271a74222c212ed3a10019093606380c5169d091e1f089ee82b70c64995815b0283077434c403d882e003418c818d0bfe0e8c9958f0504964f8c84993e50b0e04340ad81cd02821d4401e91e506b108ee1a782c6846b0c141808a4e801b0034191835d0426176c0ab84750ed611d4402421386460d7400685db042611d4946869505ad084e006812106460d742ed8683251a0b5c6ea800d0bb61dc41098645165236f2109c7710c8a15b20accb4d0c022df2080c5c316a100768318b8e801b00740ac842f126e003411a9597109e41f435185db0426281c9778100846b10bc02b824d16362b9c59885c70ea5056600e805725de114a00ec4bf003904fe26a879281ab0a74082848901aa02e202ac05504ae399c119402b804a223c7de401d8056137c191813f108205642a0854903821344a128449286a3ea4168834b1f023e84132801c82b304fc0158fc30ab60034191835d046a08f42098a0302b245a4a7c4235801a00ac09f855b10820704191835d27320c9ca94413f8bb600ac977813e80574bbc2ed876f046a3f0c41c850d091e00aa11ac91b2a4a0c0c508402b88ca11e4237847b1f6e3f2c7d48ecb0c8200ac29e421f860a2b9a109c84515c107de4e48ed483e71abc65041b19e8a06c476541a9853e0b920b3c27b06a9029e03480a6827f3a243b5402387d6168c0f1400d86460d742ed816702161314330802302ce003412885e50a1a0c8c1ae88390892137c8e58fa90412007410f8f80801b0c8c1ae86610046059c08682510bca143441c8dd70892) (ReplayFast.packedGroup 6 0x2d641f48100812b15a42249595124e050c05d80eb1c8e18c404a42e78bc6213c3db907d05cd0cce25f85a3030601c4011803d070e0ccc54381d38666171c2d181d30bc6213442790770f6e235c1eec5752b290cce2d1803d16962d445aa83e706650e1e01180710b46565c426906f26ea24945a840eb8ad2391ca1984d30e05008e07585c727b20e1c2d1840b0fb6008c05283dc804703ac2e393d9070e060c2b4801d00460ec41eec30114a50e1e00e81830ad20284075840b074e008a17ec5691f850b9e45a851881d700740c182fd00e20e1c2e283eb0b4611ac9ec8a3d07ba0aa417380eb28690f762d187130a920a7c51f438780e20bf42e293d9060228ca173c5c505ce0cd40c983fc866b4f6451b42fd803a176c17e83b10657103468342fd80e212fc18085c508d62cf213dce511fa106666ad8d91272646dca834183830601c413d8b530b46066213dc27b05b2171c2ce801d0a9e36d442689cf05fa023a149d0d512a909ee0388183007a0b645a54189ab8a323a0c1c0710312060c195827b00e206240c1832b0b460a4a195ca4127b62e3a0c1c183066a0cac1c38563007a1a9c311438780e251c401e8b770b8e153c45d432b830600f40c48071070e4ce451c85c706550e1e16c8a8a866b060c0c481c10a8617049ef85c1007a0cd21a6d33d1a890d2635889fc866b0b64195c9151515060e0c1859d0a9e229a0c1c32b0a9e060a195c01d07ea16740c48071007a24b451c86f102aa0f9451993b1065628da17ec3a7292509ee2e393d884e309c41578efe84e336247fa40238b46171c13881d5028605d48f580228313062413d801c83130bf40c48541003a0cd42a4854f0692334418086ed17ca47bc1d894a08693062400e83f50a9202842a78541074e07548c4817503fa318a19ac18900e22e5217ec18900e200f42a78b710b461f6c6424189803a062413dc3a7032614b20c4c03d0596007408e807104f6060c2ed82d9060206245a0427b84f62ddc5b98b710b8235ea165ce69003909ee08e818282032d645a781012b9907ae0c9909881af171421a40898b4651f499c87b70112329a00ec0d70b460074076895081af035c03885c5169a07ac23584bf16f1085e205861081af007406b85c701da100c0f785a327a60f842e38520841f421c0fac6a90961027e04f940483cb171c2184159807a0d2200ec071003a07942e281eb02b233749ec8a8e83d72d345bd93db1475079600e85a301ae2614182834c83a71f6c532418f96962db438a8b768307171c2d185e1139e04ca00ec01d031e12fc2d1820f0b46171c235853e8267213483b944f109e1edc2d183eb00465634065813302e741dc205820304f502fe3ed8c70803b063c00e8071169a168c05f817316f21a940c141738b462dec831884f0f6e008c0a18549286a2dfa05fc071031e007405f8b5d00e2085a05fc071169a168c08e85c50bc2213c3db958d017e2dec16481a50bb60a7c3b7871316fe15740c98f2f02e63dc20c7c0d7003a12fc18283e10b46171c0e7884d109e216483b87b70ffe417c830941f02ea063a0e7cd5120c630620c7c3890286074a06bc5a3060a01c441b401d803a01c425f80d716fa30442598c9881af168c01e80d70f761edc40e884f0306171c2f14183969a2de4067857681af063c0e7401d803a035c2d18183060a0b64611906305f221345fb90770616417c5d481751531060e0c1803d060a153c602418387c2168c20185c712d64f442f0838902ea213c3db87a303c500760c1807103ca168c0f582d90039079601e854f16e1060e038818300e2168c0f581f481af01c401e8541097e168c06b82cb0b8e178442787b703c90b2e5b582a385b22df20f2c18f1822073ea3e8bfe831f353c0118c9902aa31ba06bc4bf0b4615040c785c70806178442c87ff28f215042d185c70bc2213c3db93d308064f4402c884d034a00f41f0896b03c607941658133005a244c05480d712ba30046018777090a1eac3a7878e831f1504038818f0b4615040e741f58bc2170c16c8b8e83d7213c3db947d060a2d4a0e7c3dd0b8a12a20c7c03d0b462d2c20282eb031e44f20c1c03d0305063e17e808f0d524f3459c4183860a2d2a0b9c059030505760b881db2359040e4ef8c96812b48d488b4071812a073c03881031aae039c154886b11e1040e0f581cf012a0bcc2ec818f23a601c4081815d0b461c342e285e312e2213c3db93d90545057603881eb039e025417981030b4600f40b985d9031e474c386855d09a214dc22885c503ea03b49f18d8b07fe0cd43af8891112a41f43c487470d1a12ec35b84b714e5040e0f581cf012a057417940eb94262242038c071012a10440e78d5710d644340e0407183d602540e7803d05e607d407583870aba13442ec818f0a6e01c408a9425091202b46bc94ee81d7157426885d9031e14dc20b80eb00e2043408143878aba13442ec818f0a6e474c32e81d90e7644b42438111284905762ec818f23a61574268853703b21cec2dc852f2816057403880b5070d10c625085e2878b35ac53043b78e422a5a1accc0d0d0e305a1a6c79714c9073e0e784110bb609720e7c50d03d6176c0c693e50ede3dac2b48fc30a2614547db80250cba4862081c163286502560f593e50e920634081815d02c6008404a8569039d041e0fa81070206))) (q (ReplayFast.packedGroup 6 0x23c13a85e3109e1edc18782388307023c6a48274826b51f4596408f8442013c09a8183011e3aac55b418393aa04d41108409009e168c1a18abe826b04d404785c71a9204d4110804f049104d6110825f026a168c2038a18826b04d484685a3009e060c0018b2312aa2c0444887b707b9097e0278183211a168c13c829304be3212149d3f927461ed213cc95516022c8499e947c84bf15444e742218b8a097c21282210f420cd45a4425f8442168c1a486068443168c19384250442097c2e385e3109e1edc00e808f27f24f6456d425fa57e08866758135084a42341778a6482830fdc1d1814102b60c64923932b0441093e54592651905090605f85e284730f9caaa421f861e0c14533412187822c2a02bc05702420072109c01d27be2b7a106c967152106e652f891f151505ae00e8aeb27b62c9a0b1c29707e643dca17891882af0b6459641398426288a083c0c7181903de5478a6105662a3207ac067034503461ca81b8819b13242a4863a81931c2c0a5897281131434064401981ba1a6c1fd90c0801712fc001c0030112002c2e3804f00ae040400c83210b3e35444268d1b20ee41bc5738e11060208f456a4089809e0834066800b009e040404440cd8016167c0b54019864e002a001c0190202013c001800d15fe015c6b58b1a8007167c005840b009e003402b81011192002c20580028113277457840198016013c0808b0b0b3e05ac0dd400b809e04040058abd00ae2b0c2e08d51109e2134885906f0b3e03da005c00b009e003402b81010c1a006408580d10596178c066884f01ea2bfc83e934516110066027810101120064005c04f0202168c00581391575002e02785a3001a04040b1800b15fa0c1456e88c30d5255d2005c10b009e04040838b0b03761704465846b162a002c56f4107809e015c0808107043e013c08381011136013c2d180570202565c42787b71a9e055a083c8c30d52041a0b1c101009e058c1c2420d80ae040457b89d10641058e02785a30202242caba41579ad62b9a083c5a32ae903de4258abe81eb013c02b8101001600f45818b05113e2c02066c5db019a041c0668da102160c8c027810100ae183420882cb0bb60fd41208b290ada341c2ee884d213e0dac83788fb104209e412f86a910022b52066c04f02020b2c02b8b29019a03d2068c5db020e03dc085804f00ae0404005803d01a22c1207bc5db01ee041e6d0810b081e03ee3b38d07134e4c3a07bc323009e0404085805707ea002c84f80d115ce0c0456a40d19b42013c2d1840f0bb6341c0ec810b07ea0a344f0858b0afa161c1af836b053a09e40cd86a90896140c2a086c68033013c00c85a30202015c1fa80f501a20bd484f8ad481a3168c06840f580ae040457b80c995e616141aa40198b46015c080860d019203445918019166103462a480cd8812015c080860d0bba213483782d3247e1d7a064c05702022bec6ce8af68113060c13a8ab880b332b40448c78809f013c00e8059052e104c066404f803a567400e8059114603240278b6b0142228c04c83a3167623e411c40c98192013c00e80591146168c2ed876b01f60e8c6eb82388193013c00e8059114602640ab830b1671013e06480591146013c5c185c5216e222441485a30bc5013e064805911460a8c00e805907f602842ed85690b721dbc883867f009e0a5c209800b0c260414084816301a1032607a8059114612fc2d185c50192178c20280bf171903d600e8059052e083445185a301921e5c5c240c98b8a1d546a840bf87ce213c719885880b30074ace85a301920164047818305f202fa02cc0c90816016420585a3227e1ac44f2405987ce171c0d2811d12a60e3c07b87f90ff627bc3db80588193041c047824f019203d2127c2d105f22daa083c24f020e0bf4202829308120b5217ec107049e168c17e854908121c4c14f8c4685fb1004390863e85272d745c18293216d0b569f68c4a849f041c1ff824f080a10241a093e316b9093e083801d0bb61dbc47085a32b2e213483785490a1a0b642ed876f049e0f3c507424f88020bf4127410790ae0b642d182d50b8a178c426906f0ec207cc35888d9020e2d7216ac38f28f21fe483785c50ec2236416a8348879f15242e0850d0b461774426884f20de442c425843081f70f3c5bb40f78b8e100c21740cd8b8a168c4f44059a0de351484390770b8a168c1f382d9124e565410180a9005a051c07c802781ee009a001c5a306260f842e2838f257a562446989ef2a4e035c3fc80c1019a051c02c85310406000a07bc4af01f603dc3f987810a361b442674431988e4adc651442f871e549a1fec3a30471056e1d1815a80ab00a402a41bb80ae06ea19bc395066d0f9620993bc879b0fc42fa433d879a0cf21c3c5a709dd0c8602b832086bb16a4994433381b2183a165c9b5002507960ed88c48107076404141cf811e31020c1c32306b904060d2842e81d7173c32440238786340a00ec03d004601c42d182cb003a040407581830b8e073c4658a5e839f4f5c94d4183807a2d2c51a83c10f6e1ce45a840eb807a2d6453681e51815007607585c70202124408080eb0b8e060c2b4801d0596008c2d1803d1816354442787b72b2a050c1d38e58820303ac2e382cb00460ccc2d1803d1842300487788891052073a075c2cb00460ccc038803d1696) (q (ReplayFast.packedGroup 6 0x322c14f870d061a41b45e5401b8b8a015c0018059003602049ec895e810300741fa805900361714001807127be0c34a578ba28037016400e83f50b8a015c2d18071084a006c34d85490e2643042f08d190176390200dc5a300060404acb8aff109e031c00d4059803a00642dc873b0b8a015c2d1800300e204e408085550bc2035c4268081221628e40ec8059012a1344a0585d90b32084c541405980061c4c14f8a8280371edc00d831280af088400ec00300ae007405580cd104a04cc212959b0a962c2200ec0030156016404485c10b46178c426801d109d015e00180570b8a02ac9ef80cd0266566c02c4133861e2ffa066c101061e2bf2055c5a3000609d453f405780060224692884d109e015c00e8059861e31e200ed10b20de02242e0801d0b46000cacd830f0b0231ba02bc003003a0224692884d20de168c0388a7f15161f942028a152b360e2409a88ee8033000c03885c500ae1d042d080cd015601640c480191809033602b85a10b8a000c2f0884f0f6e1dec0668121003a021c9ef8c050a162b72066c0570b4217142f0884f20fa425c0668741061e2512066c0570b8a02fe001879914fd015e2e2800300ae02ac54293d9180a152421240ab800615442a18089084a04e49ec8adc80b32a141878c7280af168c2e2800300e21784426884f20de1edc02b810100b202fc06b85a30b8a178442787b7109a41bc00180cd27be30140558c02819b297c47e8a84817f323c64580ab921238fa04ac2a927be301a040c00300e20b240998a5e80b3015c02c81010b4617142f0884f0f6e000c2ed820d18f256640ac40598b4617142f0884f0f6e000c975830f1509015e02b85a30b8a1784426910b20de213c0018b0902724f641878add15fa1094151824115fd015e11085a3003a000c02b8059019a0c3c5454059803a176cacc805880af168c2e285e1109e1edc426906f000601c402b824f0fca55e4aba83890269015e427881b0f6e2134001820d18e631bc25c8c708007002c001404f8b8a150402785b70b461124173404f8a1a168c2e280710bb60c3c05580199c52178a001c0030102025400c855505b2152421281c1009e262c0b58a30809f055c515947315c9006602b81808007002c04a800300e2103c0408549084a177c2aa85c5084a013c26880190b76168c39d854100e202fc0ec85d90b32121c24485e3109e1edcaca8143134a141422681110fc208240ce81970cba4d3205fc5c50b4602fc212801927b2074a05fc1831435013e15493d928110066080805711420aa2001c147017e000c0388019009e168c202846d0f2e0c145714147817e02042d18555009e15240388b111e922aec3ed84e0817f02542d18081017e10142368549084a07e205fc54905e654940dd83e70b461714a1a814327ae078a04ac0810a920222040c00b0101009e83790770816388ca2790871a8a080c013408f8ada3ce2040c08f0102025405f412180e210941f988531a4902fe2d180bf0b4601c420985c50bc22134427906f0f6e4fe44938a31017603140638aeb163e10940b188010496212205fc5c50fa90256110808180e2023c2e280810b46178442787b727f2025420287e5142a02fc89e838907161c3435493c115b102562d185c50bc2213c3db93f920fa023c8778b14810302246b580890e420204047812109460224692884f0f6e168c04a8c9e824302246b583b6811f171404082070242168c1f385e1109e1edc9fc89272b2a00b40a18147011e128c2e293df0b461784426906f02e62b84124943515cd092638990cf15c505ce2d18071084a035c30386af162d023e2e285e1109a442c2dc873b00e20b240b98a1b03b2023c15484d10bb2502c2cc8a29042703b4241935e8243081c2e281210b46178442788590f6e1ffc9fc82790492084a13cc5a30b8a178442787b72b2a249c9fc882907ce287c51284050fca0c9415383b88243081c2e2959b0202168c2f0884f0f6e09e4187812084f304042d18a250fca2854aba830b07121c343548292840f01c400e8f1f003a566c10341358e1a1aa413c40d787ea0a52040c0810b4601c42e285e1109e21643db87ff07ce4fe4493959528fa02ec06b8135010e25841968df10cfe125457290f70e15035e04085a30b8a178442787b728fa0f9c038801d04420afc20280d7227a02fc1c586a929ce2fa215fc0810b4617142f0884f0f6e51f483e90b7195902062e28081084a02242d185e1109e1edc9fc959528fa021c9ef8ae4810335ac04040cd80e20a5c202913d0d52539c9a140818b8a081c0408987019a28ac58793df15ca0a8e1fa8071052b0a5c84f93428103143410380710bb60074acc83f5003a0a5c85d869b27d2518c04091e5102e1c1a149c10100e24f0413c830f143909e61f2824b082600740c383fb052e1a5414a82ed0586259415f42758f2e2a0a12fc85b1915092618192bd15b909064258b0083071f6c514408f8e2628a4403933280e317140c187a100e2022404793ed15ed022600e804f084901c63d080710b460222038c0710443567400e407180161e843a1808f001608842e087a104ea0074acd8071080a168c120863e80e3002c3d0807114e108863d085a3044229c43cb8a7484731abc62340718442023c3d080712b3613b413a407180e22b6c1818aee8443168c08e85c50f42) (ReplayFast.packedGroup 6 0xe0a1abc39b034a0e541558319085e0e24021817308924fb4189845310fe41bc95b83571001114e84b90a50dc6367c13a43578d520d5c0ce444987360b6c1ca82ab034a10bc29380748407010c3b840d984420c14115405187ee0f644d9805101b211220f7c3ef268a1f8c90d887f005a41dc10181ed13b607ba226c687037511261de8f1c868748c441e8342888f3ee42898fac88870694a634003800645fa220c003299102be00180ae8087000c02140138006004a21ec00312f110d60018cd28863000c848442f800639ba212c0031589101e0018ae887cb000c46743dd800629ea1e7c00317f50f260018b668773000c57c43b7800631b21c2c00319850e0e0018a9486bf000c4f1435580062a721a1c0030aad0d060018aa8866b000c5cb432d80062caa193c00319550c960018c648643000c6184313800632ba181c00319a90bf60018b8a85cf000c5ba42db80062e0216cc00314890b560018b1285a7000c65942d180063272165c00318110afe0018c808577000c54442b580062c1a157c00319190ab60018c908557000c63b42a780063252151c003165d0a7e0018b32852b000c5354293800630d2147c00316ad0a160018c2684f3000c60f427580063052127c0031859092e001894c8493000c56b424180062f2211cc003177908ae0018bac8447000c5a2422180062f5210ec00317dd084e0018bdc841b000c52c4207800633320fcc00313f1079e0018be083cb000c55241e3800628ba0e9c003156106ee0018c568373000c63441b18006317a0cec0031899066e0018b24832f000c5c94181800632220b4c003173d04b620585d30c9a22443e18d4503da1c344c64129830e05c2086c1650dfa1412084c5650a0d03262b581d480ab17c4240400fa9ce003c02a800302521fd400980c929ca539c11e800f0372065c1f983bd04a20adc0968285021a079c0848823098a223c2af876900ee1ff47e1410d821a06043b48168830301b40d1916909861dc40ce410d821a066a0b4c2c9005e208c262855f1f963d147e188e91d9504b62098f0506fe11743b4888f0a1a3edc6748f908253539c11e800f0372065c1f983bd052e42c4209818108fa0b041438f0506fe1da40d840c9a9ce08f400781b9032e0ef414b90b1082604a40c082c1050e3c141bf80c90e0904a6a7294e7001e065c11e81b903760fcc14b90b10fea05a48b4812d098604a43b882b7033906ee085810d088613120dcc21b013a04a20d8c0c90006004c38281b11f4106767e586cb1fa504a60ce82c08213195c26d802f0e3500768ba801c819343840c9922880ab53f4160401d810e3d5a007c00329ca539c11e82c9001e0fcc1fb82bb056a02b4147828b0752004c00e80d90ed24384a35805502da1c140f3888f0ab63b2c4638fc280ab46e47ed8fd31f223b2c7c0861f00a9007600194e529ce003c1f983f7056a08f4056828b003a0ea4009838907b602ec084401d803a464c02080450752437c3b48129019225143538f568253159428390e10e0502b605681292989042608481b90f6e1fec2f641b9a1a2093a084c40511cd003ea7394e5047a0a5c209800f021209bc0e4831f07b2437c16d8e7e801f02b400794dd23265314115821b033b0b6c315828e832f0a5ca5690c083131c4c0c1d053111e415a0c0c62b05b505ce00184c3196505ae39e873f01c1058e06280c7174d0566317920482af08641fb90b10d42491a0a3c3bb24b10506001822282730aac15682af1df904d6001805902662e046268407195e010c0908c768267000c02c8caf0006010c63b88a3189a1024090c003291232ca02cc30500b1040669883c9004901660788059000635aca678cd518664cdc1c78b9d092a0be408087f880b3000c0788405034a016464889ad192a1c4c2e593570246224444b87b70f9204845ba88a305f2073a02cc0f100b2301c17c8c3f01320c2c5e340598ed210142e58135181604cc2608d4d00b104d61f0840526ae224427388970f9241f43db85cb0e2606940919345024204d42608d4d18f904d62608b6c82430fbc2d78405024104ce2029357112e1f243898c8b16ee451c4bd8c431b4a0e241cc896282430e0c6d24101a24a31aa078c0030986010a06fc5d31c2503360668b710dd62dda066c6ed136102fe05f821d1ad240a43939058817f1b8c4218d69209a1cb481540ab80062a241c78a94812b02545f486ed1789025637586f1179502260788f268103114429b40758006243a038c003232d01666458c832622323a02bc71308164e5a00ec7710039013e00180de807b1a243438c0c803b000c8cb8a948037000c65240198d6208e2006c6db10de21c483787eb27121d7a001c003007a003403893a10bb64a341fe400b8e7607940a040038016007400d8089093e17142d08019000637ac2f1807500ae300200ec01b0112127c02c801d000610940908081009e2bfa044c059003a006c3a08003027206e4040c4250a96048202cc221003b006c2d08019000600742e283ef015603344128133084a013c2f0896100af213c33f87b720fa1dec66c9097028602ec3719446803b006c00e849f011217042d0801900060c3c2f18c6f109e1edc83e877b212e050c3718e46803b006c04485c1017d006e00180710b46007402b85c500362a2c58493d91816109468d854b16ee))))) (q (q (q (ReplayFast.packedGroup 6 0x20c1ee40fb874a10a4407909e81730a749f980b905be437c870899081b717f4ae8408b8c0a479200fc4c3011607c400f408b8216007c045870d01b608ac1f785af01f61a243a3891d0445036e257801f0b5e0fbc97780430ece517c13992fd05ce0b2c0c080db12dd042e25594a8803f010c00f821d074a08f4045870d081e427c8ff83bf02ea343c49e80ed272a05a200fd2ef00860a9c045870d081e06641df83f30526084400f82070b9e0c741b6810b05be0b840b480ed0d52102c3b18e22803f06641f9825100864bbc153808b25ca089c92a801f06f60db40e6829f072210ea0ccc25100864bbc153808b081e4934210829f06da0dbc1b1814b1b4205a40cc8061051a007c4a4915124a90a3631792008333094415383e70e1a457c328922529360a4c743834d03bd022e26180430332022c1d2821d25de103c190829307e60a5c290828c855f1c4c649428d84de008c873923721be457ca4c801e80470a5c349802306c907be0a5814d191d0666045819903dd094e7c882531f01066697783a7074a1d043b381f10a32066497e84ea83e31d04a61419980260ad42038199283907be3a0808b074e4bbc0b686a703de07c4261843505ba0a3415742dda5de1d0421a86a7074e05b40a68f568217104c085914d06d624f2146c14b1ead07c60f792ef01160e9c00984c10e821a9c0b68435056a4c9c19641ef8e82130c3b3408b851a022c8c483bf261a03b420983bd070205d445683f5219610ac97782dd03de52040f841ef83de2cfc1808b5083df07bc1118301051d07be35781ef166a199c3768393204e521c81941ef83de0c042608b3c85bb0e7416e8b4706022d621cecc29156a2f8a146c08b23120efc98680ed08260ef41c08175115a0fd4977828d16ee0b74645428da5de022c8c483bf115a432c215828d16720c045a5428da5de022c8c483bf261a03b420983bd070205d4865828d18060b767859084851b022c8c483bf261a03b420983bd214a21fc83b906f25d909a68e1828e81b71a24153408b88264bbc8c483bd07ea0fcc1bf8381047a0b7413480d50982022c14680db04e60e74275c30105950e761c887de84e70c0420340db843a090497e82488117036c0c3808b026109a6977841323120ef41bf82dd07e608f447d83f507b61aa43518273073a13ac91b826889d746241de83f507e6104c1399309070211b4354817523850e76209837f047a0e7423fc47f2b562f7a23fc6890d0e2e9a1ced30908260dfc11e839d175e13ac59a439da612104c1bf823d073a2d1c59e81ef167d0e768438891103641f470d8bdf0de62f8a139c41323120ef41bf823d07e60fd41ce851a84d309a413282731fed0e76977841323120ef41bf82dd07e608f447d83f508621a8c4a3839d241211fc13d439d91f610c44a3826901420e72134d02504d23fb21cec39d00251486209935a8a37087411587150425146610e822b0492519c1204515854e0b2c38a82be8a170c2c1694107818a041a284c7cb009241fa1a9c3ab06a5140e17d830f18910076353816d003913a62ac87ad06ea4d3224dc40508120672247c14d055d0d0e27483428893031c10943038892044e07d80430226110424d423787421dd2089c2370606044c7a488a3091e101a089c23701f6105c085811303b2230c451829721be438449e899b1cfe539416b85090a050e2e15a838b0491142668e830b048108de07d830304ea042ca7282211186105c14b893d0cb6044c2d788a305aa010c3b681d90036437c890816b05ae0aac1c8814b097e0b4434384ef20623d5405d823705810c0e1828113214a21fc83780fb1e920c4c492801a822703ec02182d30946010c07d8f490606228c02182d31ae60a7a07dc4111c6a010c07d811305260c86180821c81f712bc07d84111a0e0e9418082ef047107be2d780cf09dd03ee0f780430822044c1e7810b01f636820f7c04327da044c19084090ece3ae4a4482ca8227010c08941a787de069c0f7418b85f2062a283c6b12112470c83986f91121009e2e9802683df174c2d6868707de25bc0f7449b8d7e126a281c2d50616092218bc3172035069e2e9951880ef01dc28181a703663d7a281cebf03563ada277c68712ee4d12276c22105f208e2275c5af1d3d0f4e1e987ec81a70a6406980b909161a72270ca170025136e1cc813c899f15142648632827b101409e44c59ae60aa225dd3ed055112e62a6887281a315340684225872a089225bc5d50ac219ca259c2d505f20ee2258c0d906160c0413a44af9b42042c208804301f512ae021876689530bbc20344a785a6128e17c83b689431d9c292449f893e0f3c17c8274893f0bbc182819c89371db47eb449785ea0bbc1154491a6ae328a247cd73064107be34381ee89130a4c0218294844b172c389854d0449121e2d8861882930e840a4446f9dca3c1c0da8f0c823f3b0c779811f1e4511b65028b4f0d122e32235ce4f1ace0d54345829488cb0f440308352885f151419642eb944e055a11fc35705aa0e3c15a80ab085e0e240098043053e08fc1828406847f037411f40ab88920d5c05581e3071e050415a40ab85d6013c05542eb889205041cc820d07120bac16c852707ba114e84681e485d70c642ff93ed1a1a466412283dd05d647946cf82948893013c1c1435787360e5415583570282) (ReplayFast.packedGroup 6 0x2d4c4e082e283c307841838a4085d30e848ab42e3968207841868a4083c307845a982e105c62df20f0c0f103c22df400f8b6305d20bd45a042e981e207844e08b7c85c70bbc00f8b6285c30784078830f148107861828b5305f22d8c187830b14822d0400784c10669072e8448222838f10c4a1d41c3804612f40e141838baa060a0e1c023151e2a3424285d71476102c2ea82a90b7e1c4c2d686af26ae0784448889515221f9c3c484b50a1e15940c1c5eb0305051e24384730b0e478205bc3a7005d02ce1e3949f028d024649d9348805f111c99b80b3088e072c0e181c7012211f405084bd08ca1da4239850d034a00bc05b422d9476074e1868b3a81ef031c5bc40b7841a039c07b40b3814202cc13780248167111c99b8469016502d60ee81db04cd02ce05082f30122111c0e181cb074602d405984870be616d405b40b386d2070c050836d0122071c2c38fdf04ce223c0e9811701660b8205ac3a30396070c23e80a105e610ec22381c70bd617bc44780b508ee188411682e30a264b3a171cf650d8a3d8a116cfaf0d8a3ec20e9cea12a6102d61d180a105e602440e181cb016a02de06686a703a502d61b4836306da028404880b509ba45a41719530816b1cec05081c3038e3f7c13381dd0b3202d405b82e90c2623aa0e9cfbf03a63d9a07bcee11dde3bc41a18eec812308b4050809101ee0bca116c1c70396026c0508091045a0bcc0e1885b0e26009423480db240226dc21d422d85e603dc2058a4f05e60e241d18a7f0e26199c9ab80251126036c3c3822d24024cfc7bc832f1e7503de1c48eae8123111c0e181cb0712024425e81e901ee0c3419844658baa46d4234925281ef12543fc906f1a8a1c342294091888e028425e8389012229440c58a4e8123028422384bd06162a3407b840b034e0efc017c09b0122071c017898104ce07740e181cb0e760fec784845388d214ea226c44d149e0bd4538444d861a0bec5d94447874e028421a443b888e3d8221ac04f004510ae2e5871302791076ace90b7059509de2a2827687a70f541e943e58cfe11aa1d7c405099d055e1d7815687bb1754274435387e20d4a086c5b902190cf61de833c864b16e419241598caa05621dfc173152d0e761e18464872f130c08940e587de03920f0c5cb03c1082e0b589bc802305ac1054005802200121c9c2e702d23424212406380c6073a1c8c50b04390e2e43582f3275a0702038c071004504060808e06870f12fc25e802287070a5c1f9840f07b10e0625e80ac86cb28042cc4355890212f4295434d8d5e079a13bc277070e1bac2d383b510624d521a0c39b0f3d0cc65e68b3b0f8e2f3a0d1c0671106068a0e4c1c913850cb62a987f6864b1bd471d411b802e004408d43218086054218ec48905de0eda156c307061a08aa085c063076d02ae0a080ab061a03ec12040ab8282047408582ab055a0b9c05594fb03010ab60a082ab1ae64fb415643178296053460242df9b46052c96142dd83c60e2c16a40578b9a015a16cca0b1c7d00361ca854d0e26172c00642cd818e52aa15dd4dd06610a561d3832a851b0e84374426f8e260bca0bdcf571eb21c747a941778ba6102c83b906f289e1d7c9ba81750e1a0214179402d87c6101420d87f920de421c2e990771c2627bc3fd907d0f6e54bc3bd85af1c36425ca518cd90c3e1b94016897b059a05ec0bb80a90e2219bc3bf422f925244ba106c24d138a28f20f2c0c7018a306a0f1c1e3072e0e4415541e384420e34120415583c60ad40aa832c83c7052c24741d38a263eca0dcc5cb0e260e6c09e41a9891a19e40d44185a612044a0a8c1410045018e85b88890f16018c35a83b880c7018c0a890b710fe41bc206888510620e9c92683bd030a0f247388d4504de06e20c2d24d077a0e9c6ab822f03720614482832482a31d0421e83dc80c7067424d94a280b711341db402383c61434031802300b60b641f281e5057605440e9828d052a0fd415d94950a3e0832146c0630046263a0f1c0630046016c16c82a91d720aec73881d307ea0b649cd92e303c5079603180231d71018e0558383092a1fe4837945703c9008e3b7805b051a0f7497782bb00c60aa416c87672906083416f81e300460b7216fc2bb29061d9c1d394930f6a51f41a084d10aba0b7c14b8a0d155a467c2d6835485bf0b74106406385b2103410283410ece520c9ba871327360fd42dc820d1126225c6d281e30726199c3c387c901da0e9c39b8733289e144c371817500c61d6a16ec3010529018e28681e500c61abc18b8e6b202d0a3602d845305b109be0c992e880b709bc1c183e10156016c09e87130b1109ce1f8890c84df1044137825d03c509be97782bb072a090c0f290cf11261e1c9f682a90a9a1cdc33380fb0419090e38984ba844f16bc1218506842316bc27741f180360c2c0f3405184de01420e6c2d305a21c5413a419987c60fb413a410b87ce0f84155405b8b9e079202cc0b707b1014e20c805880471d9402181990046073418682ba80471d94021830d0046432c08540238eca010c33f805b07ea107402982d905ea0f740118ed8839b1d9402183f5034a1d6c2dc816d02963d04378830d068106663b2804307ea1d2c186820d28c60a5c085c2f507b9014e02183fb213e0834206842105760e549f6886b0e26014c012840906c6)) (q (ReplayFast.packedGroup 6 0x7dc09786a7012a292c5db8089166d054e0ee81db004104f617b823505a504a6101843481ff4b9c72283c70ed219f40ff40eb802a030407580f9147d03ae01195bf02ea4fb415492ef031a2a0c112801281830fbc700887f221641bc2d68485210a1abc2e78211219e03ac92193470fe612d4060851700ba03fc409845881f3102c0d3401582522a0419782f1147a04a454080150732294429382f914e500561788a3d02522a042e983e10806106445f8023027a10aca0f83970e1a0aa43fc87fb20ee41bc0bb87b7153616a471f88d32b12004c0a980a9002a03e4539412982522a340aa87911535055601182f1147a04a40c38a8c825304a4009840d25fa055454f412985e228f40118129055239c49d78a9e8253008c094825d153504a601193af153e0fa41d3931b110a20c443f906f081a137c19182f1147a24141548561032634140ea8d4500761c3409442f1a7da0aa41b28a8105fa004c01182f1151a56fc0ba8df5044a2a7a1b2c2f1065f4bbc54642f180460bc499b801285e335cc25d42d380ae0aa40918a6105e2287c1f082d314ce1e4452f832f05f22972197c2fd146a174c293801514921c3426d42fda66e008a169c0570552048c53082f1143e0b4c27d8a5f257a1fe48378a6885a7048c3b482d285e3048c530839b14ca173c35783e1217d0b4e02b82a900460b4c9828a6685a7048c53082d314da547498d907d05e2287c01184052a5e4ce41cc8a5f266e292451a852710da2972178d31b11161ffc4d442d38246298402b82a905a6299c1788a17143d0bc601185b526910b4e9828022830f0cbc95e4123824629b4206815587ea4ea4011412380ae0aa409193ed146a10cc0118a6727da28d420585d30b4e055443f906f0ebe1c342068a5f25fa287c2b08193074e061c47f4155a1de0552091c0570552048c9f68a3484bb15640c983a72b5e11a40ea4123825a008a02bc12314c2015c0aad2ef14bd048e09181551469048e9c188970f9222443db82d314da048c20287130b9609744548cf90b5e07b40728da485a7097452f85cb2706224444b87c902aa28d4ac28a1f094a299c26483af0b5234ec3f384ad14c90556011933702a909761e280578046015c50f825d14da39c499b8a3484bb015c50f93af0045015e1ca854d04ba008c1698a6d1bea015c51a42d384ba0e5425c425d80461b8c37687d714d905566b98a1e82a3031c0628c1882272a7c0678a6c81f70e34165408f85a6105412e80fb02260b4c011808f087a0fd42dc875b0dc60544055833507ce4fb4006838a82a3055416940fb81f6044c0a882ad0045054607d867f022605440118071233e0c3417e40fb81f60b4a047c08f05a7044c21a408f882a09740474155a7da0a8a047c11302a205b40aa93ed011e1394217882a851b0f943518fd0841f13d4951405980b20d920fcc30b089906c61638c0c832f41bc1074185830a32ec3458c2880e7413c8168ff91db6411c039905a830b1a243438c1880b301642cc4181894e0a3424f4133a11a081a016c02d082a081c0c281811a3a066c027802327c604ca0c2c151030a06c414682f103cd00b62028207032e07e4a51802d03020e6414681e68087010c169934510fe442c07e801a872f550c24a433d8086008a19ac14b0155013602680ae864305b47a842a3866a4bbc15a82a306420a7c203819b21a6490c1dc801f00460bfc07d824886430a8c2038043060e008a151c2a300260a7c02180230642035c19e42a385460e5c00f83b908124bbca4482b4872f008c3a0843c867b0bec1dc4335897a004a184c85b03c10bf610981e704820cd41e041bb83760b42166c47b28c10afe18682fd06120afc181839705ee0b345eb8d3d0f7e222c1de840107ee0cf2200c297082a07641ec93531cfd0ef618c833da6722f02166c1d90e7616d404183fb05ae2f04a3e87bb103a0b3419e875a859b0a5c0ec873b05ae4d0c5e6867f059a2f3a1cbc2fd142e0afa17ec2fd08010c2617e839704920c2416a4397823a054415f84df05fa078c1d98442857f0c3415f4335a6020b3215fc30303b20ef41878bd117ae1cec17b829701060b5c5069343066a1a5c5e683e712b221d407687b5072e0afc24943bd85fa100408e83bd0b1110c62d889c720fd0ef627c82210af212f41de4401861a256a1dec30d1799074e18781d2872f0c345e74385804a374c39387251f710d7e08b8eb2866b0c3c5e043339d7e04947774303823a0c3c22642fda66e0bf4181959d061e0bec0ce430385fa0c0a085c10b039d0c0e17d8307079d0bf699b830f0606567415693b1077a53ca17bc30d060e0c3c5d242bf8d5e2f3a08ac0a5016d01b608b811500da56fa0ddc333058e0bdc01183350376528c15f41bb858e0ccc17e838503750bf617b80230e820d7c0c2800f05fa084c1cc802c870b0bc41468212866b100c20082fd030a06ea17bc33505ee06ea19ac741001e0c24109433388320e140788434858f0b1c1878a62865f05dc3fc42c7858e0cbc00942c7858e0be45fa42c7830a0b1c5a7833307460f841ef4333830a2d3c1638c0104f2014c419897b0baa064ca3f8c1a858f0e3c1cc8c01058e2e9a197c39b092a1fe48378397169e421460c404d86320fdca178297066649b4209804d05790b8e1f0846085c33af47ca81af1eb507861708b7d03c2) (q (ReplayFast.packedGroup 6 0x41f41f78cd91c36425c3bd8e3f017619fc3718143288e093a001c4190002023c258849f060a08f4147852701f601ba000c08f009e0cf4001829f084a000401682b5216e21fc8379085033500060478003084a013c19e829f0002008c16a823f0406100c36c86ce805b1034027801b867a1282001c29500b6014c0278023054a02ac19e8003005a03040dd80dd0099000e02780230156006c001804d82ae0132029c08f009e0cf4011807900a60b6c18982ab0816048203cc04f00460a94055833d0112026403c81bb018207c203cc04f070d016e2588001009e008c04f849e808716bc1f7800102523f2c36c86c91d3d000e027802301760374001400180864bbc021808d000208f4027833d0301010e021808d000208f413e8283050201e40948fa11d9602ac25981ad0652016a021c08d1382010c0468001047a013c19e810b00f212a4027833d004612fc97e851480870234000823d00860234027833d29a50236027833d0ece000432a922502b202344dd808d092e0f34027833d0046007c085408d80f2013c0118097011a0b741018fa0811b025c0008655011a19b204bc0af012e000432a8159244a37bc2584097876601e60008655009e008c0ac8079003e08f4336922509620a944d195ad017606ec0f882110155023645584b080f301e4954804f067a042c011959d011e010c177828f083a21fc88584bf04f203f41424079809e0cf40448001004602bc140849f08f2080417581348007084416840018002000c14492ef01ae000c31780791102025a001c0d7011a000a04bd4e1015d000e027833d0eda094c001408d8002013c0118079012e0fcc04681c9003e4bbc19e810b011e046c2f3864f0d7901e60008079014612c40278023067a007c7228497021501e6027833d0ece01e406bc0010147013c051802280f305d4258804f00460cf400f8eb90216023c22082ef04d101d6206906b2499018e055808f00ea0be403140038156023c06c800329d2088a037c0ef0155016e04782e703fa073a001c08f009e088c125822704710006001806f000201e402d959d01ae037c12492fd25de090206fc003074a000206bc04f067a037a02dc0d700b5037e1d2821c81af010c24b82ef07560ec416592fd080d016e027833d04720eac0854043809e0cf418e400380f2127c03c804f067a129c0008079071201bc04780430cfe386c43f906f0006067484482da8007023c00186ce808704a40278023008656b414384ec8087010c7e982f900b5010e047804f0046067416d804305a101e6000806f009e008c19e807901be0a1c06b95ad001d035e0278023067a035c2448131060a05ca098c04f0233007c01140d78002035c1c4804f0046007c077c08f051e066442e827481af01bc03c868901ae3f4a06fc08f00de088c027833d043a0d34843889120fa386c027833d043a008c34384bf0425035e027833d0ecd01e6047804f067a19fc03c821d04460d34adc908680f318ac027833d00f243ac06f869e80f321eca734001809e008c07780d705160184000811905720adc10d813110460c7c03c4119809e0cf49c2942701bf19dc4234001865603bc678804f067a1db406b806f01be4dac085846702320d5c220900b1dba41249278000823340d4167900081bf0cac24f40d781de19fc0378663011e013c0118119131204c406f80d7219608e443181ca81bf03b40478223009e0cf410e867f0442386c43f907701bd0466077806f0656036404782230442100c027833d043a19fc0118cd724361f0c05d813101da392c0f340d781ae03be0278023097e013c19e93a501de013c19e80230406071a077c06f009e008c19e82a50656080c0dd80ef043a1a1c7e940ef86564dac15281bb009e008c101808f067a02ac00785ab0d0e042c80482f9059e0b6c4d582aa80b7013c19e805a81af013c19e860280df013c19e876700dd02ae027833d004605cc05582a701ae0a7c1c6928f009e0cf405582a7004605cc06b829f071a0f840478169040e03bc10e908d110e07d408540ef8156395c06bc04f067a008c0b980d707520c2c10e40d7809e008c055833d02e60a9c1f0808f02d2081c846838f07be042a055c04f067a008c0b980ab060a1222055c04f067a008c0b983910742023c027833d02d2081c01184a320ea0c2c4b14071847e49da027c071009e066c047885b0849013e14a804e80e302ac047804f023a01c43b383f5213e0c3411140ab809e047403880ef0ece0cd405583f507ce427c156811d00e21d9c1fa909f02820c340ef80d7047103be0f4811d059203bc35f84410231077e08e80710ede1d9c1fa840d061a0c1c17d909f089208e411581df052e53620d3c1bf059906361458291008e4eea0c3cb39168e0fa4376800c82ab34a46d940f1a33a36b46f340c981e22a44650830902aa032464c4155897a0c9a064c0f11522032458783270bae32842e781f30f9e16b4624841702aa31cc6d183e70f6a36e483780ed100207ec0cf8ca882ab32840788a910f9e312414b83fb0e763822064d337064d024626c8dfe81130224048812f0ed2158c0c980c908a6029492291fe825f0e9c3b440918ece02262b180890986517c0c98201015d02260388563032602242338dff0afe4d22044c6bf00e24cdc08b85630baa064c2438465012207540f5836d0746) (ReplayFast.packedGroup 6 0x58c67341cf8e1a17420e6c5af0b5a32ea0e5c14d03c1011e09b8047004107260388794838f053455541c581d6291a0d9c07903a104ee268813a835f182407040e9808603a20cec5cb256e35149bf8b5c82bb0be452540b3877602ca0adc30f05f228da09cc473034e045405a809b0022114404b80af033a00040cc81d1009e099c2c78591053a138c0ae4011814a004202fc2a50d46039c09c4037812e02dc0e8815b2489004604d846908fa00447d681a50a1a025c05b8473037e00dc3978faa806f403c808901306863d2a008c09708fa11a405b81d100224ac401b90110366404a01bc1af039240ea008c09708fa11a405b8fe908e6025c008819d08d214ec0d380b7006e017c8088729203247b480a90df0d8a405a0ddc34f2479017e04b819d08d214ec23981a70e5e437c0e340378c2e025c2348001016e0744239847d034e40e47b781bb038a400c02f803724ea08cc32382c91e26410a01bc0370fb244a410a832302e1071623480b708fa404c04b903b033a000413381990b2214ec0e88473016a069c9228377053a0dcc3969045047648f20ddc469016e11f413290128023025c234800104ce066426b85910a7611cc23e80b5034e02dc0dd8011207240ec8098f6f0c5200dc0e29003248a0ddc14e92d503931cb482241c584aa017c0e292750466191c16486bf208507163ec9129042a4a2c1918707208900460e28010838f40fc39586c5208247b481e4011812e0674234800104ce066426b85910b1e15fc29d80af08e602d40d380b70e32004415081c7035e47b496a870701fe104c35f41c78c3a403c8088f6d1ffa00dc12c91c70e521f6480c9129258e1c1a0e2c09708d20004133819909ae164429d8473016a069c05b924506ee0a7496a81af036640420d7c72f035d06ee04b846908fa02dc7f441a7815e025c26881a7030106ce3949018835f1cac820411987f604620d6d3fd0f8100b601681dd2179068e3189108812313440c04001812200020cec4650001060e0c18000828f051c000419bab5e00020cccdff000106068f0800080db01b4000417d886200020bbc355000105ce0bb800082d314740004155a6ca00020a2c509000105061ee8000826b37d40004133896e0002098c4870001015602a800082130424000412d825a0002097c4f1000104a63618000824b1e7400041218ce6000208dc64d0001046622a8000810b0214000410b8f5a0002082c7cb000103f683f800081f756fc00040ef8fae000206fd3ab000103766b8800081b3359c00040d7a60a000206ac8af0001034e99b8000819746d400040af8baa0002055c5e90001028e2ac8000813f159c00040998aca000204bc5610001023e2af8000811b16c400040798ad60002038c5d7000101be3b2800080c7130c000405b897a0002029c5f3000101462f88000809f17bc000404d8bd60002021c5b5000100b62d980008053389c00040278002162c2c88583046217cc26184bd00c21cfc1ea873d0e76009c3b4802d08fa043c47b8467008607540eb8137079a064ca35802910d6233413d817119e60134020804f058a11fa027c26b04c2236c46a893911c901367108e1f0a2238c2016c0010e76162c2c185f3097a00b4026807b025e266468f8d0a809b0004016858b0b0617cc25e8043009a014473a80511c4a1cf42c583cb0e760f442c8872d0e4e3a3c749885f009d01461e5873b07a2347cae98921009f0df40c981bf073a022a026c99919ee348c67d40438e7604ba016c0010b16160c2f9873b08d204bc0ea845d2ba639d419d8e24805351ac47a40278462009c000858b0b0657842f940278002162c2c88583046217cc0148473004e130c030873b005a519402182730ed1010e1a58501273900b61d58768805300040138231097a004c0218d65064636fc67088df02aa06bc1a58d8f1b9e00a412b836b1b5d00a646f8627005208543e9880b23d236dc23887291b85009e0008231097a004c261802d004e010c6b282bb19c2049468a40439b7e06cc6704027800208c425e8013098601841ea846908e6010c7f1804d1d2a0af4000873b0b22162c2c185f3097a53f423e84690026130c03083d5079653741c0803923f6267c43e804f10d6068c01381e10692151c73d404f8a6a46bc29b404d8e761a8c6e3890102963592021c0010026162c2c185f300c20f541eb83cb0e76164415d816d28ee00ec9098017026e0244162825b10d6009c106846d1a5900b60008231098612f42c18591005a18dc6b28505010d00b603083d507ae162c2c1873b0b220aec0b69213058a393c6e3402782fa363a011cf951eb6144c7c9401b8662293a001c03724c50006000804f0232013c19e801b02160d1c047804f067a04cc0b440018156023c000804305b5000600d8063080a006c00081a5011e013c19e839301560f8c000801b000653ac89281e30389006e00d802d00020694038401b8742006c97780ae8037000c1fb804f00460cf400d80d5020a034a00dc01b0006013c01182970826148494680508037013c00d4003804e013c011801f0006013c011833d097e073200dc40f0035009e029804d011e0f24027833d004e0eda029c2ef0099009e1f686890002013c85285af24361f8c43f80cb028a0534013404d879e0a14047828f009e0cf414980010d66451c13c87c30f6e)))) (q (q (ReplayFast.packedGroup 6 0xd6a0aec2190e3d01960329442808b00040318045093a038a02bc81f00ad05660468d5e821b01e4086413f813204fa0a3c04304c504f604693fe823b00b408e413b80862ee209cc6d7041d02460518090820f028c0cd40e5811a140205cc079133102be2058063080a28ea055c063020e26bc00a409b81fa0414051844b08be1c1405c409588be02e2043c001011a017c27a92fa80e301c419192fd03de1a9c016816d0b3501c619192fd03de1a9c016816d072a0c345f48071074a3d3a038c32303de00b40b683950646025479b404d80c60c5c18380868003018c00080af009a07041fa840d10d6109a026c0ab009a3f0c057809b0003018c0728001015e04ec17980710b1604e41828d6b146a28e41fe815a82730c3c072c063027601c400080af00f20bcc2df8b7b0e261abc0c1875d112a225c3c4805700b62de202bc5ad090a033c28787e88003018c09d800101ca0c4484388910f6e070c05782f3060a0f846b5805705f2025c5378157250208da072c06300021afc03881170d82000442d830f188d0006031813d0ff203940e1813b081601e42df8495071204e46a288970f9200040f6413d80c602bc9bb82f281cb0c3c42d840b01ca328403180af05e616342c58491040a224463887b705ae34cc60740e580c602bc09d885b05e6069409e80e5194d04f6031813b10b6129463881730f6a0f0402d8c96800305d400081d4827702ac031805b0026013405792cd05e504e603180af04dd04de26984f30e361944240413380de2102093c2fb1889048e1fc873b05d2382208fc6ab0d5a1b9c2fb83150da50476031801501a622f45bc411590f61c8a089c50102121354008c01128ed03fe031946501e903c688e859880d7018c04684d100d50356031850314ee0be454840978606018c04b815d0899008604e80930041033e24284b4817f078c12340b98276066205bc61506b902d626a818081670bcc07781c08143470c51d409f81e243b204dc02d0a9a0a8a04bc25103f100960318a8b004a097c5bb402581f6025c012819f055d025e07d837503b2018c545802700b6320c64580330f9e0e0c621401f805a2c240b681ef0d4e3d040318a8b05f6310c04b801f22e9025e621802d161205b40f7825f019a076407d8d6511a20c1c60540958dda1bc41d28095061a0bd48ba801f18cd0226077897f00c60c348ba407582da025421b8f4080e701cc016801300fa2f7c97e8bc280e701d4016811d011201c40398eca811300b4009830d17be2f0c59e85af2672102cad08bd9025a2f6a03ac075061a2f0a03ac06f005a004c18692fd17bd01ce0099465026251dc3848f44806f0e945ef92fd25de2f0a019c02d0026018c0738037018e00cc351807300a23bbc779807501123b840a581b512020e7c775408980c6039c06386a31de6050c22b87b50f7641dc3d2812701da0374236939f030901d606386a300c6039c77980511dde00b4009807d036e11fc1d28eea80e7018c0738e0b006d00ce03180e7006e031c019403780c60f9400a82d3019e00cc3518ef2805f018c0178037002a299c38a82ef155629dc180806f01aa18b452a4037805e018c07381e5006e306c6f58033197900de2bc8307185e00ce0378efa805f00bc64c8c1105663282017c063043d00460df800180b6028401680a5027a00040508079014a026c23e811503a221549588385016a00bc008802d0c960b02008c6d5041e00b407180b10ed21cec021804d0b31000603c80a5013611f408a81d110aa14ac1c2802f004e00440d38451037600cc0cc80010b1e05c419f80370e323c1435f80fe809f313c6538c9f0f9e0efa017c0a500f200b4017847d222500b603c802c80934bc49798993009d00b6044802d014202dc214806f10d60124069924d25de0fcc09180a5060228cc52d8e711499012602d8048809f1c6c05f4049809200b4050959d01cd0126024802d014202dc052804f013e11f40398075061a058a03ac3f301661082039c04f013e022401680b7085201bc158808b0709013e01680a5009e01cc01680b7085201bc97786a7056248043e8807480e7022401680a1016e10a4435806f2b3a044c0f283ef04ee21e40a181750365013e01680b708520294037924d25de0fcc35392550d4611f431e404988e600b61d38429009a013c1d381d725de01240ea813702e213fc279808d0322008492683f31ab60f0c6ee80631cd2034c206802d09fa484c073911d08be02e435f835f07ca01ca027c04f0902022488883a723fe117403a405f8c164aba027c04f0b0e048403180890382025c095404f812e103406983a71cd2018c0ea8191249a10a46ee807507860fcc0ac805b01ce013c026859900be0d7c88e80db817206a202fc6a301ce048c14681df0e4e017a04bc65101120e9c92681d703aa0fcc1bd811f01b619b2039c09700e5047e977818c812f047c1884089812e04cc0448193027102de1d880b6812f0e9c04b819303a9027e04f8147075a05841f8816529ee3924ace814683e3264c10586a2828f059404f84a507461da40a3909483d72c349cd8b7a8047018c17084690046066c4358fa083cf0f1c21141138226031408980c71841009e1e1802683c715bc40640e58b5e0fbc2e68713081639c486b93751b4a224444b87b709ce1f2407281ec83bf0b0413882d282c7) (q (ReplayFast.packedGroup 6 0xaea0c8c3330015063600082cc8317074c0054185857e002a036c06300d9060e031922e82e7018c0b94059800201620b8c063071505be031822e82cb216c0054131800204c2053c063014d058e126800a82b700042b9415780c64dba03fc07f0015053e03189228283000445c413d80c6506a093c06302dd0486031886a8233018c179411780c60702088c7cf00150436031844e820f000409040fd8782002a07cc063120d03ce9be800a81e3377c00540ed9ac2002a075c0632aa1039e031946481cb018ca8740e380c6531206bc5790015035600092d88197018c8a740c7a57e002a062d0210015030e0318001239d030603180011ce502f6699800a817721d400540b98002474a058cdeb001502be17f800a8153018c8c940a58002032a051c0bd00150286061800a813f000429c409b818a002a04bc0c70015025603180e680fb01f400540818002166202ec3070015015e186800a80a70c3c00540478002014a020c063000243c407840338d160d62018c2fb0015008e5bd8b8316f22304005401d824e002a00ac0630016045c35f80f31e49002e031800b00b603ac031805b001600b400980230a9a0aa42a9801d00de2aac00a93ed148d0056031800b003a01bc55385cf0d5e016c00a8485210a225444b87890f9212d422884f7020d008e031800b003a01bc02d802d002600540118099004e00c455384850d5e011c0e28041042e27fc7de8dbd127e00cc33f80ed02ea437c13f8de7052e0fcc865862500ed011e031800b003a01bc0188aa70b9e0374076824301010106031800b003a01bc55386af00b6005424281c5042e3ef47dd893f01da027a018c0630016016c075402380c6002c02d80eb00160074037802300624bbc353402380c6002c00e806f00b600b40098023011e0aa49779175004a0f9c006403180160074037805b005a004c01192ef00c6002c00e806f005a45d4190401d8016103406f800b25de00040318131003a002e031805b002a16b4000806300b600540058a8f0d5e173c04b88950f124d1c067805d08a2224c3c38891105e015c0098041012a0bcc02383bf06821cec0218a7f116e00c434586850d0229841fd809b152213440a0810b020e0dbc6d8837900b1026e0a783370996282433288148063018c02d801500162a3c35785cf012e22543c49347019e017443388911036025424288b726c64e1c36680310152186c5048811220a1ddc2668444812f018c000809505e643741ff93eb015d0106031800b012a0bcc02d8015012e2a442d28a8f0d5e023c9f68a3b210e0284020409780c600040058a8f012a0bcc02d801509a2028c2d680c1077e513437e867f020a10fc22f93630a6a227440c40958002018c02d80570026002c00a85cb0e26011c1df80430b5a02545478485219e224444b881b0fce1f2404d84c712660f4c0b08a3a812b018c000805b002a002c2d680570026153438985cb14fe0d0441f8a3b082a42040768a8f0103018c02d80150d5e209a023c0630016016c023801480af018c005805b002a02040318095001601e4389805b002a16b42e58a8f090a1abc86788911126225444b881b0fce1e1c3c48057098e13240678a9108a2043453f80a5012e10fc07240a580c60254389800b00b61b8c39889170e6a198c5278389014a02e204ac06305e6064c04a409b80c6016c00a800b0b5a29840558344812f018c005805b002a03041df85ad090a4d8c24c867f023202aa04ac0630016025402d8015151e437403c85ad008102561ff93e3015d010603180010b9e1abc02d8015090a0102040c3bf008f03045474041912222543f38789098e0204067402380c6071a00ec02d0039002e031802300b6002c0098419002a0c14169869500821cec04b80d505ae1014058404180c6016c0058013002a008c0718e7711121e2c20c830b060a0b4c975806300b603540078a5480470264031805b0016004c262800109a2008c22d87190a69008e06b84190ed2000439d84d1011a002c20c80d7004616640ee80470c960102023c0fd028a04144a580948083018c02d80151b8a1a2c34a82d280470004031808d0832002c02d80d70e761344009839b0b2e03e4a26809b0e9a044433d81ad004606844a586430082011c16280ba804700043808f09004503e62688675027a192c0d740e380c6025c55540b18e1e2a1204bc1650017034c031800b012e106405783e102e2106a04bc0630016025c0588399031a28cc87980bb860a0b4a005c063012e02c402d8015031603e41828399071e0b4c0b190f30016296a04bc0630162106402d8015060a0b4c17c815b012e062c1c7815714dd02c6031805b01ce02ec00a818301620f842d6956d0f7e222c700818501a6002c0ad40b180c6100c02d8419030602ec00a83e10b5a1ef4ab6830b05f21ed43df906f11163804031805b01ce0e241fb831928ba038c058819114b6003c53e41918002018c02d869507120fdc021873b094a002c2cc80d51496131c10c8d450e4e10b20c1c06300b602ec00a81830322100c1f085ad0f7a55b417c838f0f6a065c537419180c602ec02d8015080a1ef40c6c063071e034c51c4183817610141858182830b018c0698a468307018c02d801512ea29320b8c7f920de20ea0b2c05b09c1058e0318a3929d62932050c06302ea067c05041618e76) (ReplayFast.packedGroup 6 0x76c1ce89b3239a01bc0f3400fa7d2003a008c00b00060694008840d002a006c07a80ff1b02076c18f83a506fe091401a827329621a9a00dc015000623b4353804300de029200ac011002a02640468469014a040409040158132002c0d280f51b0211cc05a4011802211a408540118006103400890670d4d0046047800301b201bc318846900521b5c75c8706801f1a9c95083f500de03a2005c05b000603ec00d8323034a004404e870501ba04d40058099001e11cc23e8477022e005405a92f30c0a153410486bb259d00460d2800301ba055c01f80e701f603e400d8323026a016c00580110132003c08490df08fa045c979854d259d006e02d801b00061044834801b04a2000c06e80ad082204d4012801d07e6108406b8036803b000c09a86a30055006e00180dd015a04d40d2815700361a8c00e802b920205bc779401d8006069407d80f90822035407282728037001c00180dd00360ce4036401b800604d401280d700e5004604c808d0226004438184d303010056382805f0211003e048817d08c6042a006c4d1011a0034042836706c20162006c36906c60162001c05b013604642a6803d013604646b9800d001e0fec001807b013604642a680c9029a006c00a806b0f7214cc41881bd06ba1b8c395815500a23ee200ac01901360464007800d0192081439d8b7918de076400a401b88fa000a00ac2d70039003600a800d0006026c08c854d006600e4092400d803202840518097000601ec04d81190a9a006c4dc80f70b961c4c0158c6f072a052c06882df037a05fc0bc85710f5e1ec43c0906f10020f9c00686ef023d00ae0078003005e00ec0af81d9005500be00786fd03b2026400181690212135401f802b882a0c6403289028037026c01740038136046401881b900b6013c018801503b2026c08c800f0e76000c04b805d013604640018713012e153464b86af0055000e007804f00620054001809b0232006c00783fb0136046404c80c9016e1b8c028815480bb026406482051c7e31bc3da82d720de4adc622401b80360202027c09b0232153402d803d812a013c019ceef00a23bea018c05b07d60f841f383db002a076404d81190a9a003c39d8043006201f401981b118de2f3410c8415063208dc091813900b100ce04b80150006026c08c800f0036005404d8119039205d4038805c8037153404c8eef012a10540e480c3007a0d8404140158032026c08c854d001e1cec00d81e1013236f401983e707c20fac5b5801505ae2d32019c1a500b6026c08c81b9003207ac5bc85ad019e1ed405d401b8032026c08c854d029a081450b8b6b0e2601c40ba801b1c7e1ed43dc906f0a66067407981491675006e00c809b0232081450b8b6b0632003c1fc814d0b520ed41f58371111a2d3459d86e302b9000e04d81190a9a016c23c80030066020400d40338032026c08c854d03c200cc50b80f71ddd020604d81190a9a36f400781a5010205b479c814d00b9020639d841502c20b5c14c80c0800711c423c805b013604642a6800f034a0c940018841010204ec348810f076610e47d04081812a013c788400388f2016c04d81190a9a000c00dc095009e3bba001c09b0232153400d807d08e204a40078479064a137c15280031eee02041fd847900b619a4087821b05da0a6c07680a9058501c638985cb21560b6487e83b5276d0176007805300ba01c204dd3ed003202040078043011e011c02d805300ba005407b8b7b169a1abc1fd829701363bd4860874b0229026e0a78d0e810300640c2818a809f025c04d82c7015500f642a8385132e11740bb403380320694086832d03c100c600d8eca801f014c02d80330062015c5eb800f009d00ce00c92d701ae016c64c809916f21da464b86af0066046c44881cf219d00ce08c854d031100c6029803101ae016c01e403180a6305c02d86a3012a026c01e80331de500be1f081b9023100660b280188037014475f4019803200bc0188c29003600b459380c7290602bc5f14031803202c406b805b183100be017801b00de04c2017c01b003200bc037805b012a054477d402f803600b400c802f006202f404d87bf11164c64593826d0aa6045c02d808f012a3bba018cae325ae30a2017cc230162331a00dc053003200bc02d8c0f02060bbc3db801b188d00be00c803100b6009c0a880131a2603c408c808f1dde154c017808d09a2020424180bf192e040c2d6815b0f6902fe201839b05c606ac05f40f180b6004c00c8151006215341368eef013200ba018c01900b6025200cc05b0062004c00c841908060f841cd80f119be106c65a81730ff1006608e81e9025e1afc00a806f1fae01bc1a886b100ae2eda00ac019002904be08e812f29d6015c5e7411d80b600c400981cd023a031c207829725fe4bdc3da84751b46322a08ecc9701ae329a018c05b00a6047401680d7194e1cec0188c4700361edc07e83fd18e1006e01681e911221f0c6a2944f00ae1c340ba82e5003504b610c8352818f031c630939b25ae31740968c5a818b01fc040403d993e303401e80c4819f1abc24285c920de442c3f990cf0a2e033a059c48b010101c60648c10801701c4005406b9d06002a000c00100d501ce039800a80c7018c059419b8016018c1af40f781ee002a0a8c1510015006e031801a8333018c116419780c6))) (q (ReplayFast.packedGroup 5 0x4d400786a727da103406a80fb000206941d2836b06de0024353800500020694025822925ca17e400a804d02f5005688a80548017003c0018007026a103407d819501ba07641f989c108420dac1b0800b00c200461ec88d1027a0502005c6a7000600040d28009811201d2003c00325de006400381e1000600241d28019029a154c00280011e723ad403e808f167208145a14009803207840a680051e6d001e1c48003081a52c49778019072a078400192d7003d001600192ef034a05b4004805b004e134404680c5001206940b6802709a2023400280070006000402d81970082066c20780da8013006400581210a9a000c003806f0286000400889c1030e01f400480991d7d004600581210a9a00040d281830322014400540078006002c0378001034a076407d800f02da1c1404c805b000e009c043814502b20484095845d026d003e97780028017002c0d2813102d9002e75c800280030004005800f001306940b64001800600041d583f10016003c04e8009034a452c008400b8016023c007801480170064005800f0002000c00480ef002e006c0668f410032002c00781ca80370fc44e640178006002c000800f001206946c0801702da0fc40084017801e000400181a5075605b2008c31902ce3912007c019013211f400480010006002c2398105074a018c2a6805b01de2704977804908da063c1ca901e8003000c004800b034a039c0078099000203fc0089477001e002423b40118ef2391403480ea801f015c00c800300160024077800f0022018c21b8186802b002400187790032000c00581e10aa600240778014801f0064001800f001607842a9800901de023c0088015819a05347a840118006003c0048778801f0694001812701f200ec0538e4480130694004808f002a039c000939d034a00240478015000200440078003002e442431c8272802f0024047801c802b00640078009011e004436a800b00060eac00d80250dfe008400b815f063604fc071812d0d460052010c4d1011a024c04e815300421c64070816b0165009600c80110036442400580090346365c2fd95350d7207842a9808f259d006e00c8003001e0fc4004808f0022002c099806f028e078431685530692414a007c1a50012023c0018011001e0004268809d08e60604382818c8013004400d808b0012026400ec1070005006e00c80090132000c008840d0daa002c0d2813306321bfc1cf92151c8a03d407f8d81002e076c26a80b5027e04b41ce81f1008a00560b1846d08dd002600180110daa003c00492151c8900260018011001e0fc420686d50016069407a800900ce0dd46c0836f002e) (q (ReplayFast.packedGroup 3 0x14c5bd8b790046064c2e782b302221cec05c809f169a2d741fe81e1098e15ec4c140018002000a003c019000a014c02d80f716f216b45bd8199056604448678b4d16ba22443db881b01fa4e1c6978b6a800b0004016800380b6004a000c0050002000c206800700120fcc04c899700ee009c1b0800b03b203740ca80108017016c0008005000e00240018099132e01dc1b0808d004e011c1f9840d00fe0f6406580ed0a9a00340904009800e0234001840d000a000406f80090132011c03b841f004e0dbc02d807f0d4600340958170801300140008099132d001e00180050002001c4cb80510851001e0058003000e) (ReplayFast.packedGroup 0 0x80d3000a0064003805b0e26046400080790e1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37420 : (runProg 6 (evenMask 217) (s37420,get4 s37420 0) p37420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h56 h60 h63 h64 h78 h80 h88 h91 h100 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z7587 u64 64),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4643 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5434,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z6414,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z163 u36 36),Z3874,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1024,Z4829,Z1024,Z1024⟩,⟨(R u100 Z1868 100),Z5620,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u56 Z2737 56),Z6648,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z323,Z4100,Z323,Z323⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4983 u103 103),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2183,Z6018,Z2183,Z2183⟩,⟨(R Z2993 u124 124),Z6956,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z536 u27 27),Z4372,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u91 Z1409 91),Z5263,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2315 109),Z6218,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3327,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3679,Z7715,(R u65 Z34 65)⟩,⟨Z926,Z4737,Z926,Z926⟩,⟨(R (R Z1653 u80 80) u88 88),Z5479,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6508,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3983,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u93 Z1088 93),(R Z4876 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 Z1963 104),(R Z5725 u103 103),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2783 u120 120),Z6694,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4224 u103 103),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5029 u103 103),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2211,Z6066,Z2211,Z2211⟩,⟨(R u60 Z3056 60),(R (R Z7076 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u91 Z558 91),Z4436,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1441 91),Z5313,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u45 Z2332 45),Z6272,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3385,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,Z7779,(R u65 Z66 65)⟩,⟨Z969,Z4777,Z969,Z969⟩,⟨(R Z1734 u36 36),Z5516,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2578 49),Z6548,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z256 14),Z4015,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1144 u88 88),Z4930,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z2071 104),Z5805,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z6787 u16 16) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z455,Z4270,Z455,Z455⟩,⟨Z1344,Z5201,Z1344,Z1344⟩,⟨Z2242,(R (R Z6110 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3158,(R (R Z7199 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z594,(R Z4523 u103 103),Z594,Z594⟩,⟨(R u93 Z1487 93),Z5341,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3460,(R (R Z7472 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z997,Z4802,Z997,Z997⟩,⟨(R u100 Z1846 100),(R Z5564 u103 103),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2617 113),Z6584,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4060,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1196 u88 88),Z4957,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2138,(R (R Z5972 u16 16) u80 80),Z2138,Z2138⟩,⟨Z2942,(R (R Z6902 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z499,Z4320,Z499,Z499⟩,⟨(R u91 Z1389 91),(R Z5227 u103 103),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2275,Z6172,Z2275,Z2275⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7301 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4600,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5392 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6362,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3506,Z7494,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R Z7626 u64 64),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4655,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5438,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2514 113),Z6426,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3878,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1031,Z4833,Z1031,Z1031⟩,⟨(R u109 Z1906 109),(R Z5627 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2749 56),Z6658,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z332,Z4116,Z332,Z332⟩,⟨(R u24 Z1218 24),Z4989,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2187,(R Z6026 u64 64),Z2187,Z2187⟩,⟨Z2997,Z6989,Z2997,Z2997⟩⟩,⟨⟨Z542,Z4388,Z542,Z542⟩,⟨Z1413,Z5279,Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z6228,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3335,(R (R Z7418 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,Z7720,(R u1 Z38 1)⟩,⟨Z931,(R Z4743 u103 103),Z931,Z931⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5486 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z6518,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3989,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1099 24),Z4884,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1975,Z5732,Z1975,Z1975⟩,⟨Z2787,Z6704,Z2787,Z2787⟩⟩,⟨⟨Z380,Z4236,Z380,Z380⟩,⟨Z1321,Z5036,Z1321,Z1321⟩,⟨Z2219,Z6080,Z2219,Z2219⟩,⟨(R u60 Z3066 60),(R (R Z7080 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z568,Z4446,Z568,Z568⟩,⟨(R u91 Z1447 91),Z5320,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6294 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3422,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3741,(R Z7793 u64 64),(R u65 Z70 65)⟩,⟨(R u91 Z979 91),Z4784,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u100 Z1749 100),Z5535,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2589 49),Z6556,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z263,Z4024,Z263,Z263⟩,⟨Z1148,Z4937,Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R Z5823 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z6791 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u14 Z466 14),Z4288,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1348,Z5208,Z1348,Z1348⟩,⟨(R u60 Z2248 60),Z6126,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3183 u61 61),Z7221,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z607,Z4530,Z607,Z607⟩,⟨(R u93 Z1491 93),Z5347,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2393 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3465,(R (R Z7477 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1002 24),Z4807,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5572,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u100 Z2664 100),Z6592,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R Z298 u78 78),Z4065,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1200,Z4961,Z1200,Z1200⟩,⟨Z2151,Z5980,Z2151,Z2151⟩,⟨(R u60 Z2957 60),(R (R Z6933 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4334,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1393 91),Z5233,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u100 Z2283 100),Z6182,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7305 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z724,Z4604,Z724,Z724⟩,⟨(R u29 Z1507 29),Z5401,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u104 Z2466 104),Z6376,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3561,Z7513,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,Z7698,(R u65 Z25 65)⟩,⟨Z894,Z4676,Z894,Z894⟩,⟨(R u93 Z1582 93),Z5457,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),Z6438,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3882,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1040 u88 88),Z4852,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1931,Z5638,Z1931,Z1931⟩,⟨Z2769,Z6666,Z2769,Z2769⟩⟩,⟨⟨Z347,Z4198,Z347,Z347⟩,⟨(R u24 Z1222 24),Z5006,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2197,Z6038,Z2197,Z2197⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7021 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u91 Z546 91),Z4401,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1427,(R Z5286 u103 103),Z1427,Z1427⟩,⟨(R u109 Z2323 109),Z6238,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z7726 u64 64),(R u1 Z42 1)⟩,⟨Z936,Z4749,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5494,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z6528,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3996,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,Z4896,Z1114,Z1114⟩,⟨Z1995,Z5741,Z1995,Z1995⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z6716 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4254,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1328,Z5045,Z1328,Z1328⟩,⟨Z2232,Z6088,Z2232,Z2232⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7169 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z579,Z4451,Z579,Z579⟩,⟨Z1456,Z5327,Z1456,Z1456⟩,⟨(R u109 Z2356 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3433,(R (R Z7457 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,Z7824,(R u1 Z89 1)⟩,⟨Z989,Z4790,Z989,Z989⟩,⟨Z1765,(R Z5551 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6564,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z270,Z4031,Z270,Z270⟩,⟨(R u24 Z1158 24),Z4943,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2110 109),Z5841,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2907 49),(R Z6805 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u14 Z476 14),Z4296,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1353,(R Z5214 u103 103),Z1353,Z1353⟩,⟨Z2255,Z6146,Z2255,Z2255⟩,⟨Z3199,Z7275,Z3199,Z3199⟩⟩,⟨⟨(R Z614 u80 80),Z4536,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1495 93),Z5366,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2397 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3491,(R (R Z7481 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1006 24),Z4815,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5600 u103 103),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2694 49),(R Z6600 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z309,Z4072,Z309,Z309⟩,⟨(R u24 Z1206 24),Z4970,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2161,Z5994,Z2161,Z2161⟩,⟨(R u60 Z2962 60),(R (R Z6940 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z510 u78 78),Z4342,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1400 91),Z5240,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2298 45),Z6194,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7382 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4622 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1527 93),Z5418,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u104 Z2478 104),Z6390,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3589,Z7533,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3671,Z7702,(R u65 Z29 65)⟩,⟨Z920,Z4704,Z920,Z920⟩,⟨Z1606,(R Z5473 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R Z6448 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z181,Z3886,Z181,Z181⟩,⟨(R u93 Z1076 93),(R Z4868 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u40 40),Z5718,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2779,Z6676,Z2779,Z2779⟩⟩,⟨⟨(R Z351 u103 103),Z4212,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5022,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2204,Z6050,Z2204,Z2204⟩,⟨(R u91 Z3045 91),(R (R Z7068 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u91 Z554 91),Z4414,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u60 Z1431 60),Z5296,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2328 109),Z6254,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3359,(R (R Z7439 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,Z7735,(R u65 Z62 65)⟩,⟨(R Z960 u27 27),Z4771,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5512,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z6536,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z4006,Z244,Z244⟩,⟨Z1140,Z4924,Z1140,Z1140⟩,⟨(R Z2001 u40 40),(R Z5791 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6779 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4260,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,Z5195,Z1335,Z1335⟩,⟨Z2238,Z6096,Z2238,Z2238⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7195 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4517,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5333,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2361 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3454,(R (R Z7468 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,Z7840,(R u1 Z99 1)⟩,⟨Z993,Z4794,Z993,Z993⟩,⟨(R Z1789 u36 36),Z5557,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2613 113),Z6576,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,Z4044,Z285,Z285⟩,⟨Z1190,Z4950,Z1190,Z1190⟩,⟨(R u109 Z2122 109),Z5958,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),(R Z6873 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z483,Z4314,Z483,Z483⟩,⟨Z1357,Z5220,Z1357,Z1357⟩,⟨Z2269,Z6158,Z2269,Z2269⟩,⟨Z3208,(R Z7292 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4548,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),Z5383,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z6350,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3500,(R (R Z7486 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3864,Z139,Z139⟩,⟨Z1017,Z4820,Z1017,Z1017⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5606,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u113 Z2719 113),Z6638,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z317,(R Z4092 u103 103),Z317,Z317⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4974,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2177,Z6006,Z2177,Z2177⟩,⟨Z2989,(R (R Z6944 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨Z516,Z4352,Z516,Z516⟩,⟨(R u91 Z1405 91),Z5259,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u45 Z2306 45),Z6206,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3320,(R (R Z7405 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z774 u80 80),(R Z4629 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1533 93),Z5425,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),(R Z6400 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3614,Z7557,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3632,Z7599,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4644 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5435 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),Z6416,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3875,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1025,(R Z4830 u103 103),Z1025,Z1025⟩,⟨Z1871,Z5623,Z1871,Z1871⟩,⟨Z2743,(R Z6652 u64 64),Z2743,Z2743⟩⟩,⟨⟨Z328,Z4103,Z328,Z328⟩,⟨(R u24 Z1215 24),Z4984,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2184,Z6020,Z2184,Z2184⟩,⟨(R Z2994 u124 124),Z6985,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z537 u27 27),Z4378,(R Z537 u27 27),(R Z537 u27 27)⟩,⟨(R u91 Z1410 91),Z5266,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2316 109),Z6220,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,(R (R Z7412 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z7716,Z35⟩,⟨Z927,Z4738,Z927,Z927⟩,⟨(R Z1654 u88 88),(R Z5481 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2529 49),Z6510,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3984,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1091,(R Z4877 u103 103),Z1091,Z1091⟩,⟨(R u104 Z1966 104),(R Z5726 u103 103),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2784 u120 120),Z6696,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u24 Z359 24),Z4226,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1307,(R Z5030 u103 103),Z1307,Z1307⟩,⟨Z2212,Z6068,Z2212,Z2212⟩,⟨(R u60 Z3060 60),(R (R Z7077 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z560,(R Z4440 u103 103),Z560,Z560⟩,⟨(R u91 Z1442 91),Z5314,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6278,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3386,(R (R Z7446 u16 16) u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,Z7783,(R u65 Z67 65)⟩,⟨(R u91 Z970 91),Z4778,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1735 u36 36),Z5519,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2579 49),Z6550,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z258 14),Z4016,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1145 u88 88),Z4931,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5809,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6788 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z459,Z4272,Z459,Z459⟩,⟨Z1345,Z5202,Z1345,Z1345⟩,⟨Z2243,(R (R Z6112 u16 16) u80 80),Z2243,Z2243⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7200 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4524 u103 103),Z599,Z599⟩,⟨(R u93 Z1488 93),Z5343,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2384 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3462,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z999,Z4804,Z999,Z999⟩,⟨(R u100 Z1848 100),Z5566,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2628,Z6586,Z2628,Z2628⟩⟩,⟨⟨(R Z295 u78 78),Z4061,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1197 u88 88),(R Z4958 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2144,Z5974,Z2144,Z2144⟩,⟨Z2946,Z6907,Z2946,Z2946⟩⟩,⟨⟨Z500,Z4325,Z500,Z500⟩,⟨(R u91 Z1390 91),Z5228,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u100 Z2277 100),(R (R Z6174 u16 16) u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7302 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4601,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1504 29),(R Z5395 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6366,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3521,Z7495,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7629 u64 64),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4656,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5441,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2515 113),Z6428,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z172,Z3879,Z172,Z172⟩,⟨(R Z1036 u88 88),Z4836,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5630 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2750 56),Z6660,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z334,Z4190,Z334,Z334⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5003,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2188,(R Z6028 u64 64),Z2188,Z2188⟩,⟨(R Z2998 u124 124),Z7016,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z543,(R Z4390 u103 103),Z543,Z543⟩,⟨Z1424,Z5280,Z1424,Z1424⟩,⟨(R u109 Z2320 109),(R Z6232 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3337,(R (R Z7419 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,Z7721,(R u1 Z39 1)⟩,⟨Z932,Z4744,Z932,Z932⟩,⟨(R (R Z1658 u80 80) u88 88),Z5488,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z6520,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3990,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1107 24),Z4887,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1989,Z5733,Z1989,Z1989⟩,⟨(R u63 (R u56 Z2789 56) 63),(R Z6708 u64 64),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R u104 Z383 104),Z4246,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1322,Z5037,Z1322,Z1322⟩,⟨Z2222,Z6082,Z2222,Z2222⟩,⟨(R u60 Z3067 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z569,Z4448,Z569,Z569⟩,⟨Z1450,Z5321,Z1450,Z1450⟩,⟨(R u45 Z2337 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3424,(R (R Z7454 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,Z7820,(R u65 Z71 65)⟩,⟨(R u91 Z980 91),Z4785,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u100 Z1753 100),Z5536,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2590 49),Z6558,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z264 14),Z4025,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u24 Z1149 24),Z4938,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 Z2089 45),(R Z5826 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u14 Z471 14),Z4290,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1349,Z5209,Z1349,Z1349⟩,⟨Z2249,Z6130,Z2249,Z2249⟩,⟨Z3195,Z7239,Z3195,Z3195⟩⟩,⟨⟨Z611,Z4532,Z611,Z611⟩,⟨(R u93 Z1492 93),Z5350,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6336 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3467,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3835,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,Z4808,Z1003,Z1003⟩,⟨(R u100 Z1852 100),Z5575,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2670 100),Z6594,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R Z299 u78 78),Z4066,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u24 Z1203 24),Z4964,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2156,Z5986,Z2156,Z2156⟩,⟨(R u60 Z2958 60),(R (R Z6935 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4336,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1394 91),Z5236,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u100 Z2286 100),Z6184,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4614,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5403,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u104 Z2469 104),Z6378,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3564,Z7516,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,Z7699,(R u65 Z26 65)⟩,⟨Z906,Z4686,Z906,Z906⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5458,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2519 113),Z6442,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3883,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1041 u88 88),Z4853,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1942,Z5641,Z1942,Z1942⟩,⟨Z2770,Z6668,Z2770,Z2770⟩⟩,⟨⟨(R Z348 u103 103),Z4200,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1254,Z5007,Z1254,Z1254⟩,⟨Z2198,(R (R Z6042 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7024,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u91 Z548 91),Z4402,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u60 Z1428 60),(R Z5287 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2324 109),Z6240,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,(R (R Z7435 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,Z7727,(R u1 Z43 1)⟩,⟨(R Z957 u27 27),Z4768,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5497,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6530 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3998,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,Z4921,Z1128,Z1128⟩,⟨Z1996,Z5745,Z1996,Z1996⟩,⟨(R u56 Z2797 56),(R (R Z6733 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4256,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,Z5049,Z1329,Z1329⟩,⟨Z2235,Z6090,Z2235,Z2235⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7173 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z580,Z4452,Z580,Z580⟩,⟨(R Z1465 u124 124),Z5329,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2357 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3434,(R (R Z7458 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R Z7829 u64 64),(R u1 Z90 1)⟩,⟨(R u24 Z990 24),(R Z4791 u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1783,Z5552,Z1783,Z1783⟩,⟨(R u113 Z2604 113),(R Z6566 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z276,Z4032,Z276,Z276⟩,⟨Z1167,(R Z4944 u103 103),Z1167,Z1167⟩,⟨(R u109 Z2115 109),Z5845,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2916 u61 61),Z6815,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u14 Z477 14),Z4306,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1354,Z5215,Z1354,Z1354⟩,⟨(R u60 Z2258 60),Z6150,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3202,(R Z7282 u64 64),Z3202,Z3202⟩⟩,⟨⟨Z615,Z4545,Z615,Z615⟩,⟨(R u93 Z1496 93),Z5367,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6344 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3495,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1007 24),Z4817,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5601,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2708 113),Z6630,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z310,Z4078,Z310,Z310⟩,⟨(R u24 Z1207 24),(R Z4971 u103 103),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2171,Z5996,Z2171,Z2171⟩,⟨Z2965,(R (R Z6941 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R Z511 u78 78),Z4344,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1401 91),Z5241,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2299 45),Z6196,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3317,(R (R Z7398 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z771 u80 80),(R Z4624 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),Z5420,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2484 u80 80),Z6394,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3591,Z7546,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3672,Z7703,(R u65 Z30 65)⟩,⟨Z921,Z4734,Z921,Z921⟩,⟨(R (R Z1629 u16 16) u64 64),Z5474,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z6494,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3923,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u93 Z1077 93),Z4869,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1948 u40 40),Z5719,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2780,Z6680,Z2780,Z2780⟩⟩,⟨⟨(R Z352 u103 103),Z4219,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),Z5023,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2205,Z6058,Z2205,Z2205⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7069 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u91 Z555 91),Z4416,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u60 Z1432 60),Z5298,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2329,Z6256,Z2329,Z2329⟩,⟨Z3372,(R (R Z7440 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,Z7776,(R u65 Z63 65)⟩,⟨(R Z962 u27 27),Z4773,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5513 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),Z6542,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z4007,Z247,Z247⟩,⟨Z1141,Z4926,Z1141,Z1141⟩,⟨(R Z2002 u40 40),(R Z5794 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z6780 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4261,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1336,Z5197,Z1336,Z1336⟩,⟨Z2239,(R Z6098 u64 64),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7196 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z590 u16 16),Z4519,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1484 93),Z5334,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3455,(R (R Z7469 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,Z7843,(R u1 Z100 1)⟩,⟨(R u24 Z994 24),Z4797,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u100 Z1799 100),(R Z5559 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2614 113),Z6578,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z286,Z4054,Z286,Z286⟩,⟨Z1192,Z4952,Z1192,Z1192⟩,⟨(R u109 Z2128 109),Z5962,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2933 113),Z6874,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z488,Z4316,Z488,Z488⟩,⟨Z1358,Z5222,Z1358,Z1358⟩,⟨(R u100 Z2270 100),Z6162,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3209,(R (R Z7296 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4591 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,Z5384,Z1500,Z1500⟩,⟨Z2435,Z6352,Z2435,Z2435⟩,⟨Z3501,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z1018,Z4821,Z1018,Z1018⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5617 u103 103),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u113 Z2726 113),Z6640,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z318,Z4094,Z318,Z318⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4977,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2178,Z6008,Z2178,Z2178⟩,⟨Z2990,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z517,Z4362,Z517,Z517⟩,⟨(R u91 Z1406 91),(R Z5260 u103 103),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6208,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3321,(R (R Z7406 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z776,(R Z4631 u103 103),Z776,Z776⟩,⟨(R u93 Z1535 93),Z5426,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),Z6408,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,(R Z7565 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z7612,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4651,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5436,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2512 113),Z6422,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3876,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1029,Z4831,Z1029,Z1029⟩,⟨(R u45 Z1873 45),(R Z5625 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2746 56),Z6654,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z329,Z4104,Z329,Z329⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4985,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2185,Z6022,Z2185,Z2185⟩,⟨(R Z2995 u124 124),Z6986,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z539,Z4380,Z539,Z539⟩,⟨(R u91 Z1411 91),(R Z5277 u103 103),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2317 109),Z6222,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3331,(R (R Z7416 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,Z7718,(R u1 Z36 1)⟩,⟨Z928,Z4740,Z928,Z928⟩,⟨(R Z1655 u80 80),(R Z5482 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),Z6512,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3986,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1095,(R Z4878 u103 103),Z1095,Z1095⟩,⟨Z1968,(R Z5727 u103 103),Z1968,Z1968⟩,⟨Z2785,(R Z6698 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u24 Z365 24),Z4228,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1310,(R Z5031 u103 103),Z1310,Z1310⟩,⟨Z2214,Z6074,Z2214,Z2214⟩,⟨(R u60 Z3061 60),(R (R Z7078 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z565,Z4442,Z565,Z565⟩,⟨(R u91 Z1444 91),Z5316,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 Z2334 45),Z6282,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3395,(R (R Z7449 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,Z7784,(R u65 Z68 65)⟩,⟨(R u91 Z971 91),Z4779,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1736 u36 36),Z5533,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2587 49),Z6552,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4019 u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1146,Z4932,Z1146,Z1146⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z5817 u103 103),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u56 Z2841 56),(R (R Z6789 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u14 Z460 14),Z4278,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1346,Z5203,Z1346,Z1346⟩,⟨(R u60 Z2245 60),Z6114,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z601,Z4526,Z601,Z601⟩,⟨(R u93 Z1489 93),Z5345,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6330 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3463,(R (R Z7475 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1000 24),(R Z4805 u103 103),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5567,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6588,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z296,Z4062,Z296,Z296⟩,⟨(R Z1198 u88 88),Z4959,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2145,Z5976,Z2145,Z2145⟩,⟨(R u60 Z2947 60),Z6912,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z501,Z4326,Z501,Z501⟩,⟨(R u91 Z1391 91),Z5229,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u100 Z2279 100),(R (R Z6176 u16 16) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3306,(R (R Z7303 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4602,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),Z5397,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6368,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3547,Z7498,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7631 u64 64),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4666,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5455,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2516 113),Z6430,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3880,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1037 u88 88),Z4850,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1920 u103 103),Z5633,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,Z6662,Z2754,Z2754⟩⟩,⟨⟨Z340,Z4194,Z340,Z340⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z5004 u103 103),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2189,Z6030,Z2189,Z2189⟩,⟨Z2999,Z7017,Z2999,Z2999⟩⟩,⟨⟨(R u91 Z544 91),(R Z4392 u103 103),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1425,Z5283,Z1425,Z1425⟩,⟨(R u109 Z2321 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3339,(R (R Z7420 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,Z7723,(R u1 Z40 1)⟩,⟨Z933,Z4745,Z933,Z933⟩,⟨Z1659,Z5489,Z1659,Z1659⟩,⟨(R u113 Z2550 113),Z6522,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3992,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1108 24),Z4889,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1990,Z5736,Z1990,Z1990⟩,⟨(R u63 (R u56 Z2792 56) 63),(R Z6710 u64 64),(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R u104 Z386 104),Z4247,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1323,Z5040,Z1323,Z1323⟩,⟨Z2225,Z6084,Z2225,Z2225⟩,⟨(R u60 Z3068 60),(R Z7106 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z573,Z4449,Z573,Z573⟩,⟨Z1451,Z5322,Z1451,Z1451⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6298 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3427,(R (R Z7455 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z87,Z3758,Z7821,Z87⟩,⟨(R u91 Z982 91),Z4786,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1756,Z5537,Z1756,Z1756⟩,⟨(R u49 Z2591 49),Z6560,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z265 14),Z4028,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u24 Z1154 24),Z4939,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2090 45),(R Z5830 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),Z6801,(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u14 Z472 14),Z4293,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1351,Z5211,Z1351,Z1351⟩,⟨(R u60 Z2252 60),Z6134,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3197,Z7244,Z3197,Z3197⟩⟩,⟨⟨(R Z612 u80 80),Z4534,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1493 93),Z5364,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3488,(R (R Z7479 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,Z4811,Z1004,Z1004⟩,⟨(R u100 Z1854 100),Z5579,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6596,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z300,Z4068,Z300,Z300⟩,⟨(R u24 Z1204 24),Z4966,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2158,Z5988,Z2158,Z2158⟩,⟨(R u60 Z2959 60),(R (R Z6936 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4338 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1395 91),Z5238,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R Z2291 u124 124),Z6190,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R Z3314 u120 120) u127 127),Z7344,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4615,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5406,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 Z2472 104),Z6382,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3566,Z7517,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,Z7700,(R u65 Z27 65)⟩,⟨Z907,Z4688,Z907,Z907⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5459,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2521 113),Z6444,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z178,Z3884,Z178,Z178⟩,⟨Z1065,Z4854,Z1065,Z1065⟩,⟨Z1943,Z5645,Z1943,Z1943⟩,⟨Z2777,(R Z6672 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z349 u103 103),Z4202,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1261 29),Z5010,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2199,(R (R Z6044 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u60 Z3007 60),(R Z7030 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u91 Z550 91),Z4403,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u60 Z1429 60),Z5292,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2325 109),Z6242,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3353,(R (R Z7437 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7729 u64 64),(R u1 Z44 1)⟩,⟨(R Z958 u27 27),Z4769,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5501,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6532 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4000,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1138,Z4922,Z1138,Z1138⟩,⟨(R Z1998 u40 40),(R Z5789 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2804 63),(R (R Z6749 u16 16) u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4257,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1330,Z5193,Z1330,Z1330⟩,⟨Z2236,Z6092,Z2236,Z2236⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7188 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z581,Z4462,Z581,Z581⟩,⟨(R u29 Z1468 29),Z5331,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3451,(R (R Z7459 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,Z7830,(R u1 Z91 1)⟩,⟨Z991,Z4792,Z991,Z991⟩,⟨(R Z1787 u36 36),Z5553,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2605 113),(R Z6568 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z277,Z4042,Z277,Z277⟩,⟨Z1186,Z4946,Z1186,Z1186⟩,⟨(R u109 Z2116 109),Z5855,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),(R Z6817 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4308,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1355,Z5216,Z1355,Z1355⟩,⟨(R u60 Z2261 60),Z6154,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3206,(R Z7286 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z616 u80 80),Z4546,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1497 93),Z5368,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3496,(R (R Z7484 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1008 24),(R Z4818 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u100 Z1858 100),Z5602,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2713 113),Z6632,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z314,Z4080,Z314,Z314⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4972,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2172,Z6002,Z2172,Z2172⟩,⟨Z2978,(R (R Z6942 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z512,Z4346,Z512,Z512⟩,⟨(R u91 Z1402 91),Z5242,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u45 Z2302 45),Z6198,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3318,(R (R Z7400 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z772 u80 80),(R Z4627 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1530 93),Z5422,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z6396,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3595,Z7547,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3675,Z7712,(R u65 Z31 65)⟩,⟨Z922,Z4735,Z922,Z922⟩,⟨Z1639,Z5475,Z1639,Z1639⟩,⟨(R u49 Z2526 49),Z6498,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3938,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u93 Z1082 93),Z4871,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1957,Z5720,Z1957,Z1957⟩,⟨(R Z2781 u120 120),Z6690,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z353,Z4220,Z353,Z353⟩,⟨(R u93 Z1287 93),Z5024,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,Z6062,Z2209,Z2209⟩,⟨(R u60 Z3054 60),(R (R Z7071 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z556,Z4426,Z556,Z556⟩,⟨(R u60 Z1433 60),Z5301,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2330 45),Z6258,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3373,(R (R Z7441 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,Z7777,(R u65 Z64 65)⟩,⟨(R u91 Z967 91),Z4775,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5514,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2574,Z6544,Z2574,Z2574⟩⟩,⟨⟨(R u14 Z249 14),Z4008,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1142 u88 88),Z4928,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5800,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6782 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4262,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,Z5199,Z1342,Z1342⟩,⟨Z2240,Z6102,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7197 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z591 u16 16),Z4520,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1485 93),Z5335,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2381 u78 78),(R (R Z6322 u16 16) u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3456,(R (R Z7470 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R Z7845 u64 64),(R u1 Z101 1)⟩,⟨(R u24 Z995 24),Z4799,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1817 u103 103),(R Z5560 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z6580,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z289,Z4055,Z289,Z289⟩,⟨Z1193,Z4953,Z1193,Z1193⟩,⟨Z2133,Z5966,Z2133,Z2133⟩,⟨(R u113 Z2934 113),(R Z6880 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z489,Z4317,Z489,Z489⟩,⟨Z1359,Z5224,Z1359,Z1359⟩,⟨Z2272,(R Z6166 u64 64),Z2272,Z2272⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7298 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4592 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),Z5385,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6358,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3503,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,⟨Z1019,Z4824,Z1019,Z1019⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5618,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2731,Z6642,Z2731,Z2731⟩⟩,⟨⟨Z320,Z4096,Z320,Z320⟩,⟨(R u24 Z1212 24),Z4980,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2180,Z6010,Z2180,Z2180⟩,⟨Z2991,Z6948,Z2991,Z2991⟩⟩,⟨⟨Z519,Z4364,Z519,Z519⟩,⟨(R u91 Z1407 91),Z5261,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2313 109),Z6210,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3323,(R (R Z7408 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z830,(R Z4632 u103 103),Z830,Z830⟩,⟨(R Z1552 u78 78),Z5429,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2508 113),Z6410,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3618,Z7579,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7622 u64 64),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4652,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z5437,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),Z6424,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3877,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1030,Z4832,Z1030,Z1030⟩,⟨(R u109 Z1905 109),(R Z5626 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2748 56),Z6656,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z331,Z4114,Z331,Z331⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4986,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2186,Z6024,Z2186,Z2186⟩,⟨(R Z2996 u124 124),Z6987,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u91 Z541 91),Z4386,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1412 91),Z5278,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2318 109),Z6224,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3333,(R (R Z7417 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,Z7719,(R u1 Z37 1)⟩,⟨Z930,Z4742,Z930,Z930⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5483 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6516,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z188,Z3988,Z188,Z188⟩,⟨(R u24 Z1098 24),(R Z4881 u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1969,(R Z5730 u103 103),Z1969,Z1969⟩,⟨(R Z2786 u120 120),(R Z6700 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4235,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1311,(R Z5034 u103 103),Z1311,Z1311⟩,⟨Z2215,Z6078,Z2215,Z2215⟩,⟨(R u60 Z3062 60),(R (R Z7079 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z567,Z4444,Z567,Z567⟩,⟨(R u91 Z1445 91),Z5318,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2335 45),Z6284,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3417,(R (R Z7451 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3739,Z7787,(R u65 Z69 65)⟩,⟨Z972,Z4782,Z972,Z972⟩,⟨Z1737,(R Z5534 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2588 49),Z6554,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4020 u103 103),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1147 u88 88),Z4935,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,(R Z5821 u103 103),Z2083,Z2083⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z6790 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u14 Z465 14),Z4280,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1347,Z5206,Z1347,Z1347⟩,⟨Z2246,Z6118,Z2246,Z2246⟩,⟨(R (R Z3182 u61 61) u64 64),Z7209,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z605,Z4528,Z605,Z605⟩,⟨(R u93 Z1490 93),Z5346,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3464,(R (R Z7476 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1001 24),Z4806,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5570,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6590,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z297 u78 78),Z4064,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1199 u88 88),Z4960,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2150,Z5978,Z2150,Z2150⟩,⟨(R u60 Z2950 60),(R (R Z6932 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z505,Z4328,Z505,Z505⟩,⟨(R u91 Z1392 91),Z5230,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2281,Z6178,Z2281,Z2281⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7304 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4603,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5398,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6374,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3555,(R Z7500 u64 64),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7688,(R u65 Z24 65)⟩,⟨Z883,Z4675,Z883,Z883⟩,⟨(R u93 Z1581 93),(R Z5456 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z6434,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z175,Z3881,Z175,Z175⟩,⟨(R Z1038 u88 88),(R Z4851 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1924,Z5636,Z1924,Z1924⟩,⟨Z2768,Z6664,Z2768,Z2768⟩⟩,⟨⟨Z343,Z4196,Z343,Z343⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5005,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2191,Z6034,Z2191,Z2191⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7019,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z545,Z4396,Z545,Z545⟩,⟨(R u60 Z1426 60),(R Z5285 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2322 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3341,(R (R Z7421 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,Z7724,(R u1 Z41 1)⟩,⟨Z934,Z4746,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5492,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6524,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3994,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1111 24),Z4892,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1993,Z5738,Z1993,Z1993⟩,⟨(R u63 (R u56 Z2795 56) 63),(R Z6712 u64 64),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4248,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1327,Z5042,Z1327,Z1327⟩,⟨Z2229,Z6086,Z2229,Z2229⟩,⟨(R u60 Z3072 60),(R Z7157 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z574,Z4450,Z574,Z574⟩,⟨Z1453,Z5325,Z1453,Z1453⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6300 u16 16) u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3432,(R (R Z7456 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z7823,Z88⟩,⟨Z985,Z4788,Z985,Z985⟩,⟨Z1763,Z5540,Z1763,Z1763⟩,⟨(R u113 Z2602 113),Z6562,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4029,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u24 Z1155 24),Z4941,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2107,Z5838,Z2107,Z2107⟩,⟨(R u49 Z2895 49),Z6803,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z475,Z4295,Z475,Z475⟩,⟨Z1352,Z5213,Z1352,Z1352⟩,⟨(R u60 Z2254 60),Z6142,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3198,Z7245,Z3198,Z3198⟩⟩,⟨⟨(R Z613 u80 80),Z4535,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5365 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z6340 u16 16) u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3489,(R (R Z7480 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z4813,Z1005,Z1005⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5599,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u49 Z2682 49),(R Z6598 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z308,Z4070,Z308,Z308⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4968,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2159,Z5990,Z2159,Z2159⟩,⟨(R u60 Z2961 60),(R (R Z6939 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z509,(R Z4340 u103 103),Z509,Z509⟩,⟨(R u91 Z1396 91),(R Z5239 u103 103),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2297 45),Z6192,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7364,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4616,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5410,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u104 Z2475 104),Z6386,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3570,Z7532,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,Z7701,(R u65 Z28 65)⟩,⟨Z908,Z4703,Z908,Z908⟩,⟨(R u93 Z1593 93),Z5462,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R Z6446 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u100 Z180 100),Z3885,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u93 Z1070 93),Z4857,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1945 u40 40),(R Z5717 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2778,Z6674,Z2778,Z2778⟩⟩,⟨⟨(R Z350 u103 103),Z4210,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1278 u27 27),(R Z5021 u103 103),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2203,Z6046,Z2203,Z2203⟩,⟨(R u91 Z3041 91),(R (R Z7038 u16 16) u80 80),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z551,Z4404,Z551,Z551⟩,⟨Z1430,Z5293,Z1430,Z1430⟩,⟨(R u109 Z2326 109),Z6244,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,(R (R Z7438 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,Z7730,(R u1 Z45 1)⟩,⟨Z959,Z4770,Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5510,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z6534,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4005,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1139,Z4923,Z1139,Z1139⟩,⟨(R Z1999 u40 40),(R Z5790 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2807 63),(R (R Z6764 u16 16) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4258,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,Z5194,Z1333,Z1333⟩,⟨Z2237,Z6094,Z2237,Z2237⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7191 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z585,Z4464,Z585,Z585⟩,⟨(R u29 Z1473 29),(R Z5332 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3452,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R Z7832 u64 64),(R u1 Z92 1)⟩,⟨Z992,Z4793,Z992,Z992⟩,⟨(R Z1788 u36 36),Z5554,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2612 113),Z6574,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z4043,Z283,Z283⟩,⟨Z1187,Z4947,Z1187,Z1187⟩,⟨(R u109 Z2121 109),Z5954,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),Z6834,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z479,Z4313,Z479,Z479⟩,⟨Z1356,Z5217,Z1356,Z1356⟩,⟨(R Z2264 u36 36),Z6156,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3207,(R Z7291 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z617 u80 80),Z4547,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1498 93),Z5371,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3498,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1009,Z4819,Z1009,Z1009⟩,⟨(R u100 Z1860 100),Z5603,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2714 113),Z6636,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z315,Z4088,Z315,Z315⟩,⟨(R u24 Z1209 24),Z4973,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2176,Z6004,Z2176,Z2176⟩,⟨Z2979,(R (R Z6943 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z513,Z4350,Z513,Z513⟩,⟨(R u91 Z1404 91),Z5245,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u45 Z2303 45),Z6200,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3319,(R (R Z7404 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z773 u80 80),(R Z4628 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),Z5424,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R Z6398 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3613,Z7552,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3677,Z7713,(R u65 Z32 65)⟩,⟨Z923,Z4736,Z923,Z923⟩,⟨Z1645,Z5476,Z1645,Z1645⟩,⟨(R u49 Z2527 49),Z6500,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z184,Z3976,Z184,Z184⟩,⟨(R u93 Z1083 93),Z4874,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1962 104),Z5723,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2782 u120 120),Z6692,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z354,(R Z4223 u103 103),Z354,Z354⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5027,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2210,Z6064,Z2210,Z2210⟩,⟨(R u60 Z3055 60),(R (R Z7075 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u91 Z557 91),Z4428,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1440 91),Z5305,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2331 45),Z6270,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3375,(R (R Z7442 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,Z7778,(R u65 Z65 65)⟩,⟨Z968,(R Z4776 u103 103),Z968,Z968⟩,⟨Z1712,Z5515,Z1712,Z1712⟩,⟨Z2575,Z6546,Z2575,Z2575⟩⟩,⟨⟨(R u14 Z255 14),Z4013,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1143 u88 88),(R Z4929 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5802,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6786 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4263,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R Z5200 u103 103),Z1343,Z1343⟩,⟨Z2241,Z6106,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7198 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z593,(R Z4521 u103 103),Z593,Z593⟩,⟨(R u93 Z1486 93),Z5338,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R (R Z6324 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3458,(R (R Z7471 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z996 24),Z4800,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5561 u103 103),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2616 113),Z6582,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z292,Z4056,Z292,Z292⟩,⟨(R Z1195 u88 88),Z4955,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2136,(R (R Z5970 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u113 Z2939 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z495,Z4318,Z495,Z495⟩,⟨(R u91 Z1388 91),Z5226,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u100 Z2273 100),Z6170,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7300 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4596,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1502 29),Z5388,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6360,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3505,Z7490,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z162,Z3873,Z162,Z162⟩,⟨Z1023,Z4827,Z1023,Z1023⟩,⟨(R u100 Z1864 100),Z5619,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2734,Z6644,Z2734,Z2734⟩⟩,⟨⟨Z321,Z4099,Z321,Z321⟩,⟨(R u24 Z1213 24),Z4982,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2182,Z6014,Z2182,Z2182⟩,⟨Z2992,Z6952,Z2992,Z2992⟩⟩,⟨⟨Z521,Z4370,Z521,Z521⟩,⟨(R u91 Z1408 91),Z5262,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2314 109),Z6212,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3325,(R (R Z7409 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4642 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z6412,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3619,Z7582,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37420 ok37420)
