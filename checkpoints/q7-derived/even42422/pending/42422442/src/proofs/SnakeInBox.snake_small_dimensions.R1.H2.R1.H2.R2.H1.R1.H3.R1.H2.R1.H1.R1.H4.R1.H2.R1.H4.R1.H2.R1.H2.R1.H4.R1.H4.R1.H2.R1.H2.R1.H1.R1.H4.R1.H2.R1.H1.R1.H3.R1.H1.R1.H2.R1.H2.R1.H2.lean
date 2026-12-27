import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s20074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008889885857480728) (lf 57349) (lf 57349)) (node (lf 31339370061833) (lf 882802294390292528) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595131529) (lf 140748494667812) (lf 128106595131529) (lf 128106595131529)) (lf 1103514964915290292)) (node (node (lf 4899151881) (lf 8265006121918684200988) (lf 4899151881) (lf 4899151881)) (node (lf 4362477615) (lf 9002803816279254106120) (lf 4362477615) (lf 4362477615)) (node (lf 990909030104334484) (lf 1098987168514900038) (lf 990909030104334484) (lf 990909030104334484)) (lf 3457297)) (node (node (lf 86321931657363) (lf 8265060173910305767468) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772813337) (lf 140750642856004) (lf 31339772813337) (lf 31339772813337)) (lf 1827031) (lf 3408207)) (node (node (lf 1286173) (lf 891797947497889800) (lf 1286173) (lf 1286173)) (node (lf 140750441922748) (lf 135251071254566) (lf 140750441922748) (lf 140750441922748)) (lf 15638257863) (lf 864780749122306076))) (node (node (node (lf 1335435) (lf 7527091320773662916632) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 1071964473856475204) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124504285601153092) (lf 1153029267886997542) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16577896681)) (node (node (lf 7453250302387237781643) (lf 819754091852234792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 9530605580) (lf 1466419) (lf 1466419)) (lf 999917328870719638) (lf 3522847)) (node (node (lf 6641530511650192507012) (lf 7822284274044454305838) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548467) (lf 738671708655091732) (lf 1548467) (lf 1548467)) (lf 942183) (lf 3318163)) (node (node (lf 1351843) (lf 85222084427796) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 720952) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16040943819) (lf 123156241842216))) (node (node (node (lf 10000343173) (lf 774704900767809564) (lf 10000343173) (lf 10000343173)) (node (lf 130304812916909) (lf 78074453098504) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854107422429315212) (lf 8560181059691454447664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140753999085790)) (node (node (lf 774704907278172292) (lf 963880277192015912) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 99517816152213) (lf 891789697939456012) (lf 99517816152213) (lf 99517816152213)) (lf 761931) (lf 3522863)) (node (node (lf 118207768879239) (lf 7822284278442500816950) (lf 118207768879239) (lf 118207768879239)) (node (lf 499765) (lf 10066788374) (lf 499765) (lf 499765)) (lf 7315726437) (lf 3375473)) (node (node (lf 1026919682161262724) (lf 792718756500865044) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 17181491270) (lf 1630279) (lf 1630279)) (lf 1067481769849749676) (lf 954870335466537012))) (node (node (node (lf 9597689991) (lf 7084333436405832597532) (lf 9597689991) (lf 9597689991)) (node (lf 105015240155303) (lf 127552476479496) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430150867) (lf 140753326932024) (lf 14430150867) (lf 14430150867)) (lf 3326211)) (node (node (lf 1543675923) (lf 7379517379178834346028) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 15838855276) (lf 65424767508519) (lf 65424767508519)) (lf 794717) (lf 3522881)) (node (node (lf 48932092846103) (lf 7896161332227578953792) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953575607) (lf 108862657576996) (lf 12953575607) (lf 12953575607)) (lf 16443547845) (lf 3441021)) (node (node (lf 26940786663461) (lf 16510050422) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 135255903092846) (lf 40136939708425) (lf 40136939708425)) (lf 7986913395) (lf 1008916280780783688)))) (node (node (node (node (lf 548871) (lf 7379472332187444281368) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 1044931880975925296) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747592) (lf 1153030367264423972) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 13798700558169410289718)) (node (node (lf 110511187370117) (lf 8265042150715703230492) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477613) (lf 140746615619592) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653250196) (lf 1153051260267364422) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195157)) (node (node (lf 117108525670547) (lf 6715425586424339398702) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953542185) (lf 127552879132760) (lf 35737953542185) (lf 35737953542185)) (lf 23623114840) (lf 3359063)) (node (node (lf 846763051944411276) (lf 1107970729612066824) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1597507) (lf 108863462883376) (lf 1597507) (lf 1597507)) (lf 16040911015) (lf 954852741669879836))) (node (node (node (lf 7158066364012550996100) (lf 7379562404179991855128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 1071965573368102982) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 1153030367398641702) (lf 130305886871749) (lf 130305886871749)) (lf 140753999134952)) (node (node (lf 3020005381) (lf 954862082686615592) (lf 3020005381) (lf 3020005381)) (node (lf 16308936883) (lf 9395699724) (lf 16308936883) (lf 16308936883)) (lf 53332287348821) (lf 3309861)) (node (node (lf 1237015) (lf 7084369478396991160372) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 7305703368091958116372) (lf 1564843) (lf 1564843)) (lf 1876163) (lf 3490145)) (node (node (lf 1351717) (lf 91269868142630) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 2097208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 893035) (lf 864785690750451747))) (node (node (node (lf 11074117765) (lf 954848888546983964) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 8559955857719852957704) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 22414966854) (lf 1098975073886994480) (lf 22414966854) (lf 22414966854)) (lf 135255903944894)) (node (node (lf 7527046286980775231620) (lf 963886874261880872) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702859460757) (lf 9933275156) (lf 134702859460757) (lf 134702859460757)) (lf 1810635) (lf 3178809)) (node (node (lf 819738705199775878) (lf 7896107283534492270646) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953559221) (lf 135249997512726) (lf 12953559221) (lf 12953559221)) (lf 7315693637) (lf 3195253)) (node (node (lf 25841275035655) (lf 10403102742) (lf 25841275035655) (lf 25841275035655)) (node (lf 6912794631) (lf 15973613678) (lf 6912794631) (lf 6912794631)) (lf 909359) (lf 954870335600754742))) (node (node (node (lf 10134610055) (lf 7379508363183486566428) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 6493992579054663139336) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 9002902928456405270596) (lf 14430134419) (lf 14430134419)) (lf 3482023)) (node (node (lf 14161436819) (lf 8264961094718503436332) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 140748495372324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241820701) (lf 3293509)) (node (node (lf 48932092846089) (lf 7896161338824648720460) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564855) (lf 129753378816036) (lf 1564855) (lf 1564855)) (lf 7449944167) (lf 3383707)) (node (node (lf 31339370061863) (lf 90170355810340) (lf 31339370061863) (lf 31339370061863)) (node (lf 57730333745221) (lf 747687701855387684) (lf 57730333745221) (lf 57730333745221)) (lf 1108019665060905138) (lf 1008918479804039244)))) (node (node (node (node (lf 1204357) (lf 8264916047727113371672) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 13959913528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 614411) (lf 1153051257985663012) (lf 614411) (lf 614411)) (lf 2023655)) (node (node (lf 900803497552822404) (lf 900814488306286632) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362477609) (lf 936857583271591944) (lf 4362477609) (lf 4362477609)) (node (lf 65426915254295) (lf 140753864622196) (lf 65426915254295) (lf 65426915254295)) (lf 3391773)) (node (node (lf 117108525703317) (lf 7896017207143898185774) (lf 117108525703317) (lf 117108525703317)) (node (lf 11511025036863824265240) (lf 108861583835156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 123709958095056) (lf 3293529)) (node (node (lf 8117414155484147122316) (lf 738675560435449868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 680003) (lf 129754184122416) (lf 680003) (lf 680003)) (lf 1908841) (lf 94568939094056))) (node (node (node (lf 2483101701) (lf 8265006119719660945432) (lf 2483101701) (lf 2483101701)) (node (lf 90673421184014633310388236) (lf 127553751547992) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323533) (lf 1153055656166457382) (lf 130306155323533) (lf 130306155323533)) (lf 17181868264)) (node (node (lf 42334217805837) (lf 1008906378532012072) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 129751768203276) (lf 1482805) (lf 1482805)) (lf 53332287332425) (lf 3309863)) (node (node (lf 5838659603) (lf 7379562419573154644020) (lf 5838659603) (lf 5838659603)) (node (lf 1400987) (lf 114359141859348) (lf 1400987) (lf 1400987)) (lf 1892547) (lf 3195235)) (node (node (lf 88255274414891845003001860) (lf 108862054187078) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377215173) (lf 127556503011396) (lf 125908377215173) (lf 125908377215173)) (lf 7315497005) (lf 918841537910636588))) (node (node (node (lf 13221798021) (lf 6715389547731715719196) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 90169080578056) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123159329734856) (lf 108857557303352) (lf 123159329734856) (lf 123159329734856)) (lf 17248821441)) (node (node (lf 95667109314694) (lf 8264925065921484406828) (lf 95667109314694) (lf 95667109314694)) (node (lf 1098981675319574676) (lf 11141234726) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1826971) (lf 3473723)) (node (node (lf 963870386017198214) (lf 8265096208204882935862) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685058205) (lf 891795195497594902) (lf 12685058205) (lf 12685058205)) (lf 6778560549) (lf 3309943)) (node (node (lf 88859811120682653817520134) (lf 1269816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789314) (lf 15570108504) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7449976937) (lf 954868685058244672))) (node (node (node (lf 13355901063) (lf 7379517370382741323804) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715651726) (lf 6494001586253917896712) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327135158293) (lf 140751448604740) (lf 64327135158293) (lf 64327135158293)) (lf 3178761)) (node (node (lf 46731190509587) (lf 7896071249239915102252) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968320663) (lf 114361021612080) (lf 135801968320663) (lf 135801968320663)) (lf 15101305045) (lf 3260743)) (node (node (lf 84122707067016) (lf 698139315229851656) (lf 84122707067016) (lf 84122707067016)) (node (lf 1441187619047702584) (lf 11140530214) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986864231) (lf 954870333587488792)) (node (node (lf 57728185999399) (lf 792724804284579878) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 1153012775078117412) (lf 114912455614661) (lf 114912455614661)) (lf 7852564565) (lf 7084252369413516525592)))) (node (node (node (node (lf 1204359) (lf 6715425574329711493144) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 114362363895876) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 891803990382542886) (lf 1679437) (lf 1679437)) (lf 16577781943)) (node (node (lf 1197998185629450251) (lf 1008900880973791272) (lf 1197998185629450251) (lf 1197998185629450251)) (node (lf 11879694508) (lf 140746615881736) (lf 11879694508) (lf 11879694508)) (node (lf 12618104419557713788950) (lf 140753863868504) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3408159)) (node (node (lf 99516339626117) (lf 7527091332868290822190) (lf 99516339626117) (lf 99516339626117)) (node (lf 516139) (lf 135249863294996) (lf 516139) (lf 516139)) (lf 140752589652176) (lf 3440987)) (node (node (lf 19193643030) (lf 1062934733606715404) (lf 19193643030) (lf 19193643030)) (node (lf 1728707) (lf 17181311024) (lf 1728707) (lf 1728707)) (lf 15638241481) (lf 105564055535656))) (node (node (node (lf 2483200005) (lf 8265060162915189489688) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 9530572808) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1044931877552980016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 208914457788476)) (node (node (lf 95118293049477) (lf 963875879145439272) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 792710506137124876) (lf 64325255864357) (lf 64325255864357)) (lf 12691792317210438565912) (lf 3457325)) (node (node (lf 84023517546404981246148614) (lf 7896125296833490157620) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575917) (lf 8707754996888236507156) (lf 4362575917) (lf 4362575917)) (lf 1925283) (lf 3260777)) (node (node (lf 125906229436549) (lf 129752775114860) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 13960265798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 130307833233612) (lf 864786796906020910))) (node (node (node (lf 4764803079) (lf 7822194192156302082076) (lf 4764803079) (lf 4764803079)) (node (lf 11142328842871013457958) (lf 107761266884616) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 123159329734856) (lf 17181573176) (lf 123159329734856) (lf 123159329734856)) (lf 3219847)) (node (node (lf 3288440841) (lf 7822230229749414133804) (lf 3288440841) (lf 3288440841)) (node (lf 1499191) (lf 13288718406) (lf 1499191) (lf 1499191)) (lf 999920077649821850) (lf 3375425)) (node (node (lf 31337759301653) (lf 8265042170506912530496) (lf 31337759301653) (lf 31337759301653)) (node (lf 532543) (lf 91270471270436) (lf 532543) (lf 532543)) (lf 15638241445) (lf 3219847)) (node (node (lf 1035927981531652258) (lf 1269848) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575395639430) (lf 135255500439656) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1657385143260479536) (lf 1008911876090257472))) (node (node (node (lf 2751537159) (lf 7379562406379015110684) (lf 2751537159) (lf 2751537159)) (node (lf 3288719405) (lf 792708304966385672) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 1153055658179723332) (lf 64327135043605) (lf 64327135043605)) (lf 3326217)) (node (node (lf 29139004465157) (lf 7896107278036934131756) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107986125593821334) (lf 17181032504) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14832803997) (lf 3391821)) (node (node (lf 10268868744) (lf 747682759421771784) (lf 10268868744) (lf 10268868744)) (node (lf 141300197744817) (lf 11140792358) (lf 141300197744817) (lf 141300197744817)) (lf 7986798631) (lf 878296495806578716)) (node (node (lf 57727649128485) (lf 1044926383417786406) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614601) (lf 882795691481956388) (lf 114912455614601) (lf 114912455614601)) (lf 16443662517) (lf 819738698689347608))))) (node (node (node (node (node (lf 155653) (lf 6420241640352802766872) (lf 155653) (lf 155653)) (node (lf 57728186064937) (lf 891809493645049904) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107132035209) (lf 1153029267752779812) (lf 128107132035209) (lf 128107132035209)) (lf 2023543)) (node (node (lf 4899282953) (lf 7527172387765978988572) (lf 4899282953) (lf 4899282953)) (node (lf 401455) (lf 9076590792574226530312) (lf 401455) (lf 401455)) (node (lf 1098999269653364884) (lf 140750776631366) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3522833)) (node (node (lf 99516071190675) (lf 7896161321232462676012) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558569) (lf 114362498007110) (lf 35737953558569) (lf 35737953558569)) (lf 1843297) (lf 3457359)) (node (node (lf 1279072875734867988) (lf 85221278679048) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1153027620231151792) (lf 17181229094) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15638257831) (lf 878307490923020316))) (node (node (node (lf 1597579) (lf 7822239225953552613400) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 114362498113606) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249052438445024641036) (lf 891803991590617126) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 17249001705)) (node (node (lf 1155085) (lf 864790088797028392) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 891790800940744716) (lf 3691421747) (lf 3691421747)) (lf 1108007568553951382) (lf 3178789)) (node (node (lf 7822122132367603810436) (lf 7896071250339426730030) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548459) (lf 8560027921910960783380) (lf 1548459) (lf 1548459)) (lf 106994141370981130044981282) (lf 3375457)) (node (node (lf 1368227) (lf 85222218645526) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 15570108472) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040943787) (lf 783720904101576748))) (node (node (node (lf 11074084997) (lf 864776894657396764) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 1044913188003184648) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 114361021169712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140753999085758)) (node (node (lf 918820095354028164) (lf 954875276826345512) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322573477) (lf 8707754992490189996044) (lf 134702322573477) (lf 134702322573477)) (lf 190221686292554) (lf 3424565)) (node (node (lf 118209782161559) (lf 7896071254737473241142) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 108861718052886) (lf 4094009373) (lf 4094009373)) (lf 7852597349) (lf 3408241)) (node (node (lf 8412526040113556504708) (lf 891797948303196180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5839069255) (lf 1704024) (lf 5839069255) (lf 5839069255)) (lf 130307430383788) (lf 1008905283517022260))) (node (node (node (lf 10134560903) (lf 7527055294175667142684) (lf 10134560903) (lf 10134560903)) (node (lf 97318524477583) (lf 135249057988616) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309199059) (lf 140753863868472) (lf 16309199059) (lf 16309199059)) (lf 3350935)) (node (node (lf 5570224147) (lf 7527091331768779194412) (lf 5570224147) (lf 5570224147)) (node (lf 30239992635415) (lf 15973073006) (lf 30239992635415) (lf 30239992635415)) (lf 6510321693) (lf 3547567)) (node (node (lf 31337759285257) (lf 8265096213702441074752) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953575599) (lf 13959987236) (lf 12953575599) (lf 12953575599)) (lf 16443547813) (lf 3473789)) (node (node (lf 31338833174565) (lf 2097307) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745223) (lf 135256305746036) (lf 57730333745223) (lf 57730333745223)) (lf 7852679251) (lf 954875276826345539)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527046284777389129752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1062946279485440048) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249731208) (lf 1062939679261392932) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2023667)) (node (node (lf 83572078723204) (lf 7896125283639350624284) (lf 83572078723204) (lf 83572078723204)) (node (lf 4362477613) (lf 936856483759947784) (lf 4362477613) (lf 4362477613)) (node (lf 1761367) (lf 1153055658313941062) (lf 1761367) (lf 1761367)) (lf 3326231)) (node (node (lf 117110136283283) (lf 7084360467899201519662) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953542169) (lf 96766955749396) (lf 35737953542169) (lf 35737953542169)) (lf 141302345490641) (lf 3424599)) (node (node (lf 990878240020267148) (lf 85221681758220) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 565315) (lf 13960085552) (lf 565315) (lf 565315)) (lf 16577781959) (lf 963859940924637212))) (node (node (node (lf 1089541) (lf 7527136356769936703512) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 13959913560) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 140748629147686) (lf 112713566560397) (lf 112713566560397)) (lf 17181884660)) (node (node (lf 3020136461) (lf 1008905279020367912) (lf 3020136461) (lf 3020136461)) (node (lf 12282388627) (lf 108861046964236) (lf 12282388627) (lf 12282388627)) (lf 48934106603545) (lf 3326245)) (node (node (lf 3691192343) (lf 7379517383576880857140) (lf 3691192343) (lf 3691192343)) (node (lf 1564827) (lf 936845489448812564) (lf 1564827) (lf 1564827)) (lf 1876131) (lf 3514795)) (node (node (lf 29140078370853) (lf 96767426281520) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747322053) (lf 108864805060676) (lf 117111747322053) (lf 117111747322053)) (lf 893029) (lf 864785697394393132))) (node (node (node (lf 13221601413) (lf 963856087935942684) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 82472499068936) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 22415261770) (lf 140749300236336) (lf 22415261770) (lf 22415261770)) (lf 2105569)) (node (node (lf 918828892453707908) (lf 6641611587432091074604) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322458773) (lf 10067492886) (lf 134702322458773) (lf 134702322458773)) (lf 1810587) (lf 3211577)) (node (node (lf 963853893275631750) (lf 8265042165009354391606) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953559213) (lf 17181098006) (lf 12953559213) (lf 12953559213)) (lf 7315693605) (lf 3277173)) (node (node (lf 56628003282983) (lf 11007123492) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821732469624815622) (lf 16376266868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040943791) (lf 900825483422728227))) (node (node (node (lf 11208351879) (lf 7896017197248293535772) (lf 11208351879) (lf 11208351879)) (node (lf 7010555477762724118670) (lf 738665109437841416) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1744981) (lf 1153030369411907652) (lf 1744981) (lf 1744981)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 7379562415175108132908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 792724803412164646) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 761933) (lf 3342661)) (node (node (lf 10330573028832560988180) (lf 8265096220299510841420) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564847) (lf 135250937036836) (lf 1564847) (lf 1564847)) (lf 7986815079) (lf 116561319460899)) (node (node (lf 26940786663433) (lf 882795697320525860) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166948361) (lf 7305658340891777351716) (lf 48933166948361) (lf 48933166948361)) (lf 2007157) (lf 1008922877850550356)))) (node (node (node (node (lf 1335429) (lf 7084333434206809341976) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 127553751547960) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 936845490656772134) (lf 15772262603) (lf 15772262603)) (lf 2023639)) (node (node (lf 109961364447366) (lf 918828887084204072) (lf 109961364447366) (lf 109961364447366)) (node (lf 401449) (lf 1153030365385375752) (lf 401449) (lf 401449)) (node (lf 47834326425623) (lf 1099008059235991640) (lf 47834326425623) (lf 47834326425623)) (lf 3473693)) (node (node (lf 99516071190661) (lf 8264952088618760306734) (lf 99516071190661) (lf 99516071190661)) (node (lf 11511056563710483300376) (lf 13959856148) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 140752589668572) (lf 3342681)) (node (node (lf 2342934) (lf 792718755963994124) (lf 2342934) (lf 2342934)) (node (lf 1614019) (lf 130853695766576) (lf 1614019) (lf 1614019)) (lf 7047028777) (lf 107213926793256))) (node (node (node (lf 4630585349) (lf 7822320290746845429784) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 1062977065811017832) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629957) (lf 882802288551723056) (lf 130306960629957) (lf 130306960629957)) (lf 208914994790492)) (node (node (lf 95118293049483) (lf 900825483422728232) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638579237) (lf 135249326424076) (lf 31339638579237) (lf 31339638579237)) (lf 53332287332377) (lf 3326247)) (node (node (lf 47832446984211) (lf 7527136372163099492404) (lf 47832446984211) (lf 47832446984211)) (node (lf 855787295240175770) (lf 81369766494228) (lf 855787295240175770) (lf 855787295240175770)) (lf 1892515) (lf 3309923)) (node (node (lf 88255274414894044026257412) (lf 13959913614) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377247941) (lf 129755526299716) (lf 125908377247941) (lf 125908377247941)) (lf 7315497005) (lf 954870334929666092))) (node (node (node (lf 1105927) (lf 7084324429206577840156) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 91268592222216) (lf 1433647) (lf 1433647)) (node (lf 14027423944) (lf 1044943972181000248) (lf 14027423944) (lf 14027423944)) (lf 3162371)) (node (node (lf 11678113930) (lf 7084360466799689891884) (lf 11678113930) (lf 11678113930)) (node (lf 1098977826827436180) (lf 11812323376) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1728715) (lf 3506491)) (node (node (lf 963870385950048390) (lf 7527172407557188288576) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12684992669) (lf 8560181045397803286550) (lf 12684992669) (lf 12684992669)) (lf 15906709733) (lf 3342711)) (node (node (lf 100617059360903) (lf 13154607172) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 15838576728) (lf 963880284776317062) (lf 963880284776317062)) (lf 7449976881) (lf 954868679756505152))) (node (node (node (lf 13356032135) (lf 7527091322972686172188) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 747672308692598792) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327403610181) (lf 1071964470836396100) (lf 64327403610181) (lf 64327403610181)) (lf 3211529)) (node (node (lf 29139004497941) (lf 8265006130714777223212) (lf 29139004497941) (lf 29139004497941)) (node (lf 855784546461073558) (lf 96766553423920) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101305037) (lf 3293511)) (node (node (lf 10268885140) (lf 698140414741495816) (lf 10268885140) (lf 10268885140)) (node (lf 1441187619047702576) (lf 107763280150566) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449927751) (lf 89620666974236)) (node (node (lf 57727112241161) (lf 91269867438118) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 8560081973902582349860) (lf 128106595147973) (lf 128106595147973)) (lf 7852433461) (lf 7895909108658213191704)))) (node (node (node (node (lf 1335431) (lf 7084360455804573614104) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 107762542116932) (lf 15772016811) (lf 15772016811)) (node (lf 42336231399437) (lf 1044926379994841126) (lf 42336231399437) (lf 42336231399437)) (lf 16577650871)) (node (node (lf 9597722763) (lf 864786790262095912) (lf 9597722763) (lf 9597722763)) (node (lf 105564995961004) (lf 9003056017858387312648) (lf 105564995961004) (lf 105564995961004)) (node (lf 135804116164759) (lf 1153055660864077932) (lf 135804116164759) (lf 135804116164759)) (lf 3440927)) (node (node (lf 117108525670533) (lf 7896026214343152943150) (lf 117108525670533) (lf 117108525670533)) (node (lf 417835) (lf 17181081620) (lf 417835) (lf 417835)) (lf 843877) (lf 3473755)) (node (node (lf 303139) (lf 1071941932861472780) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 13153894456) (lf 1613893) (lf 1613893)) (lf 128108541542600) (lf 107215269134376))) (node (node (node (lf 4630683653) (lf 7896161310237346398232) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 792711608869978120) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 140749299974192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17249001711)) (node (node (lf 112710479093893) (lf 1008911876090232872) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864341) (lf 7305793435686459179020) (lf 64325255864341) (lf 64325255864341)) (lf 12691760790363645214744) (lf 3359023)) (node (node (lf 100615582834835) (lf 8265105214304626065460) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575901) (lf 8781541973183208931348) (lf 4362575901) (lf 4362575901)) (lf 1990819) (lf 3309929)) (node (node (lf 810742502000967812) (lf 130852286742638) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412634141899923931268) (lf 13288276038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130307833233580) (lf 954870335063883822))) (node (node (node (lf 2617434119) (lf 7895981168451274506268) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567662002218) (lf 108860778528776) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 1728595) (lf 129749620555832) (lf 1728595) (lf 1728595)) (lf 3285391)) (node (node (lf 18254004236) (lf 7896017206044386557996) (lf 18254004236) (lf 18254004236)) (node (lf 31339772796967) (lf 1704078) (lf 31339772796967) (lf 31339772796967)) (lf 1810525) (lf 3408193)) (node (node (lf 48929945346069) (lf 7822338327135587500096) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228309039) (lf 96768029491236) (lf 4228309039) (lf 4228309039)) (lf 16443613413) (lf 3375485)) (node (node (lf 1035923583015338118) (lf 15570526312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 17181769832) (lf 1646665) (lf 1646665)) (lf 202317522370608) (lf 1008913531800387648))) (node (node (node (lf 4899020807) (lf 7527136358968959959068) (lf 4899020807) (lf 4899020807)) (node (lf 3288719401) (lf 7305703361494888349704) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726248130400632852) (lf 114362497564742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3457291)) (node (node (lf 46732801187861) (lf 8265042159511796252716) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220062870) (lf 114362363789380) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 14832738461) (lf 3457357)) (node (node (lf 1286299) (lf 792718755695558664) (lf 1286299) (lf 1286299)) (node (lf 141300197728433) (lf 127554489745446) (lf 141300197728433) (lf 141300197728433)) (lf 6912794663) (lf 783715955829489692)) (node (node (lf 31338833158153) (lf 1062940781927301158) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 891802890870915108) (lf 128106595147913) (lf 128106595147913)) (lf 16443547861) (lf 864774695634141208))))) (node (node (node (node (node (lf 155655) (lf 6715389545532692463640) (lf 155655) (lf 155655)) (node (lf 57727649128457) (lf 114361021718576) (lf 57727649128457) (lf 57727649128457)) (node (lf 936859236700815496) (lf 891802892078989348) (lf 936859236700815496) (lf 936859236700815496)) (lf 1684411689229664342)) (node (node (lf 79791760605869319544422404) (lf 7822320292945868685340) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288703017) (lf 1153018270757289992) (lf 3288703017) (lf 3288703017)) (node (lf 1098995421161226388) (lf 8781695123058330501190) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522835)) (node (node (lf 117108257235091) (lf 8265096202707324796972) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558553) (lf 13959807064) (lf 35737953558553) (lf 35737953558553)) (lf 193520556802136) (lf 3539279)) (node (node (lf 1279072875734867980) (lf 1044920334828765192) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 140750441922736) (lf 11811618864) (lf 140750441922736) (lf 140750441922736)) (lf 16577847527) (lf 900827138327379996))) (node (node (node (lf 1335443) (lf 7896026202248525037592) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 108862053744710) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285601153036) (lf 8560181054193896308774) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 17248985321)) (node (node (lf 1946263563) (lf 900818886352863272) (lf 1946263563) (lf 1946263563)) (node (lf 12282405043) (lf 78074721533964) (lf 12282405043) (lf 12282405043)) (lf 1108003719927611542) (lf 3195173)) (node (node (lf 7822230218758660702340) (lf 8265006131814288850990) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548443) (lf 7305658332095684329492) (lf 1548443) (lf 1548443)) (lf 1892581) (lf 3408225)) (node (node (lf 1400995) (lf 1269902) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 15838576696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1071986469458493610) (lf 878297596391964716))) (node (node (node (lf 13221568645) (lf 900805692213231644) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 81372987424776) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449698375) (lf 1098992670099800112) (lf 7449698375) (lf 7449698375)) (lf 140753998954686)) (node (node (lf 918828891447050372) (lf 963882476215304232) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996881045) (lf 8707908114877520871436) (lf 103915996881045) (lf 103915996881045)) (lf 1827037) (lf 3359031)) (node (node (lf 118209782145171) (lf 8265006136212335362102) (lf 118209782145171) (lf 118209782145171)) (node (lf 499757) (lf 13959872534) (lf 499757) (lf 499757)) (lf 7047258181) (lf 3457393)) (node (node (lf 1368103) (lf 114359612375060) (lf 1368103) (lf 1368103)) (node (lf 6912925767) (lf 15570960488) (lf 6912925767) (lf 6912925767)) (lf 1957999) (lf 1008913530995081268))) (node (node (node (lf 11208302727) (lf 7895990175650529263644) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221927) (lf 17180983304) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 891820484265033796) (lf 14295916691) (lf 14295916691)) (lf 3416479)) (node (node (lf 10109185075051545919507) (lf 7822239236948668891180) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 34638307581975) (lf 16509943926) (lf 34638307581975) (lf 34638307581975)) (lf 6241820749) (lf 3178821)) (node (node (lf 48929945329673) (lf 8265105220901695832128) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581247) (lf 11006574628) (lf 1581247) (lf 1581247)) (lf 15369543845) (lf 3506557)) (node (node (lf 22542605918217) (lf 747687708499165220) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 17181884534) (lf 48933166964745) (lf 48933166964745)) (lf 7852679219) (lf 954875284275494988)))) (node (node (node (node (lf 1106053) (lf 7822194189957278826520) (lf 1106053) (lf 1106053)) (node (lf 3154468875) (lf 1071953478740197424) (lf 3154468875) (lf 3154468875)) (node (lf 1663051) (lf 140748494929956) (lf 1663051) (lf 1663051)) (lf 16577880279)) (node (node (lf 900803497552822404) (lf 783720896249823272) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 401453) (lf 8560172030501967134728) (lf 401453) (lf 401453)) (node (lf 65426915254343) (lf 127557308317784) (lf 65426915254343) (lf 65426915254343)) (lf 3424537)) (node (node (lf 86321931657349) (lf 7527082325669036064814) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638497305) (lf 9932570644) (lf 31339638497305) (lf 31339638497305)) (lf 141302345474257) (lf 3211609)) (node (node (lf 990895282651873428) (lf 698139315498287116) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 581699) (lf 11811881008) (lf 581699) (lf 581699)) (lf 16577781927) (lf 1008895937198424092))) (node (node (node (lf 872488965) (lf 7822284261949826400280) (lf 872488965) (lf 872488965)) (node (lf 90671650296583557193433100) (lf 129756331991148) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323589) (lf 8707908129171172032550) (lf 130306155323589) (lf 130306155323589)) (lf 16510779624)) (node (node (lf 5167620109) (lf 864791188308672552) (lf 5167620109) (lf 5167620109)) (node (lf 16308953267) (lf 13959790604) (lf 16308953267) (lf 16308953267)) (lf 53332287348809) (lf 3162407)) (node (node (lf 5838675991) (lf 7527091336166825705524) (lf 5838675991) (lf 5838675991)) (node (lf 1466539) (lf 882786895388934164) (lf 1466539) (lf 1466539)) (lf 1925351) (lf 3539297)) (node (node (lf 88255274414894044227608610) (lf 10403037240) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125907840344261) (lf 13960249412) (lf 125907840344261) (lf 125907840344261)) (lf 893005) (lf 878307491996762156))) (node (node (node (lf 11074183301) (lf 1008892084880736284) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 6493929528659879837704) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 22415261766) (lf 891820483057057848) (lf 22415261766) (lf 22415261766)) (lf 2105537)) (node (node (lf 95667109314694) (lf 7084333445201925619756) (lf 95667109314694) (lf 95667109314694)) (node (lf 846776247694688404) (lf 140747555848214) (lf 846776247694688404) (lf 846776247694688404)) (lf 1827027) (lf 3277113)) (node (node (lf 963870386017198226) (lf 7896125297933001785398) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953559197) (lf 7305649325995941199894) (lf 12953559197) (lf 12953559197)) (lf 7852564549) (lf 3309941)) (node (node (lf 56628540153895) (lf 11141341222) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023060679) (lf 16510484598) (lf 127008023060679) (lf 127008023060679)) (lf 16040911023) (lf 918839888039215168))) (node (node (node (lf 13355835527) (lf 8264952078723155656732) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715651750) (lf 8560027915313891016712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327135158341) (lf 114362363347012) (lf 64327135158341) (lf 64327135158341)) (lf 3547567)) (node (node (lf 1220629) (lf 7527136367765052981292) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 96766553161776) (lf 100617327796375) (lf 100617327796375)) (lf 6241755165) (lf 3162439)) (node (node (lf 84122774184073) (lf 698134917183275016) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 17181212708) (lf 1581121) (lf 1581121)) (lf 7047274567) (lf 734172511369134104)) (node (node (lf 57727649128487) (lf 1044925283906158628) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 8560036937906308562980) (lf 57729259970569) (lf 57729259970569)) (lf 7852679253) (lf 6346382606463792283672)))) (node (node (node (node (lf 1597573) (lf 7527055291976643887128) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 130852286480440) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 8560081975002093977638) (lf 13758980235) (lf 13758980235)) (lf 2023607)) (node (node (lf 109961364447364) (lf 954857684640038952) (lf 109961364447364) (lf 109961364447364)) (node (lf 532529) (lf 114358336815112) (lf 532529) (lf 532529)) (node (lf 65426780905495) (lf 140753326932056) (lf 65426780905495) (lf 65426780905495)) (lf 3490077)) (node (node (lf 117108257235077) (lf 7084369475098456277038) (lf 117108257235077) (lf 117108257235077)) (node (lf 516157) (lf 9932832788) (lf 516157) (lf 516157)) (lf 1153045214564942032) (lf 3359067)) (node (node (lf 19193643030) (lf 882790748511567884) (lf 19193643030) (lf 19193643030)) (node (lf 1630403) (lf 134152230699056) (lf 1630403) (lf 1630403)) (lf 13282128667113555558440) (lf 95668450738216))) (node (node (node (lf 2483134469) (lf 7896107267041817853976) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 1071986464089030764) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 114361020907568) (lf 121509793800333) (lf 121509793800333)) (lf 208914994790460)) (node (node (lf 112710479093899) (lf 918839882200645672) (lf 112710479093899) (lf 112710479093899)) (node (lf 33538930286629) (lf 8707610877302113878028) (lf 33538930286629) (lf 33538930286629)) (lf 48933972287513) (lf 3162411)) (node (node (lf 5838659591) (lf 7896071253637961613364) (lf 5838659591) (lf 5838659591)) (node (lf 1548349) (lf 1044916484390191124) (lf 1548349) (lf 1548349)) (lf 1990891) (lf 3178857)) (node (node (lf 99517413499013) (lf 10403037272) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 135253084520516) (lf 117111747289221) (lf 117111747289221)) (lf 130307900154029) (lf 1008900885470511148))) (node (node (node (lf 1543577607) (lf 7379472334386467536924) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060967) (lf 96766150443016) (lf 61026184060967) (lf 61026184060967)) (node (lf 15034097868) (lf 1098987168514752568) (lf 15034097868) (lf 15034097868)) (lf 3187075)) (node (node (lf 11678113926) (lf 7379508371979579588652) (lf 11678113926) (lf 11678113926)) (node (lf 9002857884217955877012) (lf 1163320) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1728667) (lf 3522875)) (node (node (lf 1253401) (lf 7822320312737077985344) (lf 1253401) (lf 1253401)) (node (lf 4362592311) (lf 140747555405846) (lf 4362592311) (lf 4362592311)) (lf 16443580645) (lf 3449251)) (node (node (lf 127005875364007) (lf 13288824902) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 16509747288) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7449944113) (lf 954870336271843392))) (node (node (node (lf 1122313) (lf 7896026204447548293148) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 8560036922513145774088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 140750642413636) (lf 48933972254741) (lf 48933972254741)) (lf 3260681)) (node (node (lf 46731190542357) (lf 7527172396562072010796) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 1062946278613024816) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101304989) (lf 3342663)) (node (node (lf 84122707067016) (lf 10402988040) (lf 84122707067016) (lf 84122707067016)) (node (lf 1441187619047669808) (lf 108862791794726) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7449927719) (lf 107212853018652)) (node (node (lf 31339370061861) (lf 891803996086911014) (lf 31339370061861) (lf 31339370061861)) (node (lf 110514274869385) (lf 8707655926492527198244) (lf 110514274869385) (lf 110514274869385)) (lf 13724904574675183108148) (lf 8264843990133075312664)))) (node (node (node (node (lf 1597575) (lf 7084369463003828371480) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 1044942876092203076) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 1062940778772758566) (lf 51132458639373) (lf 51132458639373)) (lf 16577650871)) (node (node (lf 13624254603) (lf 918829986595848232) (lf 13624254603) (lf 13624254603)) (node (lf 12886352046) (lf 1153051256106614792) (lf 12886352046) (lf 12886352046)) (lf 135804116066455) (lf 3473695)) (node (node (lf 117110136348821) (lf 7379562416274619760686) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414164371881738282) (lf 7231862348601457147924) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 942181) (lf 3490139)) (node (node (lf 319523) (lf 1098963530625744908) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 13288128568) (lf 46734412161093) (lf 46734412161093)) (lf 1925227) (lf 116559171977256))) (node (node (node (lf 4630814725) (lf 8265096191712208519192) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 882783601417551880) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 1153029268558086192) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17248936159)) (node (node (lf 112711552835717) (lf 918844280247222312) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 8560172032700990390284) (lf 64324987297813) (lf 64324987297813)) (lf 12691792317210438467608) (lf 3457327)) (node (node (lf 118207768879251) (lf 7379562420672666271798) (lf 118207768879251) (lf 118207768879251)) (node (lf 532541) (lf 91269531746326) (lf 532541) (lf 532541)) (lf 8929278100447367282850) (lf 3342697)) (node (node (lf 1026919682631049378) (lf 135250333253750) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670170696942895236) (lf 127556637229126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1067481769849749676) (lf 864790088797028387))) (node (node (node (lf 4764917767) (lf 6641611578635998052380) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567662002214) (lf 13959757832) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5839167571) (lf 17180590136) (lf 5839167571) (lf 5839167571)) (lf 3293443)) (node (node (lf 18254004232) (lf 8264952087519248678956) (lf 18254004232) (lf 18254004232)) (node (lf 34638441930791) (lf 1163352) (lf 34638441930791) (lf 34638441930791)) (lf 6510321749) (lf 3473729)) (node (node (lf 31337759301641) (lf 7896125303430559924288) (lf 31337759301641) (lf 31337759301641)) (node (lf 516151) (lf 11006312484) (lf 516151) (lf 516151)) (lf 15906676933) (lf 3391869)) (node (node (lf 1035927981061849222) (lf 15838961772) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 135255768875116) (lf 48933166964805) (lf 48933166964805)) (lf 202317522337840) (lf 918844288233209928))) (node (node (node (lf 2751537157) (lf 7822284264148849655836) (lf 2751537157) (lf 2751537157)) (node (lf 3288719401) (lf 792708307113869320) (lf 3288719401) (lf 3288719401)) (node (lf 134704470204565) (lf 1044949476047650886) (lf 134704470204565) (lf 134704470204565)) (lf 3375377)) (node (node (lf 83418980732527781374738436) (lf 7822338316140471222316) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953558581) (lf 107761669701700) (lf 35737953558581) (lf 35737953558581)) (lf 15101321431) (lf 3490125)) (node (node (lf 1269907) (lf 85221278416904) (lf 1269907) (lf 1269907)) (node (lf 106115624304816) (lf 129753513033766) (lf 106115624304816) (lf 106115624304816)) (lf 16040927463) (lf 810737553593761820)) (node (node (lf 57728185999397) (lf 1071947981182058534) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 1044925280483213348) (lf 128107132035269) (lf 128107132035269)) (lf 16443547829) (lf 900803493189976088))))) (node (node (node (node (node (lf 286727) (lf 7084324427007554584600) (lf 286727) (lf 286727)) (node (lf 57728185999369) (lf 96767425839152) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044945627757707400) (lf 8560181053094384680996) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1684411689229664310)) (node (node (lf 110511187370119) (lf 7896107269240841109532) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288703017) (lf 1044909887320424456) (lf 3288703017) (lf 3288703017)) (node (lf 9003002017000365523092) (lf 9003056051943247773766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178773)) (node (node (lf 99516339626131) (lf 8265105209906579554348) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772715033) (lf 127557308629096) (lf 31339772715033) (lf 31339772715033)) (lf 23623114844) (lf 3424597)) (node (node (lf 10478164998020038557708) (lf 1062934733338279944) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 140750441906352) (lf 107763951239216) (lf 140750441906352) (lf 140750441906352)) (lf 16040911047) (lf 918841536836894748))) (node (node (node (lf 1597587) (lf 8264961083723387158552) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 1062958374113345606) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082885) (lf 8781541983078813581350) (lf 114912724082885) (lf 114912724082885)) (lf 140753999134952)) (node (node (lf 1946263557) (lf 918833285130780712) (lf 1946263557) (lf 1946263557)) (node (lf 12148170899) (lf 96766418878476) (lf 12148170899) (lf 12148170899)) (lf 1108007568553853078) (lf 3260709)) (node (node (lf 7822230220957683957892) (lf 7896125293534955274286) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564851) (lf 792714902036152340) (lf 1564851) (lf 1564851)) (lf 1925349) (lf 3473761)) (node (node (lf 1466531) (lf 90170356514852) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 16509747256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941613) (lf 810742501865848876))) (node (node (node (lf 10000375941) (lf 918820090991149084) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 6493920521460625080328) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 183625824419910) (lf 1044931877553242160) (lf 183625824419910) (lf 183625824419910)) (lf 140753462083774)) (node (node (lf 918828892453707914) (lf 1008918473160097832) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702859460773) (lf 1153051256375050252) (lf 134702859460773) (lf 134702859460773)) (lf 1810643) (lf 3424567)) (node (node (lf 118209782145159) (lf 7527172402059630149686) (lf 118209782145159) (lf 118209782145159)) (node (lf 499741) (lf 10067050518) (lf 499741) (lf 499741)) (lf 7047258149) (lf 3482023)) (node (node (lf 30239724216359) (lf 85222083985428) (lf 30239724216359) (lf 30239724216359)) (node (lf 5839052807) (lf 15839395948) (lf 5839052807) (lf 5839052807)) (lf 909415) (lf 864791188308672547))) (node (node (node (lf 13355786375) (lf 7084360458003596869660) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221903) (lf 6125057697579801018376) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309215443) (lf 8560181070686570725444) (lf 16309215443) (lf 16309215443)) (lf 3449251)) (node (node (lf 10134659219) (lf 7896026213243641315372) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 2097294) (lf 65424633159703) (lf 65424633159703)) (lf 761941) (lf 3195205)) (node (node (lf 48932092846101) (lf 8265096218100487585864) (lf 48932092846101) (lf 48932092846101)) (node (lf 12819292335) (lf 127554355527716) (lf 12819292335) (lf 12819292335)) (lf 1892455) (lf 3539325)) (node (node (lf 57727112241189) (lf 792723704772952100) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 6494001601647080685604) (lf 57729259986953) (lf 57729259986953)) (lf 16309182643) (lf 1008918477656555596)))) (node (node (node (node (lf 1138821) (lf 7895981166252251250712) (lf 1138821) (lf 1138821)) (node (lf 7181033515) (lf 107762541953080) (lf 7181033515) (lf 7181033515)) (node (lf 630859) (lf 8707908128071660404772) (lf 630859) (lf 630859)) (lf 16577880247)) (node (node (lf 109960357789828) (lf 864785690750451752) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362477609) (lf 1153029265873731592) (lf 4362477609) (lf 4362477609)) (node (lf 48934106488855) (lf 17181573208) (lf 48934106488855) (lf 48934106488855)) (lf 3375389)) (node (node (lf 99516339658901) (lf 7822230230848925761582) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953443865) (lf 107762072190996) (lf 35737953443865) (lf 35737953443865)) (lf 1153045214564942032) (lf 3277145)) (node (node (lf 990895282651873420) (lf 10403020812) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 614467) (lf 127555160834096) (lf 614467) (lf 614467)) (lf 15503777959) (lf 1008913529384468508))) (node (node (node (lf 1409359877) (lf 7896071238244798824472) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 130855843618926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 1153051258119880742) (lf 114912724033677) (lf 114912724033677)) (lf 17181884648)) (node (node (lf 5167751181) (lf 900819985864507432) (lf 5167751181) (lf 5167751181)) (node (lf 8929043885775664726162) (lf 9395961868) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 53332287348761) (lf 3211559)) (node (node (lf 47832447000599) (lf 8264961099116549947444) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466523) (lf 891794094777892884) (lf 1466523) (lf 1466523)) (lf 1990887) (lf 3162467)) (node (node (lf 88255274378863047984037892) (lf 107762542559300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713432342661) (lf 13154058308) (lf 112713432342661) (lf 112713432342661)) (lf 892973) (lf 918828892922937388))) (node (node (node (lf 13221666949) (lf 6641602571436743295004) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 675614716802023432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 140750642249784) (lf 123709085556937) (lf 123709085556937)) (lf 17248821441)) (node (node (lf 9597698182) (lf 7895990184446622285868) (lf 9597698182) (lf 9597698182)) (node (lf 1098981675319574692) (lf 11007016996) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1827019) (lf 3391803)) (node (node (lf 7896026202252887867526) (lf 7896161326730020814902) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 1153029266813255702) (lf 12685058221) (lf 12685058221)) (lf 7852564517) (lf 3211639)) (node (node (lf 88859811084653856798556166) (lf 11812429872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 2097360) (lf 118210990497927) (lf 118210990497927)) (lf 131407344877742) (lf 918839882200670272))) (node (node (node (lf 11208417415) (lf 7084369465202851627036) (lf 11208417415) (lf 11208417415)) (node (lf 8781442908838841073806) (lf 1153011673687425032) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 46734814781461) (lf 1044949475913433156) (lf 46734814781461) (lf 46734814781461)) (lf 3383707)) (node (node (lf 29139004465171) (lf 7822284272944942678060) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642742935) (lf 891809492772634672) (lf 105015642742935) (lf 105015642742935)) (lf 761885) (lf 3211591)) (node (node (lf 84122707067016) (lf 85221681725448) (lf 84122707067016) (lf 84122707067016)) (node (lf 11806208975238779568176) (lf 96768163708966) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7047274535) (lf 864774695634100248)) (node (node (lf 31338833174537) (lf 1062939682415673380) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745161) (lf 8707610890496253411364) (lf 57730333745161) (lf 57730333745161)) (lf 7852679221) (lf 6420169582758764707864)))) (node (node (node (node (lf 1138823) (lf 7895990173451506008088) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 891820488761327684) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 1153018272770555942) (lf 15772246155) (lf 15772246155)) (lf 16577781975)) (node (node (lf 1138699) (lf 963864884028997672) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 1044949471886901256) (lf 106114751783085) (lf 106114751783085)) (node (lf 12617969311018801217558) (lf 140753461166168) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3359007)) (node (node (lf 117110136316053) (lf 7379517380278345973806) (lf 117110136316053) (lf 117110136316053)) (node (lf 499755) (lf 127553281785876) (lf 499755) (lf 499755)) (lf 140752589668560) (lf 3391835)) (node (node (lf 2342974) (lf 1044920335097200652) (lf 2342974) (lf 2342974)) (node (lf 1663171) (lf 135251742343216) (lf 1663171) (lf 1663171)) (lf 15638257865) (lf 98966985670696))) (node (node (node (lf 4630618117) (lf 7896125281440327368728) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 6493884492663606050824) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 96762929283120) (lf 130305886822541) (lf 130305886822541)) (lf 208914994659388)) (node (node (lf 112711552835723) (lf 954868679756480552) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638464533) (lf 7305703363693911605260) (lf 31339638464533) (lf 31339638464533)) (lf 53332287234073) (lf 3391789)) (node (node (lf 5838921751) (lf 8265006135112823734324) (lf 5838921751) (lf 5838921751)) (node (lf 4362575925) (lf 891794095985967124) (lf 4362575925) (lf 4362575925)) (lf 1925315) (lf 3211625)) (node (node (lf 125906229502117) (lf 127553751859304) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 17181474884) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 130307497500845) (lf 1008913530458210348))) (node (node (node (lf 2617319431) (lf 7527046286976412385308) (lf 2617319431) (lf 2617319431)) (node (lf 11142112670088899674150) (lf 9127264264) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 15034097864) (lf 140750776483896) (lf 15034097864) (lf 15034097864)) (lf 3195139)) (node (node (lf 95667109314694) (lf 7527082324569524437036) (lf 95667109314694) (lf 95667109314694)) (node (lf 1098981675319459988) (lf 13154500676) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1663131) (lf 3350935)) (node (node (lf 13745439023113) (lf 7896107289032050409536) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592303) (lf 1153051257046138902) (lf 4362592303) (lf 4362592303)) (lf 15638241477) (lf 3187075)) (node (node (lf 819750800901554310) (lf 1704091) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466154191170060422) (lf 2097240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315726385) (lf 1008911880586788928))) (node (node (node (lf 1677795335) (lf 8264961085922410414108) (lf 1677795335) (lf 1677795335)) (node (lf 1450033) (lf 1153012773199069192) (lf 1450033) (lf 1450033)) (node (lf 64327403610133) (lf 1153051260133146692) (lf 64327403610133) (lf 64327403610133)) (lf 3293449)) (node (node (lf 46732801155093) (lf 7822320301741961707564) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161174) (lf 140749300678704) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 14832804045) (lf 3375437)) (node (node (lf 10268885128) (lf 738675560167014408) (lf 10268885128) (lf 10268885128)) (node (lf 1441187618913452080) (lf 13960003622) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 7986798663) (lf 774708756574732316)) (node (node (lf 26940786647049) (lf 114360350629926) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035271) (lf 9002803831672416895012) (lf 128107132035271) (lf 128107132035271)) (lf 16443662549) (lf 810731499300388888)))) (node (node (node (node (lf 1204363) (lf 7379517368183718068248) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 1062957274601717828) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 140748628885542) (lf 59928551661581) (lf 59928551661581)) (lf 17249001717)) (node (node (lf 13624270987) (lf 963865983540641832) (lf 13624270987) (lf 13624270987)) (node (lf 12886352044) (lf 1153055654153191432) (lf 12886352044) (lf 12886352044)) (lf 1108007568553951430) (lf 3490079)) (node (node (lf 117110136283269) (lf 7527136368864564609070) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564861) (lf 7305649324896429572116) (lf 1564861) (lf 1564861)) (lf 827427) (lf 3539291)) (node (node (lf 352291) (lf 140747891376140) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 1703992) (lf 55531042086981) (lf 55531042086981)) (lf 16040960235) (lf 116561319460904))) (node (node (node (lf 9463472261) (lf 8265105198911463276568) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 891790800672309256) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 891809489148756016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17248936127)) (node (node (lf 112711552966797) (lf 954873077803057192) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 8707745985290935238668) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12691792317210304249880) (lf 3506479)) (node (node (lf 100615582834823) (lf 7527136373262611120182) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094074909) (lf 96767089967126) (lf 4094074909) (lf 4094074909)) (lf 1876069) (lf 3285391)) (node (node (lf 1026915284114751620) (lf 10403086356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 135253218738246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 130307833036972) (lf 864790095440904244))) (node (node (node (lf 4765048839) (lf 6715398554930970476572) (lf 4765048839) (lf 4765048839)) (node (lf 97318524510375) (lf 9127526408) (lf 97318524510375) (lf 97318524510375)) (node (lf 5704933395) (lf 1062977062656868408) (lf 5704933395) (lf 5704933395)) (lf 3318163)) (node (node (lf 149536802701320) (lf 7084369473998944649260) (lf 149536802701320) (lf 149536802701320)) (node (lf 31339772698647) (lf 15570419816) (lf 31339772698647) (lf 31339772698647)) (lf 6510321741) (lf 3506497)) (node (node (lf 48929945346057) (lf 8265060184905422045248) (lf 48929945346057) (lf 48929945346057)) (node (lf 516143) (lf 107763145932836) (lf 516143) (lf 516143)) (lf 15906676901) (lf 3416479)) (node (node (lf 8486322024707295297670) (lf 15973179502) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 17181802604) (lf 57729259987013) (lf 57729259987013)) (lf 202317388120112) (lf 954873085252239432))) (node (node (node (lf 2751668233) (lf 7896071240443822080028) (lf 2751668233) (lf 2751668233)) (node (lf 4362477615) (lf 8560081958509419560968) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653364932) (lf 1044943972181147718) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3408145)) (node (node (lf 83418980840614172431630340) (lf 7896125292435443646508) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813353) (lf 1044942875219787844) (lf 31339772813353) (lf 31339772813353)) (lf 1843423) (lf 3359055)) (node (node (lf 1269899) (lf 882790748243132424) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151792) (lf 130853024677926) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16577798375) (lf 819744752848519196)) (node (node (lf 57727112224777) (lf 96767425577008) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 1062939679261130788) (lf 114912455598217) (lf 114912455598217)) (lf 16443416757) (lf 963853888912687128))))))
set_option maxRecDepth 524288 in
private def p20074 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14661c984f109e60efa28bc519098a145a36ac31d0dc61b52363c7550d8d063e0bd818e9ab7026c0614d5982fe05ec06147498eb21d226abc09b019d35560d282150051354e17081d09aa30d8c1be4d4f803614f23a5c38d00be0f2a39fc73f0e95353615283329a97068c2c4853c9a8f331c33846a58d4a350e3ac86729a3f331c39a46ed8dda1d5c33847078eaa1c1a68ec19b19ee06ca685c7250a0933fe270863299e30e2c1d24ce58d462dfe3ab86ec967f132c26b843a967b066c0d74ae384d6173a56fc3410c692b4615b8547007206c2356c54507d21652065c3110d5a1d5c36440c7818e003c0654acb86ba04ac0ca4ac986be065a39cc64d0c891aae1ab8d1e8d1b0d142d986388cb3141c1b986578e521cac36f438789fe0e1a2dec4eb0b5a32fa1c3c64f070b0d943234095870e0c7c1c24093812a0034049456b803e006406743d98016196432b407980e201e206ac29719c901ee3aa868c80f30e5424e858b07b101de1b586488003015c02c80d900022b645c48b7500a601da02ac547035d000606c805500ae014c0008acb167a2cfc03bc26301a9000606c805700a6000403b8b8b15b61ce406a40778002036403c807700f6015c02986ab0e7215ac5bf85870b7a346c1f88b728ad7014c2c7800903be03541788adf15c62b942b58d1b0b9e0fc42cf8ad719e22b8239cc73915a2099c5bf473984ca098c57146ab95a62dbc5c983a384d20352000c0d900ae014c0008b8b15b62ddc13180058346163c0ed400180f201dc03d805700a6000400286ab0746002406a8ade8d5734bc5bd43a38346163c1318adf07ee0e8c6a34005800201e403d805700a61aac00280d515a10016029858f01aa0012355c00101b201e403b807b00ae1aac2de8d1c8d57098c2c78053000b001468d43a38e720772002c1a307e22b7456b86ab19fe0e8c567841f15922b84026823d0abe06fa000c39501b201e403b807b00ae01640298b6f0b1e34bc1ec8d1b171e2e3424583f10ad22e1c3558001000a2d6c235847316162e54073804d059604946a181431a151a261b486428013068c2c181da8003002400086889a9317fc3164d47872a0fdc2c083d69a8b0a9417a4d3b809e049268fc33d06e51c3e69886ca8cb7196c38784ba8e73050c3fe46cd8e7e1b320ebc1a303ad16f60298b791a5e2dec1ca85bd16fe161c1ec849d0e7215ac5c04d1d9a3a0fc469d85d116f916f60298d2f16f615a41ca873907b21494296858b1702347c20c841f0d562df45ac823d0b791ce60298d2f16f61514245849d0e722e026a1c58f072a036403c807700f6014c56982691a5e0f645c98b8f091612742a28569171a2e5c39ccd1f08321ce42ca4d418a06115269fc393034201440144d3988c21362003c2b7000e00042b485471a7134f61f98d2c9a7710b4229474d9a6e165232fc65f0e9926ee4dd84d89a7316540d88d379a621cda69ac56500a20eea07ec7210dd1001623a8005000203f2699c70d1a631d6435247f785fa1fda39cc7390cb611543878503097934be1fb8d2d8b02346a419c47510651aae2b48545000e000467f8595015e1cf40d786638cc61aaa050c17f01410e8e23a8009000215142b483a28d1315141d1c59519de0e9a07ec4bb07461c343ac80ad0d1203f2678c41f19e134ae39c8d298e7e1c3a693c09f019d0f4e1ca83d29a370e541ea4d11872a346a336c6a10a0e19b439646979a221a5a692c4491a4719a434e4d218e46141a68fc56b19e1347656b8b8704c62dca68dc58f07a934662c681dc9a2f039c0a44d15889e144234ac4f50d29344e1a9818c8dff138c22485070dfe34463b487229a1f046c08480289a1b041408a80289a172e240ef8b6e831b13e40c64d0989ee1202683c58b1a0b0e541ec470b8e16141a681c3950b1e0f620efc1a30b1e077a680c34b070133fe2b48cf099fb1da437f4cfb8eb21b9a67cc58f03b91c263b487088e07195439246698cd21c0a35bc75f0d6d1c2e65d87248ccf199c3854cf78dd21c843544cf5869633821d1c00900020e8c679c4bb0dce1d643864ca789f6329a678c009000215141d2859519df1b9c3ac873699db05fc06746c38d861d543b04ceb842609b2674c66b0ec9339e05185a719c1047e08f83b509111d16334874499a30d0c6684ce586960df2671c1a5034e0cca670c2130499337e35687570dc93376030808f001e033a66dc66506e11ad6334868101b51a4636d86558ebe1a42108c6550d6a084266cc34f048d335e1cb839909b132f665e85de99ab03b42f5848299a716bc1194cd189de32ae2d786388ebb0a943a1c213069e0cca337c4ef0305199665d86da8bb70d142d785db0e821d0c33786650dfe1d746554ccf86a2043c1bb4ccd89de18da665c11702f133262b083bc998f1d5c3564cc58b922b8a069c0d3002e0352370c66d0dc11b0633686c08e5f195439785228d7b1d1c35e46bb8ed21aea661c0e7005133062308482997f176c31c8cbd8e8632ee3af875c99730a5465bc359196b0dcc659c19719631b64657c7690d2d1a7e395869e995b0c8417a4cab8c7213042254ca986920df2653c17b017e1a561a9818e8cd719ac34a4ca581560614651c0db0d221d7c33f418d82f604440c6437782f606321bac377062a0dd2650c4e30676060a64fc3590329327614085c90bb9) (ReplayFast.packedGroup 6 0xbe416f88ae9c630fdc6bf4e2f8b02166a716c06f1c1138ae1f983ba9c53018404d8dbe9c4f00d41128b3c9c4b00ec15b81b09c47016c16f81d09c43158c0e04dfb9bf61cda70fc2a506ce0bda70ec4c50945386e1a78ce09c3304f40754e178276355270ac559037d384e26685109c2300f42a88e0f056e1bac33181b09c1f11d41d34e0d83f20fa4705c551167a33dc1d34e098b061564703c1dd03b607043ae81be9c0b15940e04e03808a0ffc0474e018aca06fa6ffc23b037d1bc60ad865b80ba123c32d86f08377010c0dd4dfd95a2151c3a64dfb9a6206c2373c0670dcd37e620c84529bef0114200808e9beb043c6f9c35109f60dda6e1c03d074e06c42358dc29be315bc0f981ce8887015c0f98dc0887b10f426484429b7f15ec02f8cc71b22073a02ec05d1b7d37be1b0837e9bdb0a941664deb843614f26f4c5ff0bfa0efa6f3c47d077d379629685b89bc715f46cc4de184a6087414c4dd186d20cca2bbc577091a37426efc6551941368e02d8da29b4336843714ddd89e212026edc5450b29376639a8d6c9baf33ec39b86ac9bab150c2ca4dd38a9a0e9a097c12f079537463788d290979373e032808e9b9b13ec0c54dcb8902134c21d4dc980ca1d7a6c1c47d199135c603383d28eaf019c3ab4d47882a028267cc5530b35334e3288094994b192c28b476989ea062a3afc2650b12076a3acc58f07ad1d5e2c083d68e8f015c6a3473387ce360a003c1fd000d1cae1a18ca4874b0e2c1d240cb80ae032a394c05f19f11c861a28d708e3f0d14669471b8726372a38cc03f01151c5e030808a8a37016c28d471580be1d6202ac19b00a9047e27b811e835b066c0d641b3833606ca0d8c19b03610e861c583a087530e2c1d443cb871a0f2a0e7c19d039d1b8e1f48dc881cb1b8c07246a18dc61a82341c6e30d051bf639587288daf1cac37e46618dae198233cc6d70cf11976390865c8e231c8438840998e8e026237dc7470df51a063a386808cf71d7c33d46538ebe194a37cc75f0df11a163b486848d8b1da4362400b8eae002a291c7330a45130e38f84c28da31c6426146cf8e36130a342c715098519ee38b84c2863b1b4418e46538d9e0c72072c68501c9026633d80988017194c005465d8cba002a330c661001536960bd8da49b27017c6c94d7f872a35fa6b4c1a11ad106be2a581ae95a307f456840d586c6035234ac17b0d2903ae0be80ea83b7068c0ed41d9834607620c4c17b0311062e0bd818a832305ec0c841c38342070a0e0c1a1038106f60d081bc837f06840df43b987260ee21dfc393077d0f5e1ca83d6855f069c15741bb834206ea666c34719990eee1c983ba876f0e4c1db42f180de0bc26dbc58b1b6d367e0358d9e83bf01cc0ef4d35872634d225fc46b097d372e21783ba99df0cb419482f48e3b00a429881da84a30fa4677424b84960c8c12846d389860c74369871c9b0b0fa46c24dc9807636126e3c0671b8b161c68d44358aba10d23aec3670eb91b4e39586d29b870ac409246b38dae1aca6d1c1f11b45347e263849e874b00dc05783a49a33140403b4cef80761ab46778d848d17347c2ca42f183460bc468c41398d1604e26c2c38b0a8a36126dfc38d1b7d340e0398d02874f0e2c1d341d1833a07426d1c19d0ade368a6e0c02f02ca02126dfc48f079536260ce8d889b7b167c2dc473d8e7a19e26ddcd43010936e62c083db1a3536de1ca8071093a0f5a6dac4f7090536ce2c083d5872a019c1ea4db18afa166a6d7c54d08f217d2065c1ef05c2032c6a94dad869e0b5267cc48f19f1369e29a85ce99f30e340f7857b1b4e1d6616f8d9289770e2c0b384ba8ea30e2c25d46e7872a16041fd83d48c13068c67c451d8c360be2048c16d01211226020808a890b12142638488897711d401d84bb0e1a1c443ac87210dce1d441d3851d0c1136ae1a582468d171a2c36b87129b53186c25243bd87260ef26d3c6f30795369627c818a8a3f149c2e7451b8a3e146c6d1c2df03a110d61c9804b0869354e0ce8d529b431b9c23a87590e1a12fa6cfc26300113636298853300511bce6c686f2886b10dc1dd442b886a10ac26c4d9d828605da6cdc60b0a791cc61f9859a8dd31d64398852283bb068c0ee465f8cbe1ba26a9c5791aa536662cf85ce9b2f195434c4d9584360cca6a1cd430dcd364e0ce857b03a1364612980d68aef0e342bb848d0795363e13380d2847f1cec2ca4239847e08e41994d8d8e421ac26c5c5410b29362612a81ce894f0e2c2a68473074d129625284cd094d34460398d109b0f11842514d8588ea0e9a664c3931991360e6b680590e7619de04282fb8e4219da17cc2f9064e0bea568c19b15a13606008800d0291351e0ce81ef039e351c04243d1872a0f426bfc06d07a90b5e309861502990b4e16b832105a535f62788d7b89fa144267cc07319f135e608884f9090535de19e834511a505460a88b0d02ca2e820a8c16302d22c520a6c15100320532344c6150d1135d60d08049037535ce18682ff061220722e1c0e7024116fe2e185270b7d35c627580af0d1a16cc1198d6f8ec61ae63a386b89adb15b42ca4d6b8416096a6b4c5650385176e14685da9acf026c0604d6586ce0bca6b1c0e702951cf636b873c835f066c01a822b035d358608e82d09abf026c0664d5d813603123aac6510a2d)) (q (ReplayFast.packedGroup 6 0x1e8e4c68991132a0c94265832f09aa267416a84870f45266e06c898e93331aa417d8e62932726c473289f49317288c1f28a2a8f5f16b444947a582fe39923d1c479057a23623bcc77900a201144bb477992fe010c4f5471d8ba6277a12ac325066209344c387a5064a0cc4126817d065605fc4c9898b13de1ebc12a826d034600a438e87790ba6266a3bcc41f14411c764f7817b0ef202b44cc425593de05f40bf87a3137228d412a89fb03461c724dcc7a302fe035c0be817f1416068c0148393137128861c985d3144127be4f78ef31331262e4c987a5064a0cc412684d702fa0cac265817f08820e4c01481a304da282450587a3131627be112822913dd282e26b84d1099613544d48255137528260bf80d693271e941928331049a135c0be832b099605fc505899315c611041c98029034609b406b89aa8f4b0c94198824d09ae05f4265817f0f4a282c4c98a2d13ce08ac571843f08820e4c01481a313e214cc295879103ce38dc5044ae393ce08ac0be817f0f5e107c5028a01072600a40d1852b13e20eec1ff897b03ca1e42516c325066209344c3c17d02fe28b23d2c987064a0cc4126817d02fe1e941138229145a2642519c33106562b8a516c1bf034214a401447a5864a0cc412689870f4a132c26b84410b5a1eba513c33b0f630d641b847af82fa05fc3d787b1005126e63d889af083e262a3d2c325066209343d2817d02fe0e4c69f802913721e4450f8401144e07840fb8978944f27940f58976943f287c0fc81ed13c9287e4f681e113f126e61928331049a05fc0be839300521e9450f89b90a6614ac0fc81e10b3627e250fc17f02fa34fc4e549b982fe05f41c987910051261e1928331049a1e940be817f133227ec4c38029034227bc11281e10f21261e1928331049a1e944fd899902fe0e4c1ca8a1f144e00dc2bd805f137227bc112855103c22cf44c386a2937314a40df4987998e073c6c889b88f4b05f40bf81a3005214a43d28999130e06fc4f749878a5216241128a2d1dee28cc77c81f70b36100c4c34ef9844a1e4a77bc1f90f251e9626584d7072611043d284cb09ae0e4c22082270b5a1ec23d2c52907261e9411487b1083e06fc4f54ef58bae28723d2c1bf13211e8e0be817f0f4a1e8c0144ef3844e2642778c17f019e262a703c12d0325163e2c780731c0d02c605881848b43168426c4eef89c61b0a0e1c2cb038510e61c9839708713bb62718ee11dd71c0c2834ee9832e1a5c2844ee78d061cb2772c0bb03213b8e26984cf094508d634b8504846308d418b82309dc30d0c05581849dbf115c21e4edd89ea144a76dc64b0c8d3b6608782d28a6b156c2dd85350c01070e2b181c29daf0dac139c6130a021912137c273065209ba76ac1111b493ade1a88eb69da711743424ebb8c3a3aea768c11109013b3e27f864b1d9b0dac3234ecb86ca193c3b04ec98b1a0762763c20b04f21c82762c363069a3b0e32883809d8309dc6694ebf89ea3af63278eb88ec30d241c0447b88f61d8275dc14305ed3ae627f85129d6f043c0c44e718abe06fa12dc25b1ce2112a747c0ed1d1d3ad62758638837b157c0de46bf8c2a191234fc69f0d7d3ace2788e6e9d630d341c0470789fe192c289468d89d61a32212c40f0849145627e851488f71c1c23d4d6583a63592757c3410be618da756c5a7049d3aae15282d09d53133c21f4ea78cca18e2752c5ad0c693a8e269843e8843103c2104ea1822e120a74fc5ad08410afe1a082bf0c6d3a76363869a9d3715841dd4e998b12076274bc4ff0a2103ae23280ea982b079460a4e9586ca19346804e938e8a177273bc34b052e39da748c46109413a3e2f582d09d1b103c2254e8b80d600a2744c6511d0f114c28b4af781a62bda742c64d07053a0e0388d169d030d841be458b8b160f42361c0f303050afe36182be9cff0cb41244e7d88c211fa73dc329049139e608e83769cef0d8c1c14e758ca239ca737c4fd0a25108e73784229ce713c42894e718d821c12737c6fb0d251b5e36b87649cdb0d846544ac78b662b1a735c669089139a62ac81bc9c4f0d841c04d638d021a723abc05707ca15ec04286ed07951cc62a88e26882305b46b1431d82ce11d401d8cf3074d0b962ac8043037d0b8e1fd87568447155c398421f9c720ae43874133807a38e467b84a68133066c1c686730ce234c46638b7f167a364c1e58223043e0b941718133063a0f642088098998701a46614e678af6073a732c26901ad398e00080849b8313fc3224dbb806605a46dd84a69a8700bc6e08d431b09374e23c8dd29cc3122c0a94e5f8cd21b3a1d1c06b0745397617d873b1cb715bc2ca46ad8ade1ab26d3c52f1b4d0de61bc83329c9315947244e598d4a06c26e1c5511b85381e2b280511c0d395e0ed875d03b93956026856305960702729c04b077139462a38e269c9f159402883be9c9b00cc0424e4b84c60a62724c0510779391e1318d5e847f0bec11f471b87e21c6a720c5451c8135762a88cf1167a106410e8d5c9c8b155c1fe871a9c8701447044d83809e360a38dc04b0e3539061d38cf109ca117421286fb0d9d38ae2ab8e2a9b1315d46c44e3f80e634f271cc2b91c7138f60388d2c9c7715446784e318b0238c271cc54f036138de1fe859a8827104c2d24e35854a0bda387c70f0621382e23a8e0a9c67) (ReplayFast.packedGroup 6 0x1cc4b84973872a098c024804700e61e944d089b303ee27740bd8431018e08744b949779a86281a4b9c9a71c1626d24b8c99d0cc7135c26884cb09aa33b44dd415784ea27aa0a5c77512e6052c015803312e227720a5c1f713ba05ec0bf814b018636640608157043a0914375866316c5055e20c8978829727740fb800d008e055c4bb8419029633ec4bcc7791045055e0248047001a07dc10e814b1a6201544e5414b92f205f433986ef010a05544ea856d0796122c676814b1342055c4d1497982fe016402b899292ef05ec06346638cc601524b9c77513ba25cc5018a0d00b225e4015897692f3366450249778ada028c0fb89dd02f6012c0248a0113ce281421880c7043a015435186a916fe03f41e584451c8125ce4ee84d709a2132c26a85d5137628bc6cc800d19d925c64118d5892df09145b14823886210dc50c47938b3e10b42dc47798a8a33c23a8c3f1047912ee50d8a1c88fb1c2c31c423d885a34d20fbc9dd047a11f40fb827512ea095425d806b135a08044d544bb897626444f844bb83d607bc4ff427580921d420fbc47d03ee25ec4bb847d03ea25f20fbc1f713ea279a0fbc1fb03ee27fa11ec9dd130a12ec11e847d13c908f63bc85c5097608f441d800d06620cac67682748ef312ec23e877913ca167c2a989ec8ef312ec3bc89fd03de285225dc4bb0f26135c06b84cb09a213544dd47938b061d7c132801d00de1e4c0ec44bb904628c41ed80d712de20ec11e804d0092260400689f3167e271c1fb8621135a26f44da89b1135e26842b8848d097525be06b89a70ef2035c0fd89ac90471de42c182d903ba003441d80d7135a07ec4d347798ef211f406b896e8ef311f44c1832b09960cbc26a897912fe25cc4e4897102b625f44f282f302ea078c16f883b13021de424084751045272623e89c892ff11f44bf89c993ca2626026883a92ff11f44bf89e51303014441d497f88fa25c44c1897f130227244f2883b001a18844be897902fa0cac19782f51312054c1708579091612ea4e4c47d064a0cbc4f282d1047a39a24c0c47d13060f6c1ee8d3f130126164ee847d144626144e48a12930b25f44ef8984944711f44f4823d1c9626dc4ba49f9883216fa4f4c9e9130a25e40f8897c936f26dc10389ac93e708f42df49e593ca25dc4bc81e312f9197e32f8dae93db08f42dd49e993da27e24f2c9e903f607bc4f249e993e607944f44a13942607fc4f449c9840e27224fcca1303e627ca4f6c20703de27e24efc1fd040e25da4e4c98503f627b24dfc14302e5261e0b6808a8ea3157c12281be88fb261c717847d00c605f451681a305e2160c6e48a2313c2077467c89df13a615c416c83db07f636344ec89d50296104424681550ea226fa23ece2f130e11f44e48a2d9bb627324e4cd91008205f4192817b0656132c19784d5034601942c18a2303ba0bdc31082cf08fe049a23ece2f1392376c4e681a300ca160c5118cf907f605cc23e49879bb6273403289cf04aa261c5164ddb93a207a40f18dda9c5f27444ed81fd0406376e4e58d91139d36662188d58930f09144c34d91808620ea6c6c4d109aa0fec24f4d85890218026a5c4d10996144269fc5531c5d11f626884d502521284265848113aa11f44ec45858b0a173a23ec9bf08fa274a41dc23d1ce111f6247847502b620ea165c47d059532a60b2873295c70cc4192817b02fe030c0638049049109d613a8298946b00fc047426382fa05fc0d180730051035e131817f00d6035a50fc4ef068e18e24ccccb106e100160398004932308044f9496d8b0e36623c9c59f06560cbc2a98d4b0c1e0bda394c3e50e511dd612a89cf131e03644d2806112e9095612a899913ae0eec3ba4731807a154451a87308777157402283ff07751dd657189cf06620c943ba81a10346091c50f87910f260894778479382f61dcc0d080ab13211dd64cc8775008200ac65489cf0f26263c4e989bf13361aa407e8d8513b11e4e02189ca8eeb32a44e7817d02fe00a43ba820313a11dd629487750f2607023cdc96d13a51e4e4e7832b052a1e6a3bac17b0eea0cc419282470f2602ac4c74ca993b62b8e4eb899904aa134419585530806166c2be857f0c9128d667b8cf0930f010c4c34a318b0633e2516c9cb03ea2742512c04102e5288e0be817f0726011401449fb86620cac4fd479b99521e6a3c9c17d02fe1e443c98028944333b413542238b02088a50dc3eb1461285e1b88a098cae141a4fdc26d141127d60fb820113d127be13881da938f0c941978e69130e013416841c3809a070a4ccc99912e9270e4e183e107d628924e1ca1707ca286a4dcc3ef07da286a4cfc2fb0e76376a4cec5d5139d266e0fc8e509333273c06c8ef08b87013c2e142cb8596049a4cbc55d077710b41dd498d80b207ec4c6499583de26360b4808491fb05f40bf8d8c8b8314b42e048f5933206ba3d1c3eb140d095612a89ce8e3b3474678425593ba09541928331049a135c26584d50e3a266c3d1898d008a0104220848111ea23f450c84031de923f6114841f11fa265c67689a091eb135426580450082120426b84410f4608a44ca841f11fa265c4e388f51b8a270a4cbc47513b1265602289d291eb135c265839b07ba110447a498d933625d24b6c9d507be276a3d1c96d008a010c02089ef0bae265c3d18625133d))) (q (q (ReplayFast.packedGroup 6 0xa22cec69106e515de27585b313f515c622e89788a3f13dc66b43ad995e2b22196c5250a3d0c8e4ef8901140a25aa163c407075a10220eac32d06460b3a0dfc5eb0bfe18d2003c3db05b20a9417b82f500de068c0ea8d05053e001c15481bf0b3218b20dfca290a7a0c8c2ce8271019e2e545c98b971712003c2b885e1071a06fc3038b5b0e9e066c2a786e8800f17f42fc862514520b1c1648b0b171e2e345c28b93172e2d6c5c48167000e15da2f4c4e70c710aa615485e88c6b18d431b85af09ce241232fc65f13552f3e16782d1009a06fa59fc6131a312b3e19e8cb694670d3c3a18ce3055214f2518c34509de27546748638945f13ec0c84a2d851e0a2444c496b92d61a344824a2b84da28841384a2999c637ac19948d184fe0a244684a2386b2065a510c06b03b927160e3827b16dd1c6e38d853d0046034216ac9c505a9085e1998ce3042e14f250ec0d315a5286e4cc8aca943316b45ef4a15852622ea509c68101b9075e52a8b6f00ca075a508c5ad178d28362e28648875b0eb422a4a0b88aa2f3a503c5af172128162738caa940704740c84a01867a277a4ffc5cd0a7927f603f80dc8d5709fc35549fb815e10924e0c5b3138127de318862b0b3210ca4facccd01da17ac24249f3926e27c619e8cb88827172c20949ef8dc20dca4f6c0491bfd26a61a889a893cf04dc0ca49e58b5a32f44efc5ad1d69276e08b848493ab13bc77049c999a213bc6748ee08c1f14f430781d505e9271e2d78bde938b0cb412749c386b20dca30cc24b049e084c14e460f8c1e186429e49c1815e08ca218c57b086112ee1f584ba932b015c4ca498d87ca263247ac03511e926f601e8e0c93770fa46d0499d8bfe26724dcc3691d7526d62308ed08d870cfc36146ad805a398a221c1f10d5908461f78442807700ec707419f833e0842058c343016120ce1a38832936701ac72349b1807a38ea4d7c05f1ccd26b62738eae935700ec6e9441180c610424d4c4f91cf106361a6818c8afb15842be4263872a098a4d3c0511c011d660398758934701446b444ed89be141a058c4ed0161268669a8435048d046e08d8190933b0a946b04997868e13bc32a8cbb03063a3c666499389ce03d41a38182932313fc1b4864486df0ce4144836e904713b4411498b8256327a4c2c61505ed260e271850492ff065c4becd6301b925ee09681948e570a3439549718a0e25c43914979881e13942614977898a13344bac5ff1d4125ce136827101363a2a4b7c34f1cfe0b3a419c4ef030918fe1b2836b123a25bc4ac8ac90d32195431f84db09ea13cc419463f86ca0dac069891d12e618fc662497386ca25bc75c895892e332bc0cb496f86d623f628180d308ae2b6a419c87912a60d1c411c0ad03091e8e2fc853c886718446cd4429885210cc26c479b9a4a064a379c0310a8e1cca33bc0571be1167e67d8d311b8515f60278de6886f00f42a883a6829f018c073816d029d10c602e86f31c450cae1d5840a83ef087402a402b805607dc4ba425593a627641ee89d483ef10c412a867713ba167c19583db1ab210dc0bf817b0182087420c8d9903ee28640a58b6288630cac1ed867713ba01843ba84311ab2167c21b8823159d0cae3ba867713ba36642cf84350f4623f4033806500c22b3c411879b0afa0caa411c17f02f6030410e8d59083207dc0a58a188f4719dc3d1808e829715440a547a38cee35644ee817f02f603042da8d9900ca01843d147a582a605ca3d1ca33065519de006803f04a9167e0bd817f048a03020a5c03d0ced032601e8551167900ae4ee802b0192167c0a589c302ae262a2cfc0c907b6277469f814a819300ac4ee80c9086336643ba40c9886203244ea4431886233b44d9443180da26ca064c775086200c44e589dd005610c4019817b02fe091441180c8886300ac4ee87751b3210c43ba832b136601ac6ab432b86620cac13680d3136510c63ba89dd0296154c2cf85b90b7610c41228b6313ba10c42be859f0b9e094c3d1826913651e8e4ee8431083201640fb89f71046399c66f8e3a8e3700746a7467799e233dc59e415787fa265a015c00d04aa012c0158a010f46003412a80470056270402489e7009628040fb89ff1c22281a015c00d02960cc4195802b0b06055c38d89ee82c7198c0b186770d511c6e0068d5704a9055e0a5800d04aa1e944ee402b8056003412a89dd0296154c38d800d13f626a2015c157001a0954025814b03ee27740e28057138620cc4fd8a0b005619c46638d89039e15ec514402b801a0954023802b010a26840b289b49067003412a87a58aa61c6e2cf85b9017a16ea0abc14b001a34bc0ab44bb82ca20ca0abc157001a09540248047009607dc25d46638aa2389225dca19138a2d8c5088e111455055e0068db9029727743ba814b07b610d44dc814b0eea27741ed84350975052e4ed877513ba05ec0bf814b0cc600ac01980311046055c064871b12dd198e0a5877512e225cc331897712e60e5413187a5009626ba331c775029625c44b989dd0cc61c6c51785d51409198e3318a008e37157438d497393ba208c0068d5892e3052c3ba89dd12e200340368d99136525c64b8814b12e625de4ee8331065628844b6497392e21dd40fb866313e2281402b8973008e25dc4e049739b322772331c5d50cc525c60a5877512e6) (ReplayFast.packedGroup 6 0x17e43074ad388c213dc1d5847e85d70bac4824a1d995e24161ae819684e309c413588d18b120772408c4f71a711f9e38c803f002e03023a7c81100fe226235fc4fb06a2241235bc46909b10a6e19c837282d7071435b829b0d7e0a0c50e407b8d3601ec0b546bf8d6e27c449246b78c9a1ada346c7e70fd200a208ec5ff09f20472118c68d1ade08c235bc1c515a61d3c14d8a1c8d070da435f4563859a158c16846538d06037a0d4c6b70352194a3a7c8d10e9e249208ec11d19812b4e04a81c5053116ce167855f179d08c605785b304611d3e13f827911e50a863a78232845b01a40a441a9854206a41164a5386ca294a539c36514e319343b0467d8cca0dca1d6c3ad0cfa036a517ca2f11d1299e5398a6703fa29d2534c0ab0d261ae411840f589d203d250ac295142926ae4d58bf3182a29fa4d5c9ab03e607fc5f340f581ea060a515c1e716e127de09f8d64938339ec1bf49ab94d2079c538497d869e06d46a147d7994e257a0e2c1c506d61f5a3edc34710451f5e4f881c506ca24941b489aa88cf0d1c33742a988ce18342fc82a8838b25f456989f113ee1f5c3ed81c51382074c57149c193ee27c40e28ad30fb625141ae89c10b8a09a40cb86990d3a1954334844b081e257c6538881068e19bc4d280ed0c2228ca4e0c9f1038a27dc569897d042609c4035894506ba0d3c0cb86991aae27046708247110228ac0db8ca71bc925f64f889f7038a22ec56982650562341459f896512fa1d74268861500ed25f64a2835d04ee04dc4be819499d70d744bf4ad393e227dc3ed81c50426370c675826b0b8a2b4c03489c5128a0d740cb86990d3a1954334844b081e257c653888119da20cc51980a30ee9370e4f889f7117609dc1588d99128a0d740cb869d0d020374682c08300fe2564003883099db003400b834f036e092412385b701852b4e109834f019e33b46ab8023048e06dc51949c1868e27024fbc0d50389271615282f28d6b0d3c08c80b90311076e0458719008206220ebc5a713ed07164f88dc30d6a0d3c1be89250fb622ec13d8b85139e0714152833303ae0bdc2c681db00d62b4a0ebcb85038a0a9403781db0b062e3c0fe820716b629540da8e171a0907160e281d903ae160c1038b8e8d6b0d3c1be8925069e0df43ed88bb04f627145c289cf16de25140f782a505e629540318d0502761ad26e1c29d069e294a6c0cd8100c6022a529c64d0701294652881fb03de2d62528ca5303c629426dccdb903e207bc5304db996f6081c5294daf85820cca362c6c50d1d34161a780631a0a022a6d0c0ed02e92fc660f8a7703f62fc26cdc1fd16b134160da8d04935726ac4a24d99854a185417a4d8d86ca0e02571c75d01ae05fc01587750052169c05e8ae28d6b0d3c19986b5022635526c4ce991d92190a6b4c27104d616246b1c06503b935861ed859494670dac5194d5988ee18da6a7c473189d350e05c82469a7f04ac1744a0389f2280a68cc355060a0dc2682c0410599209e413830f060a22c2413c8270606200266fc26505e9331619e8636997b18743244cb781a62b9a65ac5ff022e0b4a519c5cd0b9628ca655cd9710452a9e0558aa6972b163413641a983520b3a5c9c4c7094128c61aa8cb4945f272443b4a2382820f3c2524a05898e134c22049fb995e288a4fbc0a30c7227a66748832938332ec32a84ef106618e405185a71c3526de2628ea88f47136c6674747869e06dc2fe82ce8e43018404746e9817e28ba0b7c07502dd1b5e2ce866e8d6b0d3c19982cd036a3552308c1b70bfa0b4a175c6b50d390b1e37488e8858705e40b98063011d01f62308d78800f27c44f9807d11e60b0c4f889f305d601f4479828d0b5e0b1c49282a513720da43ed86150d1201dc26684d1000d0bae03e88f305d60b0e2e285af068a0a3451885bd05850bae4a286d700fa23cc2d7834505d601dc1ae8977032e258c34c831b89ce32ec31c42eb928a1b5c1b5807d11e616bc146860306ba2cfc4b28137032a1a6434d86110d8e082418d82eb038a0a7c13646d780fa23cc14685af124a0b1e10582c68c230d1432a86b713aa08cc4e088810146257c1a8810f145d0b1e5188721058722046fa895e80fb01f4152836905861d74268861500ee0bd413489a485870a941b4892505060d7c0cb869d0d7a185417a81c50b92097203ec94506ba27dc03e85c50b9a172c16188bb032e1a74334844d07821d143eb87db052625fc03a82c70b221772163c62d058e1e8a161c5cb0fae1f6c31d86d680fb27dc1b5894506ba1f6c1ed807d00ee133c2688977032e258c34c869d09ce32ec3408745142a1d0c109834f01b6028c308862d0bd60b0c75686328c23084c2c885990b2e177c51985a70b4901f60aa807c81af05f4153874280fb25141ae81970d361b1c301836b04a622ec149897f00fa035c76684d10a021d0c4b282a1026e1d1a06bc0751176180c109836b04a625141ae8b3f0c4618444b28a2b026e1d1c1508743136e035c4f4474785d60ba40e6874693ef25144d58924920313bc1a389010305095e12b831b05d526ae141835d0b922b2434e86bd04ba071c45d46d78dae10ca4b5c5990bfa18b236bc5fd13ed15de34686d70aed241608c8ee4920333a4666474f8d721a4a374c9d510ed08de11b82ce8d2317ac31b463580de076a303c1070232)) (q (ReplayFast.packedGroup 6 0x36146cb8761073a229c46185f3193616bc449834b06ca3b0a1cecd850ec20e7445485ad18c2304415c8c9a9b2f286445e439d873a16b463b4761803e1d826c6c4f11cf93616278847f099a144a604cc0907ba300a6aec12b06ba2792660c4f11981337e2338d9703290a6e19e828b0b5e3a9c14d447b935a17cc23d4cc5867e060a004c06b0011263627c8ed08de707fc37944138062263210dc21b082526761a8899c86630cfc7774325866200ac2d383250499026602f809892e700f46ae426d84da25ca23ec4e108f932de1a1818498db050c6d44a6d820629b24bdc35912f52bce392850687af01c41eb40c1802e00340604a0b9416141a552ca3901b22a82520caf31482036455248c985e2127a1dcc2d5117e12a446042d5896212b446440c585aa0ee200fc327063e0b3a008c01f002203125f4c1a117d1306e1a48d5094070d445014c15883e1f725fec3ed18d92fb605e82d50879181e303837697d306941244ba58b4e00aa536c46914d92e665cc882d095e25825ccc4b3095220ba16ac05105a92ab64838b8a950f19b40c94a6d854e38622e0c5250b8129ae11a819286470c8c5ae4217869e085a533cc7b191a0f9c54a4a2b8aba0eda50ac043011d282e34b819493cb08d40ca49c5854a37424dac9b513ca27140f381ff14cd27964da820703e2299a4e2ca6b03e62fa24dac9b5138a078c0fd8a66938b306c0f28a86936b2ff45f681ef14d90b561a7804b009e0b52483caad01b22972142c06900d6271213fc27f050919963328374850b0a1413d8279111d0a164668285113519f62f5833d0cfa3312446c35912e117de37e850884ff0a2413f828f1119156e00c800d024d0e062fb855a855b0ab41c048dd866e32e209fc13f03a60be21c0c383070122660958acc855b282c156484d822206423f3c35d11311d3e19e89e48e3713e44da41638066058a2aac4f9031d0e0e156834d1b190336066871a858f02e40868188855b0b1c50a82ad17310b1e15682c706ca0e0a17ac00f001a033a045c04301150ab642687e7053a0dac00388dd0c86099413385cb0b9a1d3c32284c5099a09cc00382f505f2069c1568555120e2b546dc85590a7a00540e0490794a22b522aac063082218bc3158df70aaa361246ec84d0fce001c30a874f8e9e2ea23f3c2c7052e32da38fc35d05fe0a8c3f342c7858e0e0614f8c14858f001c4268293058e237443689d501561a3c3498caf0d721c7c18c8196858f2e9404a836507020c844268299052609cc4838cdf109a0a641498ad51b1e28ac32182c70c060a8c6f2c35d0fcd2e964268293000e0d941c08095174a0c8414c8cdf85fe0b1c344861519bd2e962d781ab174a06f45ae4ddb835622ea0c5c4fb021a062a374c3530dd1046e27c83530172046a69fc12b1695348e6918e8c831702ec0c54a0b994e282a44cc69b0d8e0a8c1808d3e909b226445d884d067632e2655ccab032d273e04f8d6e8d5724dc1af86aa8cdf273c3374d6f89ee11046b7843e819b008400d80cc9ba7184c6c34dc38c2a19226b7c3ab08ad35961a58d4285d30c0417448999d2a22626a1c64d1c4d34e630e8d8691d30d1c4744d058bce11a415749bd88ea26f215fc5f309ce03dc15f46ab99661aaa538c66f199a03b45384cef8682277a673c4e919d226b217bc2ab05ed0e0e1a58382982b30545cc4cbd86d232f2553c32105ed1ce61b486150e7129c62f58cc093cf0d1c4f3466181de03e433048999a0a2262534c1d304d528be2ac81c084bf097c6774a2b8c2a1a2413482f484bb010c0e0425984ba0c6412c49ff8ab2092a4f3c655197619bc15d8ccc8bf717ec2fb8220939f0af466644e9867e13a407d818292a30d541b8483d868e13bc32a8cbb107924be020812091d31f6c67489de90ef0d744f3483d9066339c31c42c7800e24bc43b88e9058e16bc0d58a688feb014470247e7826e0ba474e81948e9f1d3c497830912891d3e17f8303126d17a600880190115156e2fd853c86df0fe4250432394562e8a18dc399072611fa175c049008e0b32119c455155908be19c822e8443172c4ff4209867208ca0e2c00d024506fe00b800d018906a601f8dce82d713dc22084d3090d001e0038a7102d606a40e28c1506ce0a9414f8d9903a608244e7816b038a0d440ed8d950ab629540df8b9084132b3c4798831041222ea003ca71038a3054158800708ae0a7c5c5420980fe30545c28a55061e1f9c5538880837f16bc3a741a9838a29c460a81a911d225141a283590b5e28bc1b989a90db60c6c4a841a986de26a41a8817b0fea0d140e28a71182a0bac0b5836b06ba34e41b986d90db632bc65d81bf064613ec0c78377014606a41048333058217a45ae82210c72139c565883c8bd30d1418285af0bd220f269cc34512c616bc2738639143a1d6a1b7c7f514e20bac1b747f594e207144f888f286df0d744828699195e195436c89d50fea2204182836e85d729c40e282b113e2001c4798945182a16bc17588811bea16fc22c8bc685d702ac1754a7182d60dac5384827904e251441883071175037e051817900ea037a2d9c067011d156e2ad85b29a0b27244264ced8ab215541694c15945a06e60dc88f297e711845f3c3ab1a112f3e2bb895e8ab7156c2dd41b9850a22ea08cc11903720b4a136c1a5034609b2571c2a50bfa) (q (ReplayFast.packedGroup 6 0x155c2ac853f0c42188c6048bb707ba00f462b8c8b1c7211cc35485ad06fd07562fa85211c45061e2bf81b30b320f5206dc1b3030e036c3118c8281b7188c62e86230c423264311855901b6066c0d9857f0c4216642ab8c7503aa1a8c66386a70d9a0774606803d01260a740aa8253043e26bc16c8d631855077664c8c5d181a312c15c803d0126055410f831305b20a046b189af1855075631186210ab2154c2ab819b18ea07540ee8c0b18b6324c01e8e3883bb303401e80c9044e30ec71c8c4883ab188c2ac855701b6066c63a829f043a032460641b38aae188c0d98c750c4606cc54c86230b32007c0d98c5d03361564310803307c230344618c99043e0b6447c41b38336007c2ab85530ab2166429f86210c4606cc54e83eb18ed06ce0d983e507d6313c0b48c6b18f2300c6db8031169e087c16c82df0c1230820d9c5af0b5a29bc54f8a8f08e6032401e88a68337007c2ab85590b3215fc31181d50336149c44a83eb07ba0e84537861b03c62fc4549807303b9066e31186210aa6155c1278c75071607542ac853f0afe303464c8c95033607d40f1803d057216b42d485af189630ac0d98dc91ac61a8c3548c970c3603f417183a9190617b42b9872e849f07542ab85590c46093c60181f503c630f46108d9f1601093e12785af0b5a075400f85570ab214fc310857f0c460f7446282ff0c36358c1c183851c622ba217fc3dd0a7e0b8c46388091915093e00f85570aa615642bf862318ee22f41ee806503ba322430d82e283ab007c2ab862318ba313c1f58a89003e188c62e8557189e0f742cc857f117d073615c8a8083530af459841878b3236ca0a5c03d0365007e06d85570aa615642cc853f0c42188c2c8801f030e18540a588a50d260c0c495414b8c2a188c31085990ab2154c2ab80db0b22007c0c381a9115e0bf46278c61180216b42d7814a83531854311857f0c4216642ac85530aae036c2c8801f030e14fc1848c4f18c63184600838b0bde16b42d4819b13621b9439781d5183e07340d4848b129107565108af8835307942bd8a8905c6315a0c3c615116624c4301893d05fe0a8c62e8c6111ee16b44aa895309ee11fc2308de512ad007e29f801f064224f445982d301da07541588693060e20a476c8cb510f225542778347035216bc475896f069e09dc12780a31946061a190c8b30c360a944ab8747059e23ac19085af192a322445e848f05e22d5a00fc2b10a7e007c34986d70e3a0c3c30a881e8e3b185445746d786060c143fe4693989e318460085ad0b5e00f438e401f91220b4c076801f1db232d43498355108a0cf436b4845908a221418188f718b91a4e34988fb12ce16bc51a885510e20a943a34a3589c23bac65049498c2a184c4a4496789c20cf431c81a90eca22143358ca091f7252c4b382a503521d1c2d788fa912309dc145829112de2242349c61509fe21c432385c508ce3a4c34949c189e639ba47ccc831b6e18245aa82df185523de6a78c62918f155c2ac8c0d180630241f582e314dd22fe1ea8c5686430c7c1908db70eb20bca454c4f108fd1d8622b8c588a4f270454743a1874229bc0f18a8887432fc4547875907ba2a4a1cec4d3099211fa16ac4cd0a1d06a63b08c9a8183030451a40db8c4615642a982d501b622a454e88bf035222f21c2c03d03c60e1461886a908e60dfe07e83a881b7188c2bf8527117e188429f85990ab2154c2ab82d5073a0e84463837f01b50e160d981e3057230c21c1cc091852078c62b40db8c4616642bf86210a7e15642a9855705aa0e7445f85270742231c1c282770706138428387270d023b7c05180da918f16bc1dc838309c2231c30988f9095223dc0c68edf10aa028c1a38eeb0309231e2d78383083212b425888c71822184c4814c11890a063408a8edf0182023a512c4f708fd0e8620c8093144a0e84463c5af01062a3c5378a89153e202601e84730572231a1d0c0930b5e0e844044a258b5e10641bf84571189270660181fb189d22fe1ce85570ab2166429f86210c46270445f43a180fe2a3c5378a89153e00f423983a1061a34724e0c5af0b5a3a1c22c88c596c631c464888c5007a11cc463cd1d075123165b18c910572316245fc6230aa62f7a45ecc611822078c61748a9982207ec630439d85aa15642cc8623073a024c44acc5d112a30320d4c5570aa616640d4843d0772115a1cec2d50c46156462e8c0d03c630ac1ce889583f62a621cec59905e228946e742d58aae154c2ac85990c42188c1ce83b905a9071600c81c4877313cc3834385869627021bfc34b06ca0e1c1bf82970b9d0b562c886230c4216642ac85530aae0e7429f88bd07060b54235861307710b561b688a90b5e0e0c44a834b1382138413b8edf014602fc16a84f7090a11fc07684cd08c20e1425688450a0e0d1c3818186870b212c1a381870d261d142ee85c507090b5645f861305a922564488895095a13dc73e8896917b106463a8c99117a31d42f98c5d181a10641b6803d03621a9c35486cd01fa26c418981551186024c54c48c387c205746418db716a922f66068c9918ba00f471c88a799ee0ea21cec39d114e16b464a85ad06da22a664d8c61182231dc15c803d02660f7471c8c890d4e36dc3668b5702c20c4a453c8bd118e229c25686131189229e22c8c8e8ec332542398c76873b) (ReplayFast.packedGroup 6 0x14f2014c015005108fe2b780570a8e07ec018870b03a208fc04283011bf6396a11fc547047d1c2e2b7854703f61a2a36fc5010c26190236ac04d1c111aee073816d0082167a346c04712e519662c18d62864b0c2c15e42eb852a1962142c01506ce084c152875d01ae05fc19282eb00520a1453441b38afe06cc2cd46619732258c4b284ab1061197e6ef872486e30cdc18583708c8713fc320416383f6058a013c29313f90076095824e802b005400e802688f70d9432140f789ce117407b847a87270c544ef42bd92f632c43d842bb825a2d2a011c4e11ab9007631e8503003a115415d864d06260af41c9401d8046007432bc0cf15b518f614a85dc8bcb138c19d83208bbb138419e83208a970d943268eb0846b12bc11a897a8a6f12bc09689e48a63195c1b8452986d218545538dee84ab17fc4ed4027804e1edc29485370b7616bc00e8023019e2b82013c0270f1e14dc2948ca70b72095422a8bc68a4f0d24755451f854a0da44c2450b87c22982243c33d1a3111e67468cfd0d1d11de2708d2088e31c9465d89ac888b1c2c4d6443b8dbe1bf421cc4e10a0d10c614789c288470da46cc441f941225421e4c4d10a250e6614b8cf4872f02bc55842bb803a008c15d439589fa12821c9c0270f050e262a58430844f089c064431b8a02136212ac5ad0fd1093e1ae8a0a802b009c29b852904aa005427984f50b7228443c34015804e093c00a8884857b329c3d6425584aa093c0138015057a1e1212ac027049e005422782550f0e0af627a888484ab009c1278015089e14dc29485b90b5a095215dc0cf15cd095615e8bde802b14dc29480150726008c0bd89d30f0a352c22780c30f0e16e44c7841f13b9093e1ca839304aa0aec15e8395049e1d1a15ec3970732142c28684d885771f741ca8bc107ba2f5a013c027072a0e4c12782bb17562ec41f18bae8577009c12782bb07ba0f7c5e842bb804e0e541278bbd07d22eea127c3db0a6214a42cd419f86be0bfa013c19f004e093c3f58ce70e95093e21d8439004e0aec15e831b1012093a18dcbc30a1a2f5a15ec2bb057a20244ec8884857b10ec21c8027049f23a43f240279122093c0cf8026849f0e4c1cc8d09112a0af20cfc4ef0a0e108c18d82bb07120e5c1c987230e4a1c9c39686bb19fa195465d84790d021d142338833199a287c07680a30a4e17ac2d386e50dd605ac220876b099627242d480a5079217bc2f287c10f3e0a4c0cf85c904b203740f985dc833f1ecc1a387bb033e093c3ae86d50faa0d543e443c98a9a197c39786610b8e0f24226442385760cbc3928655197620cc20f8a1e865f13bc283431b89de141c15d83930e4a11e424387e4804f009c00e8015004623a434642bb8fba0d1c2778027003a00541c9802305760c6c24387250a0e1a342078823015a108a18dc2bb08e21f743fe87ea857711c43ee843b09de0e6415d8ccd0eca19ac37e846701da2f9c28387ea85771f7423885eb057a1fac27785070e4a1954233884507260aec0b38b9a85771f7423885eb057a1fac21d84450f8a13bc28387250caa119c07689c90f660604298801d07261dc415d879f0f820d3c4cb832f1cae05e45cd8b73080607c45d842bd89ee0c6a15dc2b10a5200540e082b1004e00541c982bb08ee0ae458e89eb057911de013801507262cb450782bd8a3e049a15dc2bb057a2fe2238c7dd09de339c3a585070e4a195465d8467199a11dc422444589de13143f085070e461c9432a8cbb08ce3334452847108ee1a141ca839318ea3194222863d18e522961cb839309de13143f085070e4a32ec50f85a70caa20cc0518441090e1ff63ef87e48fc31f741c983990e96339c3f588a506351f7e1a383848fbb1f143fe83930a1614344e98cd68f8b0e4c5d64439889e13cc21c474b800e1f12243c655197627d4233443b8fba1f84277874b0fbe10ec24348a799d2287a243c393175e229c39286551976121c4198a1f09ee3052453c7dd13061f823a5c7dd0fc213bc1c9874b175e342c23cc6551976119c23c8ccc8e971f743a587e08fbb1c1c27987dd11221f7c29b8529072616e42d68bd310122eca448c393073213c444888a5890222562f580ed120122461c983991151221627f8cd6890f0e4c1cc86551976119c66680ed0bd6121a422c393175d1d2e270843b8e962bca21cc397072610e421d85a7014620a64f48a1e901311cc23a89008ffb0e4c5db474b997619541c98ccd08ce17ac0768477090a1f7a097ccc716fe04bc0e84749868a16bc2708638849f0a5c12745278a92149a3a3c747178512463a48b4309222efa3a4c48f091a2d223a3cbc507c62ee238ec4ff08ad098e02882630b1d1b5e03189868d97094c33b44a79bae129a293c0370a4d1b26178862c8cb7058432d414f85b2122c0a74693998e1cd41c145f58a821cca165c051059514fe2e88bdc8a4f107c678452187da393228dce49089e393a218c22716790e860328a14870b16b423e43838a8a0f7c6b6437f88e615342fa432186b21962189c3450b5e11f217fc4e112e1093e1a5883c83eb00cc2a483a683bb078c218409180c6010404841d585be0c4436481d5198e146a0eac6cb0d921d2466381d48337018404641878806166a06dc57b0e95007e06d801f0aae154c3118187033631dc1ee8c888337061c06d819b003e))))) (q (q (q (ReplayFast.packedGroup 6 0x7862ea8be0825f04bc0f08bd8825f017c5df85d7025e17545ee825312da2f8220dc3f1179906be0d78bbe83c3017c0e7cbbf15ca06be7188bcc825f078433b8cc70ef903461f58bd480bf04bc02f8a6301330f945ea405f825e017c5da83dd17a9017e5e680990af6017c0f083bb1c8a2f7455981af01a21a8a097c0990af6017c0f0812f14c62f3420d8bb5077639145ee8ab3035e1a8c6638283039d106e04c812f14c62f3420183c103c21ddc35d8ba6825f2f34097838981b22aca097c031013207847228bb50aa204bc35186e507122cf44d88bdd043a27e2097c57b00be034666381cf04a6034c572409997b203440978a6301b20262097cbd901a217540f08bcd025e266c35186a90bae2dfc07e8bdd01b60eec5da8731086e107420d8e8d08ba397a068c0d117b104be5ec809901a30f8c5ea40999566151c2bd805f03c21dec53180310efa331c33b8ae504a6026c0688069169204bc04c80848efb00c42a386a3051a2cf23bdc54703c237647148ae48d77053c58c81d19c222f520a7c57b00be1aec35786ef03a2053c06d477783c22f543b8c4a50922230229fc5d117c10e0e1c18b811b922f845d381fd16d6364429f438383e22e9a02ec56d0706094439a8b1916fe19f402e8b488edb01a403684908dd305940af8b190c1e2d2236bc4eb081e130a332c3eb1b750a2e1a2828b0cca18e2341c5010d05056e19d86d90db632bc32a8c9f02b6060a294c64d0a511a0e0a18d388cfb010436b436186c235120a5c55102951566325878e84bb156412e435b87f2371a04cc1e10131095e1ad82568cdf0cfc337464186ce1dc2062ca2b0189181e1a8860689830444374427386ca1934139444b86ae1304225825b0e0a0c5c4f74531996a269c12a44ad8a6214121e4c641095a0f2429c852b04ee0d2c5f481a50342091c33e8277034a06841a5824701462fa42d3882905061dea1e4c3c9095b0a5425682930f3112b625686408cfb02fc2dc464586d60cca320c27700561eac14887908bcb0a2c3c844cb8cda2b22256c363052e1912243c33705d50f2614a82830f710df619f882286f313fc323432f8ee617943d042cd859a1efa17ec1a3034a069c4e683791705075e3c8834709c206940d0834b0f2a0a5c12381d717d10b4e1ac87fc859b004c15f87c305930cbc4fd8722845712b44c14123915e1b6a009c01309fa192c3098640819f192c139402586b20a6a00dc1a7034236b2009c2bf0c9613fc00d835909de0db43ce822b069e004c01281a1019e39cc091867d05a5006e32584ff057e0b34012801b0d06054c17e879d0a6614ac28b817702e60b240c3863085fb338c26583c8859b1e7418f81a703420b3c44a82cc85e70c1450d42bf857e1db40d1829505e61e3421c872d0dc2121c1ba877f0616108c3be42f3857e1db429c852b03461e74115834f0b762294211864b0efe0c1463042bf857e1dfc179833d034232d43be82fd06aa1ff4094813705d21e2a179c78909ce0afc3bf8355034e068417985eb0be61df4167834f05361dda179c78909ce0afc3bf835505e60c0c3b942f3867a336c31b42bf85e60afc3c642f383461c3c3c58359067a06841be8789196a1df4179812906b21ff4184877285e7068c0d3836905e50df627081a3034e0684254850513ca1c940948cbb05e618dc4d6831f0bd60b3c3be42bf8346108c3ce42a385460afa19ac4b30f05033e14a828d0f5500ae1b2837d066a0d241a6802b0f4e02543bb81a10ca21ed427788af15e500ae2d7802b19c6033c29c852b114e22fc29c852b034607842dd8b7c914f068429c852b0b762da2067c791069a0cd43b988a709de14e429581a1019e061245fc5bb172121162d787b48c8b06940d3834b17d22e9419946418a7214cc32288450c8122f6299852b0346004c00d81a1011e166c4da479d8c961e7428b85330a56068c0d08b6d1706079c0f28bdb030e29923cec7970fca1e743b9480996da2ea415b88088f3b339c448879c915f195465d89e70cde2d72454c5390a56329c1a985b917d122962d78776912313c43834885997619541a089e70cde3002192c337064921161b585ce90130ae4480470f82861472174c5011ba508ae0098025034e068416782cd0bfe048a114c44f0a2d089615b8ad102ce1c3a067c5bb019e2da41128b90819f08ac1148b5a80430084009801b0342068c528808f019e004c00d81a10346294404781e303fa2dec2018b76819f2d640f88b6708062d8a010c01b0042033c56a40c385460ba200bc017001a030a3fec99903291fae08b8cc08fd3139c33d447988f2208a3f2c64b0f751f8677380dc8fbb12bc28247d5895e260a3e4c33d1d4e0dca2e1c4ff0c9e0d9432244838caa32ec538447f8906170c23f47c5995e327a03dc35900f606523e0c6551976119c66a86368f7713d475c47b78112021c01447b38a8a015c0f98e5d0a411eb60358e648c1f026c02380148a5f14b4152852f0a4a183a3cfc2d3134e05aa3c7c61513210f4e03683d28f0f10f44d18b628f0b0bfc18a847c88630cf4218478389ba141200ac0151985181e00a8606842f005410b4381802a0e023b8c01515c5088600a82208bf700542fd476b802a28ca3a5c015145109b600a826c88670054219460f802a183a3a3c0151a191cbe00a8d0e8e1700546aa453d802a) (ReplayFast.packedGroup 6 0x145ec81e700ea2f3400480db002a1abc4d78253053200bc0fb4015807a151467d8d310ef210dc02a840f09ca11741d286530985002601e81e70dde1bd469886b300aa37844d7400580922c6401d8b6b002a00245318005170200b45da8ba703c62f5402683fb177e07740a78b48809b00ec5b5800517022e9c0f18049163200540048a63012238cc5a44049800a2e0401d8b6b002a00b45da8ba703c6074201dcbd50012298c3738049163200ec33e84a48093070c0048a630dce2efc00a802d176a11d40028b810af61bc45a48ba700c603b4172825d069e2f8c168854d054e0a94730831c80772e9c0028b810012298c3738bbf0af600540168bb51caa2f8c239865b08222d2200ac00914c600b45da83db17aa0f746d98bbe80132e9c0028b81005a2ed40198009002a1ac417d8388802b00145c0802d176a00cc00a803b0dd500560e78005170200b45da8033002a1bd401dc679071100560028b8103de364c16d89af04a61c540248b6b01b600545ee8de30b922f8200ac057005a2ed4019819d0a9207d4678845d09ca103c00a86d10ce6199c4ca8498802b103c5a481a1005a2ed41c5845d073e13943688667093200ec58c806f009a0f6404b801515c901260028b8103de00b45da80330aa2002402486730ce233ec6988cc716fe26c421b80c90362139415982b5179a2b947188bbf135e364c06d820b05ba117420786d280df117c0728978809300145c0802d176a00240198388805f1aa407e8df91361002601680d1176900160178b6b179a0024531802d176a001458c8ae51c622efc1f0805902c62e9a017c00914c6278411d8b9701b22acc572804900d63822004cae50b06367c1d18b9717c22f342018cf9035d00165e680050b0600b45da800914c600bc1fb8bd5177e124402c8635174e04bc33281d4805f2f540048a63005a2ed4002848b0eb22efc1f0858319f22f740d189e1092201bc31a8ba70daa04bc0b48b6b15ca23d40e04009800a122c20182e317aa0244248400595ca00140178a63174e160c0168bb513c201ac6cf83a300121b545cb8be1025e2dac5e68e3119f22efc5ee83e100b215cc1138ce5079500160178a63174e27841ed8165177e01cc0028bd50daa04bc5b5802d176a04cc0eacbe3038718945f2416582ca00245724165805e298c02c83db174e00b45da89e1025e2b940358d9f07461b545cb8be116d615cc1e580d90dde2acc67d8d310d1904be4f081fb04022dac5cb804d1c2a28bc13082c10e8500be0178403179900be0208dce805b00bc5ec802d14c604bc572402f805a298c1028164805b070c5ec81d5169200b45df80711a7900b601781c317b2077c5b58ba713c2013c0ea8b491c5a2e040f780e717aa05a40d083e515ca01a43078ab3005a1ab43ab86710916331c6c982d902a5075601781c317b22f540ef8b6b174e27840ea8bbf0e522e0420d86d483ab00bc0e18bd903be2dac03a812902ee2f545d381690aae013c1f98d3d1c7e38ac6c183bd00322e045f1846b03de075415889a3194e04820efc1c317b2077c1118bbe8477367c57241df805e070c5ec8bd5174e077c5f18d8307fa2f320efc54f0062104c15c81fb1cb1070e0ef8bbf17aa070c5b586f3042305a45d341c3838608445c041c383e605941ed8ba704ea08fc5cb8b6b038612fc559823b13462f342178e4f1352031a0e1c56f02ca0f6c017867105f6331c39d8da31baa2d245f180e70afa070c65382ca897f00b41ed8389932a2f5213ac2750711106e0358ae484eb05941ed841b174e2e0411f8b6b04ea079220dc5d507772f841d18ae4842308445cb81df03462e9c1c48bbf0ada01d40b283db0b220eec5a48bd5081210bc32d846b1c9d0eee017860f15c908461088207840e2e9a108c1df177e2f545d3802f02d21bcc5b5856513da26245598bdd005a17d20efc41b02c907063078ab282cb16440178d830c5900be0178ba6813315bc2b48b8117c201cc3af402f805e2efc04c8bd917aa0eec53183ef03822e5c58c820702ca2dac11f8dfd044a2e042b482d917c209940ef416581322f645ea83bb14c6081c0178bbf07de2c644f0858f170215bc10882fb0e76362c5ee8751179900be58c8bd50776298c0b2809917b20fbc01781c1172e15b45d382071bfa1ccc5b5854113022f721fac04507ea16ca20ecd1117010eee5e6804507fe07863908ae4838307840e0820587fe2f320e0c09907762dac2b280511c9235240e041e195ca02641028bbf17b22f340f0841c840b298c5e6809917b2081425f8b19005e02645ec8ca917a912fe04c8bd907762dac2ea8be10aca15043c98bdc883b0fc46bf43bb95ca02641dd8a6300be2e045ec80d90baa2acc5f0809b0f590eee5ec81e507762f320f2c5d717b907862c381e081332b9458c809900c201b40358a63177e2e040178bd50eda0f940f286ed01b5026604c8bd4835f174c5ee409993c202645b58d3d177e390c5c08b19035e298c017816507ca079433a8d29179a0ff422b8e490a0612fa0f2c995174d06be02884010e41055e2ff862a81332c6404c8b811b3e2e5c5e68e4507fa2acc06c8a63008a1c8204cc1af025e298c01c8bcd1c8a2acc20e809903ca015c04288f50ce22f746df800f02ad10760b28bd4825f01846fb405f979a2b940978a6300be2efc718835b17b2)) (q (ReplayFast.packedGroup 6 0x4ac474894c83f303d427f83870b86171430185db10b6081c39c81ed10ea07e4435420790ca081c42542379116216c2df80c7072d08be07a864b0ab2250c0a68d3e83bb077475f80f48413057c5a541dd81ea0774104836b09fe1564325814d12863b346e0812b0b8a172c3018acd0bb601bc0fc8d8f11e216dc49a80bf1c3508264ae80f503ba13fc2ac864b12863b3456585c51a4507762ac864b029a250c0698898836317242ed40a989de1b0a02ec28909c20a6c0ee805d0e9216bc18c830f06161d8c3b286b90e8a1bf4104822f0bbe14240548547036215a425b874c844f27543ed88fe839f028c6b740f5839e03d441f8965000e0d6449d8cb306e103d6270888d039e089c270882f062623c428387230e4a32bc32a8acb1286065c3c283150b4e16b44ae8ca710fe0cc40c280f5126a028c4b0875d09ae35ba113c4e1111a0812108c33d05d508160cf8922839f077c0e780d5040a089c108834d1aa1084606a82050422089e13b822684231384189885b0a0e1c8c3928caf0caa2b2c36188e71cda236a0e7c4e10422073c0bd834d033e085c2838ca70e461c944938caf197616b41c28acb19fe0d0448d85eb122239b415282371389073e10884e1033e21941a385070e461c94657865519762b2c0c186c3199a246c07681cf122108a61528996844f13841898507112e1c9c03f8a128443099417c4217833e0c4c4674211833e205a103c35f00fe09ec4bf42058626203a0fdcd23159107e63f38aca83ef17dc3b241f58ca239da02fc28100bd07ce270829a83db0a5c60d41e582520ba20e8c5ff15a505960e8816483c3185c306802882cb05940f089f10fb107860b281df8c9a0ab205dc0b5017600820eec5af0515075e270802483ab0d041c241d189c20e441c7868508ed073e2f5852683830d346a141a5805636920b2c1a5070e17140b28391071a0e3c3f48701088d05960b281c111221f4a0b2c16509fe39d20b2c64f09fe144c2798164834b07041c58391071e1c1c26d84f3034a1f3a019c03300420ed424041c186b207020e1c2a5137107061c6838f1a4a065a0d7c29509d616b43e441a78b4e0e620d2c6850dee3a7a0d1c4f31a2906863258228833b171459f418785be308a0b2c391071a0e3c3f184eb1cd61b3a0b1c5ad143d030e36186c5018505761a3847c829f078c6a94133950a07bc60b41218042048409280b30aa904be653845882470d4c0c7402d8c96190a00fc57f003e061a009c01300590396009860e81b7004c3db40d1802614ba066c0130509032600986068133004c1c0409780261902048c013044101ce00985fa80df004c219403380261d1a015c0130e5d00a6009853c804300a4009c0210025006e27a8d7a802700cc0d281a100261e84270801b00561e6200dc359067a00cc0d0829b0f220f244548b5b06e61dcc00d86da802700cc29c852b00de1e6400988a90f2217942dd8a0680df00cc0d281a1005700ac037834b1152092405187730b4e20a2037c033034a06846d5802a80bf1724225888c803732ec32a8cd108ce19bc666879101da1e5c2f5801a80bb0cf427080498b5e32fa01dc34b1d8500ce02e80490066017c1b5806f0f021e6447488bd0f9a1e643c085330a5614ec0d3803b19c608e410b8241059a339c3e884f7075611045028d09112a0e72037c05f06d6012402e803304ee004c0378ce3007617743d0406f80260afc19e827703420d3c166832f0612048c1ba405f80660a7202ec033053a01241a9817b06d6338a026c36b06f1012614f803380660d2c1a6834906f614ac29c85bb03422f7c2d788a510121e9a019c3650a7214ac0248253052e16ec0268ce3034205ec4ee88a50b5e211417e89cb0066075a026c36519c619444f1404986ca14e4299852b0a7603344d28ce28077068c0d089cb139a00ce0f189d0805f05840ae8a5e805b1d1c68b40158c122322004c2ef05da0cca002c00517b200b45da800907d22f52004c02f002a00b40028407001100560198b97000a2f6404c802d176a00540028bd90a8a1a2c5ea8015005e298c572806d0076012455982110d5901260198b97005e298c0028bd91366357c3658b80807700b45da8015000a267c5ec4033800a2f642ea8be103ca0014016802f0012101c0198b8112da09a45724033805a2ed400a800517b2151472d802f14c600b45da800517b22f5402f8b6b0342015c00a873b05f6148406c8ae50dd22aca017c00517b200b45da801500122f341fc8bd500ba2efa00ac02f14c600145ec801516d607e41c18b96802b00545ee800517b236445cb8203174d00560028bd9002a2e5c0f68b810ba60eea00ac00517b200545c081f30706298a00ac00517b2106c3af853e801300245318015005f00141038bd8802b00545e6800517b200b45da800914c600cc39b8cfb1bf21de200ac02d176a00145ec85451ada16545df800517b215bc20e400997aa00240028bd9002a2efc2b6802d176a1dc40488251163100260028bd900122dac0fe8ba6801300241d08b80802b1074004c00916d6010c0f04009800a2f640f380090e6e0052004c009177e00b45da803d000a2f640f38cfb1a621de402a8419043a00bc5ee85c11afe2b92017c00517b2079c0168bb5007a34c402a8cfb0b621de200ac02d176a151472d400980be2e5c0168bb5007a) (q (ReplayFast.packedGroup 6 0x1eca062c0c5063504be0978c3b183e07ac544412f8266080409742479a6a268412441a9857206a2120c55313fd07a626384c5094107962808cbc836f28145124189808a0104240417d80c6019c748415182f215f4203414f8646053c0f88d9a829f2d9c0f18b7a829705445228a5702ce297a007c273001d051e26a80c4825f07a453b4123898e0a5c741849e823f09342af824681cf074c0a3851c818b341419940a1804208840504053842a0902009c3ef07d22a2a007c0530026003a029c00f025e0aa459f8613012225ac097800f167e0aa404885fd036e184c1b580d704260d3c245850308ae2d8c06285b717da186412480b704ca0084029800517962ddc2f085790c0a1d4c359814f173d031630982b1043a03140028bcb175a17840a586a70e7e0dfc5e140c9866a1c0c4c9400f825e23f400784e10a02184c15480d302460322007c63d001e13842838723195e2b2443088e9123d032614b8ee3094a128c07383cf079a032414580bd075e2812062c3b70ac20312085c461093e01c46c340138a0604bc08582a90bfe118428082e90c262cfc24f8455012201c400989d7036e0ec43ae8cb51a2e1212085c12f0bfe11841a7825d1b6a047c08586130a020ba424f80710e16008468b817f0012108a0a4c40f089104be09784390e4632bc0f28192825f05f431e800f025e138c28387230e4a32bc67e865509d224145438149128104be43e84dd0a0e25c4543872306ba04a42808cfd025e21ba0bec63d001e219c27185070e4633f46578905032624a40a4c1290a0204be30e8cbd094a17141e0844c8027118422b89d70a02184c174849f1c7a01c45e28dc51a362cfc65e8bc90c92149429680d3065217442ea8bc7171616e412184f71a8e10a40098dca824b128c24f81411b89048e0948a868243156c0ba411d88ae2f0a084c109023a0f7c285411d977a0fb452d410997562ec41f38a5881cf05f435b40c9850202dc010408d84261912007c353001e13e408d82e9011a044412b80b30321023617486130a02118424f807109f2047408d8353011a0424090408d86a60dda007c61306a6140c007808d02820322046c613001e1294046806d01ce140c0978ada81cf184c1a9850314460234064c13d0442062409e82210a0204340b682570e16329c12080d300ee11541338aac811b184c2808297094611a4151400f8c2614041a98503194e003c2288bc30192039c0c48377162602e472984c7175a127c25d8071011a2972073c50101ce01c46e28cbd1a2d039e24f84c70246039456d40c99786184c0028ca70a020a5c25184a5168a048c23482751a22394c110851f16ee2eb403382e714ba057c1f5881e801f184c280835301920ad4007818906ee131c24f80711aae2b6a007c5010c26032465380e7001e34ec02782b3077e345c2cc83cf00c61022007c5010c26032407382bf00e205241598125001e195a15fc67d08090ad66538d408193128c064827485670da430e835302f61ad44e28e35042a051c0a28020854f31b4688870e8193129414b83cf0192048a151c221024501f603e871a852f131c70e407d9d3601f2145c5b70b6a00a2140c28100410a163f0850885031c2c6a342578282095a110c0b3044109ee0a084a100ce05c213ac353098e11a4091837701720492130c95b135a24ca12ec46109ee25d212bc13d0041094609e810102e5090605980a10992048a11fc3010545032605980c883f717140fd422f81a62b6a113c4b31205088605c8020840b182c04841df8b923a32061c0c303be0a4c146889683bf077c06a80c305060a4c44f41df81860a5406182931171060619f818482cb01140bc40f58b4e2812061c0f50772030a07ac1df018603d40c083651d860d2c063822f0b7e059455840f581860ee406181df01ea0d8c3288e771d62216c063822f0b7e2b1c44540f581860ee406181df06ca3afc432888b1d860d2c07a41df81861f944f88559128621fc1a3835d195633ac4ae81a112ae020c45c40c3959e030a06fc353058d030e102816b03be030c06a80df044e088211bc1f9040d0886270864d0a0e08fc3918a871dda32bc094890511ce185434482210a51089e06a818d1bea138428387251976090206fc0c301be035427085070e4a1954113888b0b5a08da06fc0d5031a138428387250e4e32ec34080df04831d2448189ad11b5037e08780df1d6d08fe189885a8477141c34b890482d708ec4b2831311e2329c43f84e10a0e1c9465d8ccd0bd6195423380ed1066028c0ae85a7068e08fc49a8ce7115e25843fa816a847f13842838725197633342f5865508ce03b4478834f1d56250c1ae82fe847725944ae82178b5a1e12102c20506ca19341568d01042d08e60e3825904ae1714301847a840b08144b2422f845e02bc056885a845f23fc055888a82cb16b42d788fe818727c4061400b82ca002a103c1650a4507e60b2865c81eb3b1c42d40c381ea030c41781f91d8a1fcc0fa89c9101d07e606180f5105e07e440b865106ca13fc2e187390342209441a87ff1b12024c0e380830b2606cc53a41f9902e20dc75f87f303bb0a0c05683ac8187077411780f5077207e407a820709de13fc1c385c30e7217143018239129a27241ae812b018623fc0f6893884730d1c23c420783f203d432885c305ae13fc39c80d3159a) (ReplayFast.packedGroup 6 0x76270801c8013032413980c3001213840ad8313049e20120adc13706262012064c2730512030a012c0c909c229cc0ad87f1004a1fb20adc3130592201a064ca7302ba1384064831310a608d442d40c989c2056c064831311e223bc3ea85ff05221c920aeca7309c205741898853067a0d64179866d193e099c428415d82b60324189815d11dd01ee1ac812b05e60c1403d8339095e089a16ec35906ba2072150c343054232da16dc6091ac61634252411d8a06047216bc5010946127c18d8129078210343cd42d38b3e1aba167c5f90e950b361a184e303050b1e10c8d4680130d2400441f383e6203213fc313100d0396072817683a3067c0a2415d8a02184c0e884610216127c6968d48828b051431e890b02ba24343ef854b10b905760a282c704fe329c42e84e30a0e1c940ae867b08b6117448784f704bd05760a2827f0c7a242c653885d09c6141c3928cbb199a17ac32a8833014605742d382c70e4632bc43b8909081a193439c8615098a26dc314844107fa1c72163c1450c7a242c139891084ff051418988ca828b29cc13f40098a3e1ce4211814509a2002213fc27f0c7a0ad416384e1150d0b1e09481370a3e245213fc2c704fe1772163c313119908462708210858b04dc12742af8bce0aba15dc385101503d64198a1f014603d2155c1f710a10a4665d8655068e20cc2338639014603b42d3879e84fb0c4c4014215842a351a0e4c07902ed01ce2808b3f0c2601cc0e4403389ee00ca106cd75041906f65b181bd0f0d096e1b48615027704ec17b425980262a5211bc23704b207f40f18c2c84b3303c0f88bee846f317c5ff81e71839004e00981fa841f2a5c53383e3152104166d3832d0c0103ae155810501d508364d181bd0881072e21e843f076a105401041c995a604920ccc8770d3e35aa071cb9d1a060be201bc27d0b92103c2d684eb06be3a3412d87010e0a0c5c106820f0df232ec33d86a10d8210942108ea50332096401b854d0bc6038c0e481cb046d044e1b48dc28207040c0898020836b06d4010428b85160c0c3fb428b8ff20c2440c425f868e1f020cdc2f5033507d60fa83d083f731bc64683eb152d07d61e980e78b0e3444137405f80be1934156805f01ce16fc0fa8651138e202a0fac05f01ce16fc3288a1881cf039c32783871cee20541418af702c7363c57340e783ea3afc47487ef03f60e1a02fc16301ce20e402f87670dc210c440040e782c61564073833d052a28c4410408d82f60d4c04641af8c963b5a0b1c831035e1fc441584eb068e058c3b2866b03061d8c37d875b0b5a03b420784210d0a0e6c22d846f1bba20b20d7c82b0ab206ba0e0c613005906be40e835d143a16b427586f70eb633bc319881b081e065c21284210d32028c33d8a0308da20b2073c359035d017e500883080470a24270802300be039c02e894d12ba0cf4182841e804729cc0114157829a0aea011c05f00ba053407381c1095e008c0968157064a0a42011c023125907064a68939068204ac18082d312ba055e3268b4a80bf07040ab805f01ce01744ce851f09c204a4119895d12d212cc14541c182ae017c1a8817b138a051632686151d021a2412f85a30289055e270805d01ce017c1198156834f32bc70341578382257449c84e106b228241b8405f81ce0174270805f02ae1f743918caf034e25ec43d42bf878a0f1c11b41a789c20174073805f02ae1f7439286550d8632ec3918caf034e287c2d78229069e25ec47641a792f624ca0abc95d02b6222a02fc4e100ba039c0ab87dd0e4a32ec0d382bf0e92017c42b81ed10c50afe15283490fba265c39241a789c2017407381570fba1c9465d86550a6e017c18a82c5057e061405187490c72069c16342bf81ce1d246b2885682af138444580c912d20b0449c864d0c2a055a144c4e1046712bc0968a6a828b16142e7858906c1046610c82ca81cf017406184df095e14143928cbb072614da02fc35f0a6d017627082cd04e60174415800f10160ce4144832080bb0b3416b800f067a017c02e83050876254202ec05d11c5017e02f800f05ae08cc166809706b2138419e80e70616285a073c29b11ad025e30d836702f60d4406882a50552387c0738d950052051404b8563023200841678219057d0b5e13982cd001e0b42148c4e11aba24fa119c29104e6140c00780c7059a21ec47680ab04650b06775833085230b340ad84e1067a0c84148884682b70cec271835902b6141425682c113c90b4618988ec858f0b1c42b4287850e06ac5fa42cd801e140c22a85bf14210b2e1b38d4c82c30754469415b86760b2c0ad87b10d1e05843e242cb99420cec0ad81670f6107de0fb8748858f1b0c46b42c5921a1b0c431405f84e6017a160c1590cbd028638580a082b7138c0ad42bf858a36ba15cc4a90f0503de25580f6856b003c061406180c21c62068c36701a10ace1a388ae85470d1c241422583fa0892145c35913c90a060fe821e819b0d3c066427587d2129a0cac35706aa246202fc27506b2017c27085070e461c943968caf19761b840ca81290502262c1b88a011232147c486428189c2141c3928cbb1402205202fc05f04eb13840cf891f1026141c3918caf159624541c281d5062a242c0ca82678252147a12ec2a90bfa00a2126c0d914ad09261a08d7684030d1c0c2413387da)))) (q (q (ReplayFast.packedGroup 6 0x4d409885ab0b5224cc65388671066119c05380a503f2002c34380ff0bda081c15f810280470744007c63d00461384160800f012a008c270831310a608cc15a40238c7a025401182b500e609fa011c095001e0174015834109c2003c04a85030046141c23e87230e4a169c2d585a9195e195465d88770c6e17bc04687f10ede33140c080f901de028c05282bf1ade103437f408d8682138465d86370bd6195427b800f012a140c039811501360574046886e813702dc04d89ce811b097c0c084d3039d008e05884e10916003c04a887d0046185421c80050e4a2a1c24a89e70252038a02ec50309c2115428381d50e4a21ec4f38b9e80570254007812309c204742818341045e067c283847d08ae1c942d383db0caa0322011c2c51281003e00784e106b2121a007c17b001e008c280861300ba1184408810b082a00ac0d2842b1a11008e04a80c3011a008c65384e1062608cc403408d812a003c27c82b100e60444260835309c2046c0c880b3023a141c04687251976057406d8d7906821a42011c02303aa20aa08ec1d50996247a007c095023a003c270844502b5047604a811d0186329c058815a8247025427080b10996248208ec0950562138428387251976075413040c990c224742718cc503020eac07680a30259017602e800f00e50256064809481ab055c0614095823a035408e80730c9a1384189809512e20d74402411d81923a540cf807304f9046609b8238820f13e4426409586ca1a2430a80951c4e099465640fb88f22462078c8e308f22142075c35f033103a62d2806e81cb184c09286de8067140423082e9027a050408e803281c3051448940db81d20aba05bc0b70429008e0aa802281a313140914073862601cc068818d012e036c27687250caa1f6c07240db862601cc068818d01b6038404b885711ae141c39286551976331466680ed0bd612144d1864d110903960ea884e81c3138c26f885681b7034406d80e101ca036c27180730626025c28188d50a0e1c944f3864d0ec103861d584e30a0e13dc392865519760382072c0d101b6138c27b80e50186141c151872481cb034406d822b0e4a19541ed84e309ee140c22b834708fa20cc12f85a701463a8a06dc4e101a201cc0c68313012e213c1a0843912e21c941ae864d1976214406d863681c303d412f40db8bd6185431540d18626034404b807309c2141c39280db0a96216206dc8d919760d0431b85eb0caa279c337864d180239a431840d181a2152c03940d1862601cc0688097109e137403985070e4a03c43268bd681a309cc05880c280f703940bc40738c7a01cc18988ed012e0582039c07b01860c4c4f8809711a610e40cf8725119a32ec4d6807302b501ee4f88313012e234c05888ef00f604441a084e109f6140c083819f08fa096c30a88cd0b4e04fc05d81cb025a109c6b740b188e20ae203dc14d09c606f404b807b12e2141c543835d0e461c9467e865501f6034405882d081a323b446f840f02921a0c33d849311e101ee0a684e3037a036c04b850304920bd40758d671dda141c3d4807b150e11f439280d10b4e16a42d586551976056c6b78185030618dc341840d014e029407085ef01860afc37f40db81b606f408c84e30a0e1c9432a8ee101d60df44764119818e214c43d80af154103ae04b811881b7140c04b81bd029a138c77688d300f6132c283833f119a1c9456d8a870caa115c09484e9030a060c47780a301da03ac16380db02e105360a681bd8592025c0eb88dd109d04760bf811c82bb1854010407388c201ca0adc31311dd0536189885280eb01d40bb40fb81f623bc27488d281f702c4166895b01f624ca09dc1ab0379008609f836702760082096ca051a11047627b84d9082a00ca08ac115076a121208cceed11a5034627486550e4a137428340119bea3adc0df8011021e034406687a480930d1402440978562074400485310c7a002404b87a3021e152c06680c301a20c4c083c2c511bd03461b5810f06a205ec15280d11d56158c16741038b8e1132078c3470caa32ec6ac8182819b0aa43098b3f0b9a172c048825d19da18b204bc4e1012e03c42828723195e033406188770556147c0948a6a81e30b2408384e1012e14143928cbb0caa1c8c3848caf0206030c43b81190f5223bc46f8201199a287c233845d0a3e029c05285f10bda16a40788129057e125a08cc50506d61c9432a800906923a1413b8ee9062a29ac1428183025201d46d0410783ee025e2708313020e216425484b110b6025c42a41078592040c06184a911de0d2428389710e4a0d7411488e48207002413981c300f5025e1548613012e2cfa066c2a90c262cfc08e809792d6024203dc23b11bd009615289f7020600760bf81188013002415881d1003a1d7406684d108460994089401d8562074400481ed056a007427082dd04220b1440e401d80120ac40e882b5095e00744ec875c803b0024007814d056a12bc0968b4680130024539802309c209fc1ac833d05360aea004c01d004a002413f833d13520d640f984dd05d500760048025135237cc076801d09c201ec08386bf06a205ec15881d1012e0b2c10c802103a6108a04bc4e1012e1f7419a894e812f1c8c3928caf19761d24473897b11bd01ee281807b0cc2357200ec2b103a20094004809709c20074189888d11bd) (ReplayFast.packedGroup 6 0x64006806b00da1a541bb8bc714ba2ddc5dc8435048a01fc4d78bad05a62d8a097c9f112a615dc47541299d0e19444f885ad12a504964a9857112ad047e2ff8100823302a40d3868e81c3131c16a40b3860e24a2055c0ab061e0c3405d40ab815e0c2c05940a58156221c4f88879014a038405188770d3232ec76583b910d233bc44140e18ab20292055c9f104e621e2051c0a3127a03840558ebf10e102ae2778119122e047c47080ab04f2082c2d782a0823f028c49e834b01c218fc761411981c2028c49e8651139239dc47040a381c2028c1dc8946814703843f2835910e20cec6554023804602ec19d80a280470cdc19f80a68023008c0084075825201d207bc073022101be26280f7024a13e427d806f01ae01cc087c0d30176037c1a08369023e033614980ae80df03dc09284fb098a131c005811914da043c13d8221019a01ba092c073024903de0b580f700e602ea07bc2b101ee002c092c0a711d2044427b80d281ef035c07b80db09f213dc053812391d2034a08fc613141a16f208ec0e707a9046e2d787ae82333adc00541159a3e144a089c5690ada15bc61340df8176036c11f80de80bf11d402f41118176029c67380da821b083c53383ef07ca31f2085c03b1b61041e2638e1282070a2c6b9881a820318ac0d9863081ff00bc5258169168d00de4a987cb123a00dc459402d87a2162c2c3802c8133168404c40fb8c9a00aa07ccb0d14ae17a449740f5880201141de40f182ce03aa02fc3e919e61b8a004c00900bd03be004882681d700244dd40e9801212e2071c00909790386004894a81bf00244a240db8012258a06bc0091061034e004895e819300244ac40c5801224ea05dc009126d02de00488f2816b002440040b3801222aa058c009116102be00488ba814f002444040a580122222051c00910d90286532820917ad026e27a8ccf0015025627e81a2807700ec04d80950ab2165c2cc808d03b2068405083870b8609cc2e286030186028c44e871f1d962432051cd2310ed0286069829d11360a4c5758af1080628ec0f78aec80771f9404d80950ab2165c2cc808d03b20684141864b01a602841c3827306ca171406180eb10ee1a7434d86bd0cd21b1c08c8e8d0076224a050c283053a2bac0e388b503ba210a04dc64b0f7616640d08095011a156404d891510be0e1c1a385c501f5026e04a81a10b32164404680d30ab2026c1b287c7115a00dc49f409b8b920a0c04685590c9613fc3238dbd0136028443984ef0e560d1c01d80f0814317241418e8d19fa1d042d685d881370a7449f85ad15e9025e04b8841015e211a04bc0ab015a224a04ac5590b2e166404681d90c960db414e8095194a100c09740958342025414a85910fca1d3c42340958b3202342ac81a1012a0a54474833b032a167441940958b3202342ac81a1067616440568295032a22741b986dd0e8a3272046c64b011a02461b58dc0811b08147674085970a01f61268aa880a700245d08a57168205dc0af805e804336741fc8c6c8017001c061802100a61f94005405382222fcc029807c8017002400589f112c6139c4798007018600241a2828d0b5e06c465f819d124900863f2800913e2002c479895f00420044118407d831605c46e680b504ad01be00488f312be3b1c492405389f204442308ed5031201f41288173028202ea012c42f1ca5008e0048a2c802709640098bfd03f5008600488f31bb624da008c0090371002e00380c30c26001c06180110042084c06f83530a020dac59f8147024a128c51182570016014a010c0df06a6186c0a18021052e02cc0c74011800e030c30980d3000e030c06f835300a6095c771829706ee00445118ca70049002e1098353000e030c0bd836b167e15ac6ab8d270b96363c134800b023e1c3c2dc84fb0189004608681010141001e03780230022001a037c023000e043c0bd86111d6e333c35a84c50992084c1b5876b01ae09b403b824301d1008e3f28022804b114c56d40238a96008c00489f28047152c46e8009004a23cc00385af011a251404a80850eb626b456f89630bd604446bc8485099a118c4d183b3012201dc037821b085a008a04ac009179e23ca046c009004a23cc003825b0c2a04fc2bb895f017602342f98ed512c5023600488f30bb6171408984cf099a096c30a813f0aee257c05d84fb051a16bc14f88bb041a0a1c0d5813b17ee10b44c68534804b00240038341004a1f5c004894513be1d6c042ccaf10ed0096004835304b6185409f8221020e258c27389ad0eb63b4c20787d6800f1f94012800700e60382003c54b0012009400380090d5501ce004800680bb0f6c0424025868232e43f28009004a152c4924025801200940c68d1300b90096012854b001201760d888f2804b152c65380248057002415640258012257c4928963081e11742728e5f03bd008e0d48b62803b24042f5847e801f1fd407a400b86a6088467040098c7a008c005809706d6035c004801d012a0d3c00784e10a0e0ad439187250e4e32bc32a868110ee21bc41e8467032609dc076812902de037200ec34f003a00941528ded13ee06d2007c00b012e025415a802302f6329c3ae84e10a0e1c8c6578877042e24fa005c63d001e025427087bd0626141c46987230e4a0ad46578cfd0caa32ec4b88233062a064c3c283850c6e)) (q (ReplayFast.packedGroup 6 0x144400540758a1a002a039c4f3001501be383800a80db34ac6b0406b8ade3582034c407014501862ac800a8057034462040279a6e3582005c0fb0015008e0b6836e801f1a9402e400b801e0334039800b005600740618023003a030c039800b0056381c34e8681004e02ba029c547035901260648c3e8033006452f8baf01c22eea00cc157003203cc5d5404785c20012019c03d075100be3738b9c804725ec19e8caf0db2270a007c9f100e602ec01180cd00de00bc08888e901a6003c33f869901ba01d40c9400f8caa32ec159800f016d008e023802b003a01cc011802f015600ca023c02b003a01cc01780bb023205aa019ca270db6195415e80a9018900be07d89f1014d002601583b9001100ae015864d13e2035a014c0c91711005e5c6848d1711004639e805c801b09dc0148017001a01dc227800902160504109801102b62b5451c816915b90046008802f002e00a4006810b0282084c03b844f001209dc4be856b045a1c5c09b80770052005c006844f01fe0022017c0170052003403b803305ea15ac1168717089e014a008c029002e01ec006c02f00ee03bc006871714ae0044035806916e22d040f580b5025602c2008c02f04ee01dc077800d0e2e355c042400d80e600bc008821d00ee03bc014801704ee003402480471552021406c840307fe022c07c8ba317362e844de8b5c808f018405e80470211012600683530172076c042402f80ee03bc56a402980ee32940778b9e802f00a403f802f002e00240408a5c805f114c00bc02f00fe00a400b808314ad005e00b802f00fe01f200bc0170092042c03f842f1aae01b404880a2802f050403f8aa5017e005a024c4f31d2d00be0148295005e0a4c3fd402f81020a5403f8049052622dc0988145005e2b746ab8069149d01260148033028e01fc325811e806700cc046828f00910236019808d115a0c04451408d9ae602ca03fc029012501de0a380290342051c0a4809b00ed01ee227807785260a5403b402980f600a466e8ada80f701ec4838029811a051c0a4809b00f601fc0148099028209dc120859b0b0205140ab80d9003203cc55d4099821601fc13b80990ad60bd40a281410216084c09e82770182036c00c847508e6292454d81271caa336206dca8d01b22af2060c0d101ee296204cca41029a28f407b8a42811b052403d807f04ee3374085811d022901fe03f82770282114c216824a80ff09dc4d387f5047a386c0854029805201ec03f808d013201fc32c80de811b09dc520808d01e6036455140998052052413b81410216084c1b5826a811b09dc5208a3f01b628f203fc02900f6051c0a4810b0c1213c413b877503ea039c13784fd08c202646c64077908622b445a834700fd00a60a4814100f6051c13b845305ea00a408b8077049638840db40778282042c2db808c80530504085821304ee04b46ee85b70b6a1334231802906d617345ca807680f7030403d803f0e4103060a381490136040c06082770216084c0adc36b1ad1055e52d80db14b1040e0a381490136005e51c82770282042c00b8b05003203cc0688afb1606088c5834017802e053457e810301222c220a6c01901a22bfc048c1b30121005e109842f048e005c18f827082933b040a3c0fb019b0a540664007800e030a025c04b085e356a0a2ca5f01b22aba085c29502150506149828d052a223a048c64b012104fe06f804f02c904f614a8293116d04ee3598712827304e4071413794ae2e840af8b408107020c04080b48247331c39a8d6081bf037c5de8bd101b62ec206fc0df01ca03dc5d540df9776037c5d7411595ba2b6406d8ad6821f13f428b851307f22e4a085c2930506226a071c3db01c504161ed83a680330fac00c410387da006207bc3e90031020e041801881eb0f9c00c40f387ca0062072c3e3003103861f0801881bf0f7c00c40db87ba0062068c3ef003100b600e802c819f155c07a40b789de097a024c30b060a2282019c28b02061fea00ec01d035e070432580cf0c263acc7378ca5022a0a5c0388d2f020a189a00ec9f1019e1404139801d0016035c01980df01b6043c0f284e70b8a329c05b828d009100ce139801d02f601bc309846105ad007613980a7003a03dc0198122803b09cc067811104e6033c05d80a701ae03cc28086131b0e1184037801c819f01cc28086130c961564067862f0076042c28780e101ca0342085c6130c9618bc01d89c108a5033e067831f064e070432586130ac6042c3174131896a0062092c03b0cfa04940988135880e0294227857c8263194403c862e824b1944318411589fa0452040c0810031043628c8d7a821305e40a580088027004c205801881930f0c00c40a58812043400c40a38212006609489f10032255c064863f019d00664f8812901921564051812913e221dc34c8cbb02620064052834708320d7475285eb0b5a04dc66f80ed0df21a8424584ef084204941cd848512a904c64f8812912a60ee4064412f8b8603ea094c0fb07723a2407d407f86ba32aa01bc65101f5006601b80fb003100de75f801993e2032427f863f1db627c400c85c50bb6329c4754019803227c407d80c880333a1c32889f1006e27c44a9825309d604a427a817b013600240978453081e13fc56d819b0032349c26c845b0dae1a14350875b0726065a00cc35309ea) (q (ReplayFast.packedGroup 6 0x132002c00900fe007403080d48007020c01b80a7010600dc09480030166002c00280bd001d0016001814b000e002c6c08037000a000a007c1c509120282003c0830e7100165a58ba902b22c6a001c00b001100062c8815500060004002800f00220054009801700322d6c4d585470062001c60940198fea01444d385651c9e37a41a78093022e02bc4ba84651d5600640ba40178006164400a80130022001400081550c12098c16c8b5b03fe00c46218c35043e0894622857d1655005603f80030002003c1f880150022055460b8133187900563048d9d1a0500460018a54800b0014007c02d0001001604a80030002003c0e48d030562000c0aa8b8514aa2dbc0658004801f000c2c8800100fe020400d832b00e618bc05c80790242341a003c56f00ae00446b040018002000c2c88015014a001c03a800f014a022c0408069021205dc0a8804f0c5a095c24d817f09b2027404f841703c215942ae824b00562b82007c0030b22029400a808102ee054436440078006164400a80a5010200ba000c0030b22029403480010fea00840554001800e030c2c8800316b6005c00089ab03fe29ec247848d149a0bc4541400196b6001c0018591002a01a40528155003e08740078a7b0062015435482fb00ba000455b804b15dd003e2a380030b2200540aa800f0046014c02a8039148e02ec0e68a78804715b4013400f806201640078054803f001c5ad80030b220054052808102aa031c04b8a370de62ada00bc0030b220054052808102aa29f461f81ff0062016402e86731a62015410e80c7012e2ae2001c0170006008c01280170006008c0aa801f186d008e01183ff1715008e00e8d710186012400b801d1ae2008a00bc017003a030a00bc01709160b8c01440178806122c171807d0c46005c002400382da000a00fcc33187203ac593401980e2054a001c07f000601f400f83f90032030a00fc003018635c400ccbd71782123c5a54003800602a41e081e880170244051801d0016001c046812f017e29cc5298dc906b6007c039834b08a6031c2df83ff053206ec12980190057053c08d4019846e025c5628ac3157e2ad434989ae801700dc0158019003a002a017c1510c610066019802f006e18ac0bc8177017a360c00c402f8c4205e40bb80bd005d00ce01983f7012100ce2c0801d07ae05da017c037020100ae0bc80bd02ed00965c68b0b171e03c45c34021804202144bb825519960ffc03b4023971203945c7402184aa045c010400b8c5e18c42c5800b00d100860bc80450585006e00d8006802b005401080f30055008653d80e514fd00566238a7d01ea30fa005cd8302f1000e00580030161002e00a808b00c6019c04380c5098e01ec06680de800700540aa8003011201040058021165e2cb459986e701ee2cd2010c48b00422e6c02f8ba0804300bc5d1400b800601040b98089054e010c00a848b02aa002c304849d0dce008401180250066053c33186a71a522f4423a80e880670adc02f81fd15a21a9c3668b7901920012012c02317622ebc112804716e5008e58b8b1501ee2c3a010c021163a2c8c07b8b2080432d7c5b3805f16c9002e0218b6100822c4400a8023011200fc02082a7001619645d5855101362dd45dd8aab03c611d433188490d5202b407e80328017022409f4003811e0fe42018003177a00545d5816d02aa122c0478143002a002c5dd854500be038c388873b08862c946b188d10ace2cec03685d1040607f459c8b2910762c7a005cc4d18a2314c02f8b2e80070054047840307f205540b9800b1caa0094010800317390086010808e804b0094633854d190d00962a2854318d1000e2458b75004a319c63f8b53190e016c16f847301c604e4386800319f60412012c56f03e201b45a881231b45002e047800b07f21294201848b02aa009401a8c7f18a62d4c01e8021184900f60f180d11c4615d431d8c84806b002c1fc84a5002a05540108035189a314460c803d03ce15bc13a861f18a900d6252848b0c7607f42a3811300da319401a803d0502187c6404035830e2d42012c3f90806122c0aa8c05180e2fec5a680d317d6008601082da8047022c042809908c205f40c480c10046023a00ac08b002a02640be8e02802b011400a8565015602da00ac3f516c200541fa8b9c802b033c1fa8bbd004a033c04583f5008a122c0aa854703fa00d416189bf02e60ffc07180b50e22005439d806b01ad00d60fe808b07ea05b406284c7016a01ec1ff8e03054e01945a18b7505be00dc4f888ac804b033c1fa804502aa31fc06c8b3702da03145a880b507fe380c0128cc900ca2b046408035184503661fa804501da0b0c1ff8c7a81af30945928beb15a234cc071406d80da038a069cda301a304ec07140cd8c46129201ac03505be0a02064c2e10621002e087800a818b0e5400540c19bba002a05fcebd001502f6092800a817704d40054095812a002a00dc01b001500b6016800a8173145400540b7821a002a05ac107001500ee01d800a81673b7400540b1994a002a026c04d001502be3f5800a8157146c00540a99cde002a053ce730015028e669800a81371da400540999afa002a049c519001502463aa800a811b0e1c005408b89fa002a042c4f10015020e27f800a8103113c005407f8c96002a03ec517001501ee289800a80ef) (ReplayFast.packedGroup 0 0x5000601bc058807f00c201cc229803b17b60034000829d02c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20074 : (runProg 6 (evenMask 217) (s20074,get4 s20074 0) p20074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h56 h62 h64 h72 h79 h80 h84 h92 h103 h108 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s20074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4947 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1006,Z6454,Z1006,Z1006⟩,⟨Z1860,(R (R Z7521 u64 64) u92 92),Z1860,Z1860⟩,(R Z2997 u126 126)⟩,⟨⟨(R u8 Z159 8),Z5143,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u56 Z1210 56),Z6826,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2184 u108 108),(R Z7779 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3395⟩,⟨⟨Z486,Z5476,Z486,Z486⟩,⟨Z1416,(R (R Z7136 u7 7) u64 64),Z1416,Z1416⟩,(R u127 (R u109 Z2420 109) 127),Z3682⟩,⟨⟨Z671,Z5994,Z671,Z671⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z7421 u16 16) u80 80),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u113 Z2604 113),Z4146⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4993,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1102,Z6554,Z1102,Z1102⟩,⟨(R Z1945 u40 40),(R Z7596 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u124 Z3080 124)⟩,⟨⟨Z244,(R Z5340 u84 84),Z244,Z244⟩,⟨Z1254,(R (R (R Z6886 u7 7) u16 16) u80 80),Z1254,Z1254⟩,(R Z2237 u108 108),Z3467⟩,⟨⟨Z506,Z5535,Z506,Z506⟩,⟨(R u93 Z1485 93),(R Z7208 u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2496 49),Z3756⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6102 u7 7),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,(R (R (R (R Z7437 u16 16) u80 80) u92 92) u108 108),Z1733,Z1733⟩,(R u113 Z2719 113),(R Z4294 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5073 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1136,(R (R Z6741 u7 7) u108 108),Z1136,Z1136⟩,⟨Z1975,Z7654,Z1975,Z1975⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R Z294 u72 72),(R Z5376 u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1341,(R Z7002 u108 108),Z1341,Z1341⟩,(R u45 Z2299 45),Z3543⟩,⟨⟨Z547,Z5656,Z547,Z547⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2523 49),Z3826⟩,⟨⟨(R Z933 u84 84),Z6186,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1765,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1765,Z1765⟩,(R Z2785 u126 126),Z4444⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5104,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1179,(R (R Z6787 u16 16) u80 80),Z1179,Z1179⟩,⟨(R u109 Z2110 109),(R (R Z7726 u64 64) u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3327⟩,⟨⟨(R u1 Z408 1),Z5444,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,(R (R (R Z7077 u7 7) u16 16) u80 80),Z1369,Z1369⟩,(R u62 (R u45 Z2332 45) 62),Z3619⟩,⟨⟨Z575,Z5732,Z575,Z575⟩,⟨(R u93 Z1580 93),(R (R Z7402 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2556 113),Z3876⟩,⟨⟨Z990,(R (R Z6342 u16 16) u80 80),Z990,Z990⟩,⟨Z1822,(R (R Z7484 u16 16) u80 80),Z1822,Z1822⟩,(R u49 Z2895 49),Z4572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4956,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1042,Z6470,Z1042,Z1042⟩,⟨(R Z1869 u108 108),(R Z7538 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z3023 u60 60)⟩,⟨⟨Z182,Z5152,Z182,Z182⟩,⟨(R u8 Z1215 8),(R (R Z6838 u64 64) u92 92),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2188 u108 108),(R Z7790 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3413⟩,⟨⟨Z492,Z5509,Z492,Z492⟩,⟨Z1424,(R (R Z7152 u7 7) u108 108),Z1424,Z1424⟩,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z3716⟩,⟨⟨(R Z718 u80 80),Z6022,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1659,(R (R Z7425 u16 16) u80 80),Z1659,Z1659⟩,(R u113 Z2614 113),Z4162⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5002,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1111,Z6586,Z1111,Z1111⟩,⟨Z1956,(R Z7604 u64 64),Z1956,Z1956⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨(R u8 Z259 8),(R Z5345 u84 84),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u93 Z1287 93),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2243,Z3495⟩,⟨⟨Z512,Z5587,Z512,Z512⟩,⟨(R u93 Z1490 93),Z7229,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2509 113),Z3762⟩,⟨⟨Z883,(R Z6118 u7 7),Z883,Z883⟩,⟨Z1737,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z1737,Z1737⟩,(R u62 (R u56 Z2736 56) 62),Z4325⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5081 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1143,Z6758,Z1143,Z1143⟩,⟨(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47),(R Z7670 u108 108),(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z298,(R Z5397 u84 84),Z298,Z298⟩,⟨Z1352,(R (R (R Z7038 u7 7) u16 16) u80 80),Z1352,Z1352⟩,(R u109 Z2315 109),Z3581⟩,⟨⟨(R Z559 u79 79),Z5666,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1527 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2528 49),Z3843⟩,⟨⟨Z942,(R (R Z6234 u16 16) u80 80),Z942,Z942⟩,⟨(R u39 Z1784 39),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u39 Z1784 39),(R u39 Z1784 39)⟩,(R u56 (R u39 Z2797 39) 56),Z4488⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5117,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,Z6794,Z1193,Z1193⟩,⟨(R u109 Z2122 109),Z7738,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3335⟩,⟨⟨(R u65 Z452 65),Z5449,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,(R (R Z7094 u7 7) u64 64),Z1383,Z1383⟩,(R u45 Z2336 45),Z3639⟩,⟨⟨Z585,Z5796,Z585,Z585⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7406 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2576 49),Z3881⟩,⟨⟨Z994,(R Z6358 u92 92),Z994,Z994⟩,⟨Z1832,(R Z7490 u92 92),Z1832,Z1832⟩,(R Z2942 u125 125),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4961,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1065,(R (R Z6502 u40 40) u92 92),Z1065,Z1065⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z7560 u64 64),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,(R u127 (R u124 Z3030 124) 127)⟩,⟨⟨(R Z191 u84 84),(R Z5317 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u56 Z1219 56),(R Z6848 u40 40),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2199,(R (R Z7816 u40 40) u64 64),Z2199,Z2199⟩,Z3452⟩,⟨⟨Z498,Z5515,Z498,Z498⟩,⟨(R Z1437 u60 60),(R (R Z7193 u16 16) u80 80),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R (R Z2483 u80 80) u108 108),Z3730⟩,⟨⟨Z722,Z6046,Z722,Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7429 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2628,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5007,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,(R Z6630 u108 108),Z1118,Z1118⟩,⟨Z1966,(R Z7631 u64 64),Z1966,Z1966⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨Z267,(R Z5358 u84 84),Z267,Z267⟩,⟨Z1307,(R (R Z6941 u16 16) u80 80),Z1307,Z1307⟩,Z2253,Z3505⟩,⟨⟨(R u15 Z525 15),Z5598,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1496 93),(R (R Z7240 u40 40) u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2513 113),Z3767⟩,⟨⟨Z907,(R Z6134 u7 7),Z907,Z907⟩,⟨Z1752,(R (R Z7447 u16 16) u80 80),Z1752,Z1752⟩,(R u56 Z2750 56),Z4336⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5090,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1147,(R (R Z6779 u16 16) u80 80),Z1147,Z1147⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z7698 u92 92) u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u124 Z3309 124)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5426,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1356 u92 92),(R (R (R Z7069 u7 7) u16 16) u80 80),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u109 Z2321 109),Z3594⟩,⟨⟨(R Z563 u79 79),Z5688,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1532 93),(R Z7363 u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2532 49),Z3856⟩,⟨⟨Z960,(R (R (R Z6306 u16 16) u80 80) u92 92),Z960,Z960⟩,⟨(R Z1812 u103 103),(R (R (R Z7468 u16 16) u80 80) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u56 Z2841 56),Z4526⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5128,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1198,Z6806,Z1198,Z1198⟩,⟨Z2146,(R (R Z7747 u40 40) u64 64),Z2146,Z2146⟩,Z3351⟩,⟨⟨Z466,Z5458,Z466,Z466⟩,⟨Z1406,(R (R Z7110 u7 7) u40 40),Z1406,Z1406⟩,(R u109 Z2356 109),Z3647⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5962,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z7412 u16 16) u80 80) u92 92),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2586 49),Z4096⟩,⟨⟨Z998,Z6402,Z998,Z998⟩,⟨Z1845,(R Z7500 u64 64),Z1845,Z1845⟩,(R u62 Z2963 62),Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4979,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R Z6538 u40 40),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R Z7579 u92 92),Z1924,Z1924⟩,(R u124 Z3034 124)⟩,⟨⟨(R (R Z218 u7 7) u13 13),(R Z5322 u84 84),(R (R Z218 u7 7) u13 13),(R (R Z218 u7 7) u13 13)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z6868 u64 64) u108 108),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R Z2212 u47 47),(R (R Z7831 u64 64) u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3462⟩,⟨⟨Z502,Z5523,Z502,Z502⟩,⟨(R u29 Z1474 29),(R (R Z7200 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2487 u80 80) u108 108),Z3737⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z6082,(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u124 Z2668 124),(R Z4270 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5024,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1124,(R (R (R Z6733 u7 7) u16 16) u80 80),Z1124,Z1124⟩,⟨Z1971,(R Z7637 u92 92),Z1971,Z1971⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z290,(R Z5367 u84 84),Z290,Z290⟩,⟨Z1322,(R Z6975 u108 108),Z1322,Z1322⟩,(R Z2265 u60 60),Z3531⟩,⟨⟨Z536,Z5619,Z536,Z536⟩,⟨(R u29 Z1502 29),Z7260,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2517 113),Z3797⟩,⟨⟨Z929,(R Z6150 u7 7),Z929,Z929⟩,⟨Z1760,(R (R (R Z7453 u16 16) u40 40) u80 80),Z1760,Z1760⟩,(R (R Z2781 u120 120) u126 126),Z4378⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5095,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1171 u7 7),(R (R Z6783 u16 16) u80 80),(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R (R Z7711 u40 40) u64 64) u92 92),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3320⟩,⟨⟨(R u8 Z365 8),Z5436,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1360,(R (R (R Z7073 u7 7) u16 16) u80 80),Z1360,Z1360⟩,(R (R u109 Z2328 109) u125 125),Z3614⟩,⟨⟨Z568,Z5712,Z568,Z568⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z7398 u16 16) u80 80),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u113 Z2552 113),Z3868⟩,⟨⟨(R Z984 u84 84),(R (R (R Z6322 u16 16) u80 80) u108 108),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1817 u103 103),(R (R Z7477 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u56 (R Z2863 u40 40) 56),Z4535⟩⟩,⟨⟨⟨(R u8 Z147 8),Z5138,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u8 Z1204 8),(R Z6818 u92 92),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2156,(R Z7767 u64 64),Z2156,Z2156⟩,Z3359⟩,⟨⟨Z476,Z5467,Z476,Z476⟩,⟨(R Z1410 u92 92),(R (R (R Z7127 u7 7) u64 64) u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2362 109),Z3672⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z5978,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1641,(R (R (R Z7416 u16 16) u80 80) u108 108),Z1641,Z1641⟩,(R u49 Z2590 49),Z4132⟩,⟨⟨Z1002,Z6426,Z1002,Z1002⟩,⟨Z1851,(R Z7512 u92 92),Z1851,Z1851⟩,(R u124 Z2976 124),(R Z4940 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4952,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1007,Z6458,Z1007,Z1007⟩,⟨Z1863,(R Z7530 u64 64),Z1863,Z1863⟩,Z2999⟩,⟨⟨(R u8 Z160 8),Z5148,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z6827,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R Z2185 u108 108),(R (R Z7781 u64 64) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3399⟩,⟨⟨Z488,Z5488,Z488,Z488⟩,⟨Z1418,(R (R Z7137 u7 7) u40 40),Z1418,Z1418⟩,Z2435,Z3684⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z6002 u108 108),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R Z1656 u80 80),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2605 113),Z4148⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4995,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1106,(R Z6570 u40 40),Z1106,Z1106⟩,⟨(R Z1946 u40 40),(R Z7598 u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u124 Z3083 124)⟩,⟨⟨Z247,(R Z5341 u84 84),Z247,Z247⟩,⟨(R u29 Z1255 29),(R Z6892 u7 7),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2238 u108 108),Z3488⟩,⟨⟨Z507,Z5536,Z507,Z507⟩,⟨(R u93 Z1486 93),Z7209,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2505 49),Z3758⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6106 u7 7),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,(R (R (R Z7438 u16 16) u80 80) u92 92),Z1734,Z1734⟩,(R u113 Z2720 113),Z4314⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5077 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1137,(R Z6742 u7 7),Z1137,Z1137⟩,⟨Z1976,(R (R Z7660 u40 40) u108 108),Z1976,Z1976⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z295 u72 72),(R Z5383 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1342,Z7004,Z1342,Z1342⟩,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3566⟩,⟨⟨Z548,Z5657,Z548,Z548⟩,⟨(R u29 Z1508 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2524 49),Z3827⟩,⟨⟨Z934,Z6198,Z934,Z934⟩,⟨(R u39 Z1770 39),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u108 108),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R (R Z2786 u120 120) u126 126),Z4450⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5106,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1180,(R (R Z6791 u16 16) u80 80),Z1180,Z1180⟩,⟨(R u109 Z2115 109),(R (R Z7731 u64 64) u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3328⟩,⟨⟨(R u1 Z421 1),Z5445,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1374,(R (R (R Z7078 u7 7) u16 16) u80 80),Z1374,Z1374⟩,(R u45 Z2333 45),Z3620⟩,⟨⟨Z579,Z5733,Z579,Z579⟩,⟨(R u93 Z1581 93),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2557 113),Z3877⟩,⟨⟨Z991,(R (R (R Z6346 u16 16) u64 64) u80 80),Z991,Z991⟩,⟨Z1826,(R (R Z7486 u16 16) u80 80),Z1826,Z1826⟩,(R u49 Z2901 49),Z4595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4957,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z6474,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u108 108),(R Z7547 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u127 (R u124 Z3026 124) 127)⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z5159,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u56 Z1216 56),(R Z6840 u40 40),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2189,(R Z7795 u64 64),Z2189,Z2189⟩,Z3430⟩,⟨⟨Z495,Z5510,Z495,Z495⟩,⟨Z1425,(R (R Z7190 u16 16) u80 80),Z1425,Z1425⟩,Z2469,Z3719⟩,⟨⟨(R Z719 u80 80),(R Z6030 u7 7),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7426 u16 16) u40 40) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2615 113),Z4166⟩⟩,⟨⟨⟨Z35,Z5003,Z35,Z35⟩,⟨Z1114,(R (R Z6602 u40 40) u108 108),Z1114,Z1114⟩,⟨Z1957,(R (R Z7617 u64 64) u108 108),Z1957,Z1957⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨(R u8 Z261 8),(R Z5347 u84 84),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1292 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2246,Z3496⟩,⟨⟨(R u15 Z518 15),Z5588,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u93 Z1491 93),(R Z7230 u40 40),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2510 113),Z3763⟩,⟨⟨Z894,(R Z6122 u7 7),Z894,Z894⟩,⟨Z1749,(R (R Z7444 u16 16) u80 80),Z1749,Z1749⟩,(R u62 (R u56 Z2745 56) 62),Z4326⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5082 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1144,(R (R Z6764 u16 16) u80 80),Z1144,Z1144⟩,⟨(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47),(R (R Z7672 u64 64) u108 108),(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R Z299 u72 72),Z5418,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1353,(R (R (R Z7053 u7 7) u16 16) u80 80),Z1353,Z1353⟩,(R u109 Z2317 109),Z3582⟩,⟨⟨(R Z560 u79 79),Z5667,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1528 93),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2529 49),Z3847⟩,⟨⟨Z943,(R (R Z6294 u16 16) u80 80),Z943,Z943⟩,⟨Z1789,(R (R (R Z7465 u16 16) u40 40) u80 80),Z1789,Z1789⟩,(R u127 Z2828 127),Z4513⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5121,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1195,(R Z6795 u92 92),Z1195,Z1195⟩,⟨Z2136,(R Z7740 u64 64),Z2136,Z2136⟩,Z3337⟩,⟨⟨Z455,Z5454,Z455,Z455⟩,⟨Z1386,(R Z7095 u7 7),Z1386,Z1386⟩,(R u62 (R u45 Z2337 45) 62),Z3641⟩,⟨⟨(R Z588 u16 16),Z5797,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7409 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2577 49),Z3946⟩,⟨⟨Z995,Z6362,Z995,Z995⟩,⟨Z1833,Z7492,Z1833,Z1833⟩,Z2946,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4968,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),(R Z6510 u92 92),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),(R Z7570 u40 40),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u127 (R u124 Z3031 124) 127)⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z5318 u84 84),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R Z6855 u64 64),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2204,(R Z7824 u108 108),Z2204,Z2204⟩,Z3455⟩,⟨⟨Z499,Z5516,Z499,Z499⟩,⟨(R Z1439 u60 60),(R (R (R Z7194 u16 16) u40 40) u80 80),(R Z1439 u60 60),(R Z1439 u60 60)⟩,(R (R Z2484 u80 80) u108 108),Z3732⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),Z6054,(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7430 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u56 Z2647 56),(R Z4256 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5014,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,Z6654,Z1119,Z1119⟩,⟨Z1967,(R Z7633 u92 92),Z1967,Z1967⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z281,(R Z5363 u84 84),Z281,Z281⟩,⟨Z1309,(R (R Z6944 u16 16) u80 80),Z1309,Z1309⟩,Z2255,Z3506⟩,⟨⟨Z528,Z5599,Z528,Z528⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7241 u92 92) u108 108),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2514 113),Z3773⟩,⟨⟨Z908,(R (R Z6138 u7 7) u40 40),Z908,Z908⟩,⟨Z1755,(R (R Z7448 u16 16) u80 80),Z1755,Z1755⟩,(R u62 Z2754 62),Z4344⟩⟩,⟨⟨⟨Z88,Z5091,Z88,Z88⟩,⟨Z1148,(R (R Z6780 u16 16) u80 80),Z1148,Z1148⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z7699 u92 92),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3317⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z5432,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R Z1357 u92 92),(R (R (R Z7070 u7 7) u16 16) u80 80),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u109 Z2322 109),Z3595⟩,⟨⟨(R Z564 u79 79),Z5708,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1534 93),Z7364,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2549 113),Z3857⟩,⟨⟨Z979,(R (R Z6310 u16 16) u80 80),Z979,Z979⟩,⟨(R Z1813 u103 103),(R (R (R Z7469 u16 16) u80 80) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u56 Z2844 56),Z4527⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5129,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1199,(R Z6807 u92 92),Z1199,Z1199⟩,⟨Z2150,(R Z7750 u108 108),Z2150,Z2150⟩,Z3352⟩,⟨⟨Z471,Z5459,Z471,Z471⟩,⟨(R Z1407 u92 92),(R (R Z7111 u7 7) u108 108),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2357 109),Z3649⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z5966,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7413 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u49 Z2587 49),(R Z4126 u84 84)⟩,⟨⟨Z999,(R Z6406 u92 92),Z999,Z999⟩,⟨Z1847,Z7506,Z1847,Z1847⟩,(R u62 Z2965 62),Z4915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4980,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R Z6542 u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1931,(R Z7582 u92 92),Z1931,Z1931⟩,(R u124 Z3035 124)⟩,⟨⟨(R u65 Z221 65),(R Z5329 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6871,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2231,(R Z7847 u64 64),Z2231,Z2231⟩,Z3463⟩,⟨⟨Z503,Z5526,Z503,Z503⟩,⟨(R u29 Z1477 29),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2490 49),Z3738⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6086,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R (R (R Z7434 u16 16) u80 80) u92 92),Z1712,Z1712⟩,(R (R Z2677 u84 84) u120 120),(R Z4272 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5036,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,(R Z6736 u7 7),Z1133,Z1133⟩,⟨Z1972,(R (R Z7642 u64 64) u92 92),Z1972,Z1972⟩,(R u127 Z3242 127)⟩,⟨⟨Z291,(R Z5368 u84 84),Z291,Z291⟩,⟨Z1323,Z6992,Z1323,Z1323⟩,(R Z2266 u60 60),Z3536⟩,⟨⟨Z541,Z5638,Z541,Z541⟩,⟨(R u29 Z1503 29),Z7261,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2519 113),Z3799⟩,⟨⟨(R Z930 u84 84),(R Z6154 u7 7),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1761,(R (R (R Z7454 u16 16) u80 80) u108 108),Z1761,Z1761⟩,(R (R Z2782 u120 120) u126 126),Z4396⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5096,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1172 u7 7),(R (R Z6784 u16 16) u80 80),(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z2083,(R (R Z7713 u92 92) u108 108),Z2083,Z2083⟩,Z3324⟩,⟨⟨(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40),Z5437,(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40),(R (R (R u8 (R Z377 u7 7) 8) u16 16) u40 40)⟩,⟨Z1362,(R (R (R (R Z7074 u7 7) u16 16) u40 40) u80 80),Z1362,Z1362⟩,Z2329,Z3615⟩,⟨⟨Z569,Z5718,Z569,Z569⟩,⟨(R u29 Z1564 29),(R (R Z7399 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2553 113),Z3873⟩,⟨⟨(R Z985 u84 84),(R (R Z6326 u16 16) u80 80),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1818,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1818,Z1818⟩,(R (R u56 (R Z2864 u40 40) 56) u64 64),Z4536⟩⟩,⟨⟨⟨(R u8 Z148 8),Z5139,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u8 Z1207 8),Z6820,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2159,(R (R Z7769 u40 40) u108 108),Z2159,Z2159⟩,Z3366⟩,⟨⟨Z478,Z5468,Z478,Z478⟩,⟨(R Z1411 u92 92),(R (R Z7129 u7 7) u40 40),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2364 109),Z3675⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5982,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1647,(R (R Z7417 u16 16) u80 80),Z1647,Z1647⟩,(R u49 Z2591 49),Z4134⟩,⟨⟨Z1003,Z6430,Z1003,Z1003⟩,⟨Z1854,(R Z7513 u92 92),Z1854,Z1854⟩,(R u124 Z2986 124),(R Z4941 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4954,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1008,(R Z6462 u40 40),Z1008,Z1008⟩,⟨(R Z1866 u108 108),(R Z7532 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z165,Z5150,Z165,Z165⟩,⟨(R u8 Z1213 8),(R Z6828 u64 64),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z2186 u108 108),Z7783,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3410⟩,⟨⟨Z489,Z5489,Z489,Z489⟩,⟨Z1419,(R (R (R Z7145 u7 7) u40 40) u108 108),Z1419,Z1419⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3688⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z6006,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R (R Z7423 u16 16) u80 80) u92 92),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u113 Z2612 113),Z4152⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4996,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,(R Z6574 u108 108),Z1107,Z1107⟩,⟨(R Z1948 u40 40),Z7599,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u8 Z249 8),(R Z5342 u84 84),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 Z1281 93),(R (R Z6894 u7 7) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2239 u108 108),Z3489⟩,⟨⟨Z509,Z5537,Z509,Z509⟩,⟨(R u93 Z1487 93),Z7218,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2506 113),Z3759⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z6110 u7 7) u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,(R (R (R Z7439 u16 16) u80 80) u92 92),Z1735,Z1735⟩,(R Z2731 u125 125),Z4316⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5078 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,(R (R Z6749 u16 16) u80 80),Z1140,Z1140⟩,⟨(R u39 Z1989 39),(R Z7664 u40 40),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R Z296 u72 72),(R Z5384 u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1350,Z7022,Z1350,Z1350⟩,(R u109 Z2313 109),Z3572⟩,⟨⟨Z554,Z5658,Z554,Z554⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2525 49),Z3829⟩,⟨⟨Z936,(R Z6202 u40 40),Z936,Z936⟩,⟨(R u39 Z1782 39),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,Z2787,Z4452⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5109,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1181,Z1181⟩,⟨(R u109 Z2116 109),(R Z7734 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3331⟩,⟨⟨(R Z429 u13 13),Z5447,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1377,(R (R (R Z7080 u7 7) u16 16) u80 80),Z1377,Z1377⟩,(R u45 Z2334 45),Z3632⟩,⟨⟨Z580,Z5738,Z580,Z580⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2558 113),Z3878⟩,⟨⟨Z992,Z6350,Z992,Z992⟩,⟨Z1827,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1827,Z1827⟩,(R u49 Z2902 49),Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4959,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1056 29),Z6478,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1871,(R (R Z7551 u64 64) u108 108),Z1871,Z1871⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z189 u72 72),(R Z5313 u84 84),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z6842,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2197,(R (R Z7797 u40 40) u108 108),Z2197,Z2197⟩,Z3434⟩,⟨⟨Z496,Z5512,Z496,Z496⟩,⟨Z1427,(R (R (R Z7191 u16 16) u80 80) u92 92),Z1427,Z1427⟩,Z2475,Z3726⟩,⟨⟨(R Z720 u80 80),Z6034,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2616 113),Z4170⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5005,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1116,(R Z6610 u40 40),Z1116,Z1116⟩,⟨Z1962,Z7618,Z1962,Z1962⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨(R u8 Z262 8),(R Z5352 u84 84),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1293 93),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2247,Z3498⟩,⟨⟨(R u15 Z519 15),Z5589,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1493 93),(R Z7238 u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2511 113),Z3764⟩,⟨⟨Z905,(R (R Z6126 u7 7) u92 92),Z905,Z905⟩,⟨Z1750,(R (R (R Z7445 u16 16) u40 40) u80 80),Z1750,Z1750⟩,(R u62 (R u56 Z2748 56) 62),Z4328⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5083 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1145,Z6767,Z1145,Z1145⟩,⟨(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47),(R Z7688 u92 92),(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z5420,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R Z1354 u92 92),(R (R Z7067 u7 7) u64 64),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u109 Z2318 109),Z3585⟩,⟨⟨(R Z561 u79 79),Z5674,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1529 93),Z7311,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2530 49),Z3848⟩,⟨⟨Z945,(R (R Z6298 u16 16) u80 80),Z945,Z945⟩,⟨Z1799,(R (R (R Z7466 u16 16) u40 40) u80 80),Z1799,Z1799⟩,(R u127 Z2831 127),Z4518⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5122,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1196,Z6800,Z1196,Z1196⟩,⟨Z2144,(R (R Z7741 u40 40) u108 108),Z2144,Z2144⟩,Z3339⟩,⟨⟨Z459,Z5455,Z459,Z459⟩,⟨Z1400,(R (R Z7107 u7 7) u92 92),Z1400,Z1400⟩,(R u45 Z2338 45),Z3642⟩,⟨⟨Z593,Z5954,Z593,Z593⟩,⟨Z1606,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1606,Z1606⟩,(R u49 Z2578 49),Z4050⟩,⟨⟨Z996,Z6378,Z996,Z996⟩,⟨Z1834,Z7495,Z1834,Z1834⟩,(R u62 Z2952 62),Z4906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4970,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),(R Z6518 u92 92),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z7572,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u127 (R u124 Z3032 124) 127)⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z5320 u84 84),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z6856 u40 40) u108 108),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2209,(R (R Z7826 u64 64) u108 108),Z2209,Z2209⟩,Z3456⟩,⟨⟨Z500,Z5521,Z500,Z500⟩,⟨(R u29 Z1468 29),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2485 u80 80),Z3733⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z6062,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7431 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2652 u60 60),(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5015,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1121,Z6674,Z1121,Z1121⟩,⟨Z1968,(R (R Z7635 u40 40) u92 92),Z1968,Z1968⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z282,(R Z5364 u84 84),Z282,Z282⟩,⟨Z1318,Z6966,Z1318,Z1318⟩,Z2257,Z3517⟩,⟨⟨(R u15 Z530 15),Z5602,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1500,(R Z7242 u92 92),Z1500,Z1500⟩,(R u113 Z2515 113),Z3793⟩,⟨⟨Z926,(R (R Z6142 u7 7) u108 108),Z926,Z926⟩,⟨Z1756,(R (R Z7451 u16 16) u80 80),Z1756,Z1756⟩,Z2770,Z4350⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5092,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1155,(R (R Z6781 u16 16) u80 80),Z1155,Z1155⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7702 u92 92),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3318⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z5433,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1358,(R (R (R (R Z7071 u7 7) u16 16) u80 80) u92 92),Z1358,Z1358⟩,(R u109 Z2324 109),Z3596⟩,⟨⟨Z565,Z5710,Z565,Z565⟩,⟨(R u29 Z1554 29),(R (R Z7382 u64 64) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2550 113),Z3861⟩,⟨⟨Z980,(R (R Z6314 u16 16) u80 80),Z980,Z980⟩,⟨(R Z1814 u103 103),(R (R (R Z7472 u16 16) u80 80) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u56 Z2847 56),Z4528⟩⟩,⟨⟨⟨Z141,Z5132,Z141,Z141⟩,⟨Z1200,Z6812,Z1200,Z1200⟩,⟨Z2151,(R (R Z7753 u64 64) u108 108),Z2151,Z2151⟩,Z3355⟩,⟨⟨Z472,Z5464,Z472,Z472⟩,⟨(R Z1408 u92 92),(R Z7113 u7 7),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2359 109),Z3651⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R Z5970 u16 16) u80 80),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z7414 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u49 Z2588 49),(R Z4128 u84 84)⟩,⟨⟨Z1000,Z6414,Z1000,Z1000⟩,⟨Z1848,Z7507,Z1848,Z1848⟩,(R Z2970 u60 60),Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4991,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z6546,Z1095,Z1095⟩,⟨Z1942,(R Z7583 u92 92),Z1942,Z1942⟩,(R u127 Z3044 127)⟩,⟨⟨(R u65 Z227 65),(R Z5331 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z6877 u64 64),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,Z2235,Z3464⟩,⟨⟨Z504,Z5532,Z504,Z504⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7205,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2492 49),Z3739⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6090,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R (R (R Z7435 u16 16) u80 80) u92 92),Z1723,Z1723⟩,Z2681,(R Z4286 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5037,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,(R Z6738 u7 7),Z1134,Z1134⟩,⟨Z1973,(R Z7651 u64 64),Z1973,Z1973⟩,(R u127 Z3245 127)⟩,⟨⟨Z292,(R Z5373 u84 84),Z292,Z292⟩,⟨Z1327,Z6995,Z1327,Z1327⟩,(R Z2267 u60 60),Z3540⟩,⟨⟨Z542,Z5653,Z542,Z542⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7294 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2521 113),Z3800⟩,⟨⟨(R Z931 u84 84),(R Z6162 u7 7),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1762,(R (R Z7455 u16 16) u80 80),Z1762,Z1762⟩,(R Z2783 u120 120),Z4425⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5102,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1173 u7 7),(R (R (R Z6785 u16 16) u40 40) u80 80),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u45 Z2084 45),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3325⟩,⟨⟨(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40),Z5438,(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40),(R (R (R u8 (R Z378 u7 7) 8) u16 16) u40 40)⟩,⟨Z1365,(R (R (R (R Z7075 u7 7) u16 16) u80 80) u108 108),Z1365,Z1365⟩,(R u45 Z2330 45),Z3617⟩,⟨⟨Z573,Z5719,Z573,Z573⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R u113 Z2554 113),Z3874⟩,⟨⟨(R Z986 u84 84),(R (R Z6330 u16 16) u80 80),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1820,(R (R Z7481 u16 16) u80 80),Z1820,Z1820⟩,(R (R u56 (R Z2865 u40 40) 56) u64 64),Z4556⟩⟩,⟨⟨⟨(R u8 Z153 8),Z5141,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨(R u56 Z1208 56),(R Z6822 u108 108),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2182,(R Z7770 u40 40),Z2182,Z2182⟩,Z3392⟩,⟨⟨Z481,Z5474,Z481,Z481⟩,⟨Z1414,(R (R Z7130 u7 7) u108 108),Z1414,Z1414⟩,(R u109 Z2409 109),Z3677⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5986 u92 92),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z7418 u16 16) u80 80),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u113 Z2602 113),Z4138⟩,⟨⟨Z1004,Z6434,Z1004,Z1004⟩,⟨Z1856,(R Z7516 u92 92),Z1856,Z1856⟩,(R u124 Z2987 124),(R Z4942 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4955,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1009,(R Z6466 u108 108),Z1009,Z1009⟩,⟨(R Z1868 u108 108),Z7533,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨Z176,Z5151,Z176,Z176⟩,⟨(R u56 Z1214 56),(R Z6833 u92 92),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2187,Z7784,Z2187,Z2187⟩,Z3412⟩,⟨⟨Z491,Z5494,Z491,Z491⟩,⟨Z1421,(R (R Z7146 u7 7) u40 40),Z1421,Z1421⟩,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),Z3710⟩,⟨⟨(R Z696 u13 13),Z6010,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z7424 u16 16) u80 80),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R u113 Z2613 113),Z4156⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4997,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z6582,Z1108,Z1108⟩,⟨Z1951,Z7601,Z1951,Z1951⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u8 Z258 8),(R Z5343 u84 84),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u93 Z1286 93),(R (R Z6934 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2240 u108 108),Z3493⟩,⟨⟨Z510,Z5553,Z510,Z510⟩,⟨(R u93 Z1489 93),(R Z7227 u92 92),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2507 113),Z3761⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6114 u7 7),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,(R (R (R Z7442 u16 16) u80 80) u92 92),Z1736,Z1736⟩,Z2734,Z4318⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5079 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1142,Z6752,Z1142,Z1142⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R Z7667 u108 108),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R Z297 u72 72),(R Z5385 u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1351,(R Z7030 u64 64),Z1351,Z1351⟩,(R u109 Z2314 109),Z3575⟩,⟨⟨Z558,Z5663,Z558,Z558⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2526 49),Z3830⟩,⟨⟨Z941,(R Z6206 u108 108),Z941,Z941⟩,⟨(R u39 Z1783 39),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R u56 (R u39 Z2793 39) 56),Z4469⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5116,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1184,Z6793,Z1184,Z1184⟩,⟨(R u109 Z2121 109),Z7735,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3333⟩,⟨⟨(R u65 Z434 65),Z5448,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,(R (R (R (R Z7081 u7 7) u16 16) u64 64) u80 80),Z1380,Z1380⟩,(R u62 (R u45 Z2335 45) 62),Z3633⟩,⟨⟨Z581,Z5769,Z581,Z581⟩,⟨(R u93 Z1590 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2575,Z3879⟩,⟨⟨Z993,Z6354,Z993,Z993⟩,⟨Z1828,Z7489,Z1828,Z1828⟩,(R u113 Z2939 113),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4960,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1057 29),(R Z6494 u92 92),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7552,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u124 Z3029 124)⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z5316 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u8 Z1218 8),(R Z6847 u64 64),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2198,(R (R (R Z7802 u40 40) u64 64) u108 108),Z2198,Z2198⟩,Z3451⟩,⟨⟨Z497,Z5514,Z497,Z497⟩,⟨Z1430,(R (R Z7192 u16 16) u80 80),Z1430,Z1430⟩,(R Z2482 u108 108),Z3729⟩,⟨⟨(R Z721 u80 80),(R (R Z6042 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7428 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2617 113),Z4172⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5006,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1117,(R Z6614 u40 40),Z1117,Z1117⟩,⟨Z1963,(R Z7626 u64 64),Z1963,Z1963⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨(R u8 Z263 8),(R Z5353 u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1304,(R (R (R Z6939 u16 16) u80 80) u108 108),Z1304,Z1304⟩,Z2249,Z3500⟩,⟨⟨Z522,Z5593,Z522,Z522⟩,⟨(R u93 Z1494 93),(R Z7239 u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2512 113),Z3765⟩,⟨⟨Z906,(R Z6130 u7 7),Z906,Z906⟩,⟨Z1751,(R (R (R Z7446 u16 16) u80 80) u108 108),Z1751,Z1751⟩,(R u62 (R u56 Z2749 56) 62),Z4334⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5089,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,(R Z6772 u108 108),Z1146,Z1146⟩,⟨Z2067,(R (R Z7696 u64 64) u92 92),Z2067,Z2067⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z5425,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R Z1355 u92 92),(R (R (R Z7068 u7 7) u16 16) u80 80),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u109 Z2319 109),Z3591⟩,⟨⟨Z562,Z5687,Z562,Z562⟩,⟨(R u93 Z1531 93),(R Z7361 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2531 49),Z3852⟩,⟨⟨Z959,(R (R Z6302 u16 16) u80 80),Z959,Z959⟩,⟨Z1800,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z1800,Z1800⟩,(R (R Z2836 u103 103) u120 120),Z4519⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5127,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1197,(R Z6805 u64 64),Z1197,Z1197⟩,⟨Z2145,(R Z7742 u40 40),Z2145,Z2145⟩,Z3341⟩,⟨⟨Z465,Z5457,Z465,Z465⟩,⟨Z1403,(R Z7109 u7 7),Z1403,Z1403⟩,(R u62 (R u45 Z2339 45) 62),Z3644⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5958 u7 7),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1627 u16 16),(R (R Z7411 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2579 49),Z4077⟩,⟨⟨Z997,Z6382,Z997,Z997⟩,⟨Z1838,Z7496,Z1838,Z1838⟩,(R u62 Z2953 62),Z4907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4973,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z6534,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),(R Z7577 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 Z3033 124)⟩,⟨⟨Z194,(R Z5321 u84 84),Z194,Z194⟩,⟨Z1229,(R Z6857 u40 40),Z1229,Z1229⟩,⟨(R Z2211 u47 47),(R (R Z7829 u64 64) u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3460⟩,⟨⟨Z501,Z5522,Z501,Z501⟩,⟨(R u29 Z1470 29),(R (R Z7196 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2486 u80 80) u108 108),Z3735⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),Z6078,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7432 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u124 Z2662 124),(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5023,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1122,Z6719,Z1122,Z1122⟩,⟨Z1969,(R (R Z7636 u92 92) u108 108),Z1969,Z1969⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z283,(R Z5366 u84 84),Z283,Z283⟩,⟨Z1321,Z6973,Z1321,Z1321⟩,Z2260,Z3528⟩,⟨⟨(R u15 Z531 15),Z5603,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1501 29),(R Z7258 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2516 113),Z3794⟩,⟨⟨Z927,(R Z6146 u7 7),Z927,Z927⟩,⟨Z1759,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1759,Z1759⟩,Z2779,Z4352⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5093,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1169 u7 7),(R (R (R Z6782 u16 16) u80 80) u92 92),(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z7704 u64 64) u92 92),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3319⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5434,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z1359 u92 92),(R (R (R Z7072 u7 7) u16 16) u80 80),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u109 Z2326 109),Z3613⟩,⟨⟨Z567,Z5711,Z567,Z567⟩,⟨(R u29 Z1555 29),(R Z7391 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2551 113),Z3866⟩,⟨⟨(R Z983 u84 84),(R (R (R Z6318 u16 16) u40 40) u80 80),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1815,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z1815,Z1815⟩,(R u56 Z2853 56),Z4534⟩⟩,⟨⟨⟨(R u8 Z146 8),Z5133,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1201,(R Z6817 u64 64),Z1201,Z1201⟩,⟨Z2152,(R Z7762 u64 64),Z2152,Z2152⟩,Z3357⟩,⟨⟨Z475,Z5466,Z475,Z475⟩,⟨(R Z1409 u92 92),(R (R Z7117 u7 7) u64 64),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2360 109),Z3671⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z5974,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z7415 u16 16) u40 40) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u49 Z2589 49),Z4130⟩,⟨⟨Z1001,(R Z6418 u40 40),Z1001,Z1001⟩,⟨Z1850,Z7509,Z1850,Z1850⟩,(R u124 Z2975 124),(R Z4939 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4992,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1096,Z6550,Z1096,Z1096⟩,⟨Z1943,(R (R Z7587 u64 64) u92 92),Z1943,Z1943⟩,(R u124 Z3079 124)⟩,⟨⟨(R u65 Z233 65),(R Z5334 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z6882 u64 64),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,(R Z2236 u108 108),Z3465⟩,⟨⟨Z505,Z5533,Z505,Z505⟩,⟨(R u93 Z1484 93),Z7206,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2494 49),Z3741⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6098 u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u92 92),Z1729,Z1729⟩,(R u113 Z2708 113),(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5042,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1135,(R Z6739 u7 7),Z1135,Z1135⟩,⟨Z1974,(R Z7653 u108 108),Z1974,Z1974⟩,(R u127 Z3246 127)⟩,⟨⟨Z293,(R Z5375 u84 84),Z293,Z293⟩,⟨Z1330,Z6996,Z1330,Z1330⟩,(R Z2268 u60 60),Z3542⟩,⟨⟨Z546,Z5654,Z546,Z546⟩,⟨(R u29 Z1506 29),(R (R Z7295 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2522,Z3823⟩,⟨⟨(R Z932 u84 84),(R (R Z6174 u16 16) u80 80),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1763,(R (R Z7459 u16 16) u80 80),Z1763,Z1763⟩,(R (R Z2784 u120 120) u126 126),Z4426⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5103,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1175,(R (R (R Z6786 u16 16) u80 80) u108 108),Z1175,Z1175⟩,⟨(R u45 Z2090 45),(R Z7718 u92 92),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3326⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z5443,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1368,(R (R (R Z7076 u7 7) u16 16) u80 80),Z1368,Z1368⟩,(R u45 Z2331 45),Z3618⟩,⟨⟨Z574,Z5720,Z574,Z574⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z7401 u16 16) u80 80),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u113 Z2555 113),Z3875⟩,⟨⟨Z988,(R (R Z6334 u16 16) u80 80),Z988,Z988⟩,⟨Z1821,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1821,Z1821⟩,(R (R u56 (R Z2866 u40 40) 56) u64 64),Z4564⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5142,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u8 Z1209 8),Z6823,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2183 u108 108),(R Z7776 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3393⟩,⟨⟨Z483,Z5475,Z483,Z483⟩,⟨Z1415,(R Z7131 u7 7),Z1415,Z1415⟩,(R u127 (R u109 Z2411 109) 127),Z3680⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5990,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u92 92),(R (R Z7419 u16 16) u80 80),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u113 Z2603 113),Z4142⟩,⟨⟨Z1005,(R Z6450 u92 92),Z1005,Z1005⟩,⟨Z1857,(R Z7517 u92 92),Z1857,Z1857⟩,(R u124 Z2988 124),(R Z4946 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20074 ok20074)
