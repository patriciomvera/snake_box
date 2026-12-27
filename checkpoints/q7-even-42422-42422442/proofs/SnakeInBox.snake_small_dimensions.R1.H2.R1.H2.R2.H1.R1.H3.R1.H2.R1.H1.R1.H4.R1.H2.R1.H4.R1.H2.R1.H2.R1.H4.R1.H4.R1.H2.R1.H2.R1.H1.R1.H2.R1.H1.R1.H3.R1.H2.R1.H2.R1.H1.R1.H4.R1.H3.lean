import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s25886 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783705505234534416) (lf 57349) (lf 57349)) (node (lf 59926672416781) (lf 1130531059214909452) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 78074452492296) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664527037) (lf 118759604551736) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 13490004103) (lf 1135017067863932958) (lf 13490004103) (lf 13490004103)) (node (lf 134702591025301) (lf 882790749182656534) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401673) (lf 1153052355618258952) (lf 5973401673) (lf 5973401673)) (node (lf 3178801) (lf 8560181053094384680996) (lf 3178801) (lf 3178801))) (node (node (lf 9731948680) (lf 7379562419573154644020) (lf 9731948680) (lf 9731948680)) (node (lf 2056347) (lf 882796796832153638) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 127552879132686) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 1153055658313941062) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 15034122318) (lf 352291) (lf 352291)) (node (lf 125907571875973) (lf 1130537660042870852) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943791) (lf 107762206408726) (lf 16040943791) (lf 16040943791)) (lf 900825483422752832))) (node (node (node (lf 1597587) (lf 7896071233846752313360) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 1130493675953225742) (lf 1433647) (lf 1433647)) (node (lf 1513254010252492816) (lf 101164197019656) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3195139) (lf 13288210502) (lf 3195139) (lf 3195139))) (node (node (lf 95117487743115) (lf 783720898397323308) (lf 95117487743115) (lf 95117487743115)) (node (lf 93696104703966975552176150) (lf 11141341222) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056403) (lf 90169349013516) (lf 2056403) (lf 2056403)) (node (lf 3375425) (lf 972878680487821360) (lf 3375425) (lf 3375425))) (node (node (lf 116560313360516) (lf 7379562420672666271798) (lf 116560313360516) (lf 116560313360516)) (node (lf 4362592311) (lf 1130538757541249062) (lf 4362592311) (lf 4362592311)) (node (lf 16577798375) (lf 9076689875064563744782) (lf 16577798375) (lf 16577798375)) (node (lf 774708756708950046) (lf 1153055660595642472) (lf 774708756708950046) (lf 774708756708950046))) (node (node (lf 99517413499013) (lf 738675560167014408) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575462789314) (lf 1130537660177088582) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577880275) (lf 9076626829067826954262) (lf 16577880275) (lf 16577880275)) (lf 123158724673603))) (node (node (node (lf 13221568645) (lf 138548129415184) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260750) (lf 1098963530759962638) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098997070630109380) (lf 1153012773199069192) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162383) (lf 129756868477016) (lf 3162383) (lf 3162383))) (node (node (lf 43433863667727) (lf 1008916279237083180) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655861) (lf 15838961772) (lf 3825655861) (lf 3825655861)) (node (lf 876647) (lf 738667310071709708) (lf 876647) (lf 876647)) (node (lf 3342663) (lf 1153029269094957112) (lf 3342663) (lf 3342663))) (node (node (lf 963857191810515078) (lf 7896107289032050409536) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581121) (lf 138004682096688) (lf 1581121) (lf 1581121)) (node (lf 1908965) (lf 9932767252) (lf 1908965) (lf 1908965)) (lf 900814494413422636)) (node (node (lf 8486322024707295297670) (lf 1130531058946473992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 17181139024) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023543) (lf 11006509092) (lf 2023543) (lf 2023543)) (lf 15033024579))) (node (node (node (lf 4765048839) (lf 954862087652671518) (lf 4765048839) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 891797948303196180) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881991) (lf 1153030365385375752) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178789) (lf 17181868148) (lf 3178789) (lf 3178789))) (node (node (lf 1187857) (lf 864786791201767470) (lf 1187857) (lf 1187857)) (node (lf 516147) (lf 972867689868099620) (lf 516147) (lf 516147)) (node (lf 7315726437) (lf 8707908114877520871436) (lf 7315726437) (lf 7315726437)) (node (lf 3178857) (lf 1153040265016705092) (lf 3178857) (lf 3178857))) (node (node (lf 1269907) (lf 138552156946504) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 1130537659237564472) (lf 581699) (lf 581699)) (node (lf 15906726061) (lf 1153022669609173012) (lf 15906726061) (lf 15906726061)) (lf 138550143377454)) (node (node (lf 1400875) (lf 738675560435449868) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 140753058881640) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986913369) (lf 135251071254566) (lf 7986913369) (lf 7986913369)) (lf 7084261372214724771856)))) (node (node (node (node (lf 1138821) (lf 7379508356586416799760) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 1130534357749841932) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062962225558880396) (lf 7231790284410349322248) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153060609606910140) (lf 134152767569976) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 13490069641) (lf 138552156602398) (lf 13490069641) (lf 13490069641)) (node (lf 9002857885867424759972) (lf 85222218137622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509781) (lf 78074720927756) (lf 123709622509781) (lf 123709622509781)) (node (lf 3391797) (lf 1153049058962374692) (lf 3391797) (lf 3391797))) (node (node (lf 10134659219) (lf 1135012671293751348) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 91269867634726) (lf 4362575917) (lf 4362575917)) (node (lf 9003074085041038983332) (lf 17181032462) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408255) (lf 1108004263508508752) (lf 3408255) (lf 3408255))) (node (node (lf 1400995) (lf 16913268814) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 140754334285892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17248936173) (lf 127553416003606) (lf 17248936173) (lf 17248936173)) (lf 123158187761728))) (node (node (node (lf 1409359877) (lf 900799095546380304) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 882790748645785614) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 118756383326216) (lf 14295916691) (lf 14295916691)) (node (lf 3482023) (lf 130855172161606) (lf 3482023) (lf 3482023))) (node (node (lf 112711552868493) (lf 7896017206044386557996) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669479) (lf 12349300792) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126021966727823514) (lf 107761535320076) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3506497) (lf 972885277557686320) (lf 3506497) (lf 3506497))) (node (node (lf 5838725143) (lf 900819986267308086) (lf 5838725143) (lf 5838725143)) (node (lf 4228309039) (lf 138001863180336) (lf 4228309039) (lf 4228309039)) (node (lf 16040911047) (lf 8781623034677966864398) (lf 16040911047) (lf 16040911047)) (lf 864780749256523806)) (node (node (lf 10846928735012479320070) (lf 85221278351368) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035945575395639430) (lf 118757658394704) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1675403390463279156) (lf 1153030366324899862) (lf 1675403390463279156) (lf 1675403390463279156)) (lf 13691805774))) (node (node (node (lf 11074183301) (lf 138553498664976) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622097) (lf 698140415546802196) (lf 35737416622097) (lf 35737416622097)) (node (lf 1761367) (lf 7305793433487435923464) (lf 1761367) (lf 1761367)) (node (lf 3375385) (lf 129757942218856) (lf 3375385) (lf 3375385))) (node (node (lf 96216999387275) (lf 963882481986748460) (lf 96216999387275) (lf 96216999387275)) (node (lf 466999) (lf 16510050422) (lf 466999) (lf 466999)) (node (lf 1925349) (lf 76971183046668) (lf 1925349) (lf 1925349)) (node (lf 3178833) (lf 891820483728162884) (lf 3178833) (lf 3178833))) (node (node (lf 1543675913) (lf 116561118085184) (lf 1543675913) (lf 1543675913)) (node (lf 1441187619047702576) (lf 138005219033136) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040960235) (lf 130851816718356) (lf 16040960235) (lf 16040960235)) (lf 963864889196724268)) (node (node (lf 12416508041) (lf 1130534357481406472) (lf 12416508041) (lf 12416508041)) (node (lf 48933166948361) (lf 1130534362850115672) (lf 48933166948361) (lf 48933166948361)) (node (lf 974903) (lf 130852890460196) (lf 974903) (lf 974903)) (lf 16913170595))) (node (node (node (lf 13355786375) (lf 954863187164315678) (lf 13355786375) (lf 13355786375)) (node (lf 31339638464533) (lf 1044920335634071572) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 1107960283043332104) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326245) (lf 882795691481890852) (lf 3326245) (lf 3326245))) (node (node (lf 26939175854089) (lf 900815588220796974) (lf 26939175854089) (lf 26939175854089)) (node (lf 1548459) (lf 1062939682415673380) (lf 1548459) (lf 1548459)) (node (lf 7852630117) (lf 7305586271203111387150) (lf 7852630117) (lf 7852630117)) (node (lf 3195245) (lf 1044943972181082182) (lf 3195245) (lf 3195245))) (node (node (lf 1288063580368977934) (lf 138552693817416) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1728707) (lf 891820488761327684) (lf 1728707) (lf 1728707)) (node (lf 15906676909) (lf 1153029266679037972) (lf 15906676909) (lf 15906676909)) (lf 963869287243235380)) (node (node (lf 11611234443) (lf 137998104920076) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 1130537662861443182) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852597337) (lf 13288128560) (lf 7852597337) (lf 7852597337)) (lf 1008893187613507600)))) (node (node (node (node (lf 1138823) (lf 1135006071807967248) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 1130538755796418572) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 82472499068936) (lf 61028331806735) (lf 61028331806735)) (node (lf 210014640652350) (lf 13153992772) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 9597722763) (lf 138549068939294) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424645268) (lf 1130531059885998102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374647496) (lf 81373255860236) (lf 119311374647496) (lf 119311374647496)) (node (lf 3408183) (lf 1153030367398641702) (lf 3408183) (lf 3408183))) (node (node (lf 1220629) (lf 1135017069340327988) (lf 1220629) (lf 1220629)) (node (lf 499757) (lf 1044926383417786406) (lf 499757) (lf 499757)) (node (lf 7047274567) (lf 8560027918612425900046) (lf 7047274567) (lf 7047274567)) (node (lf 3539327) (lf 140753058463824) (lf 3539327) (lf 3539327))) (node (node (lf 10773348927599370608674) (lf 138553499238486) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630279) (lf 1130522267014070342) (lf 1630279) (lf 1630279)) (node (lf 15973843176) (lf 135249997512726) (lf 15973843176) (lf 15973843176)) (lf 112163609141320))) (node (node (node (lf 2483134469) (lf 112159850348560) (lf 2483134469) (lf 2483134469)) (node (lf 96218744414351) (lf 137998239399950) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 134149546344456) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3178761) (lf 14496235600) (lf 3178761) (lf 3178761))) (node (node (lf 7527046280383705464964) (lf 1008906383632285740) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010591510958326464662) (lf 13288824902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345490649) (lf 127552744914956) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195205) (lf 140750776483888) (lf 3195205) (lf 3195205))) (node (node (lf 100615985488019) (lf 963882482657837110) (lf 100615985488019) (lf 100615985488019)) (node (lf 516143) (lf 16844980272) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 1153049057485979662) (lf 15503777959) (lf 15503777959)) (lf 112163273555998)) (node (node (lf 12282355879) (lf 882790748243132424) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 129752774836304) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104664461525) (lf 8707908120375079010326) (lf 139104664461525) (lf 139104664461525)) (lf 117661435977814))) (node (node (node (lf 1006706695) (lf 954857689606094878) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 738675560972320788) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 8707745983091911983112) (lf 65426780905495) (lf 65426780905495)) (node (lf 3391773) (lf 130857722298476) (lf 3391773) (lf 3391773))) (node (node (lf 96217938911371) (lf 123159530799148) (lf 96217938911371) (lf 96217938911371)) (node (lf 532537) (lf 747687708499165220) (lf 532537) (lf 532537)) (node (lf 1990887) (lf 828739302619283468) (lf 1990887) (lf 1990887)) (node (lf 3359063) (lf 972885277557784644) (lf 3359063) (lf 3359063))) (node (node (lf 3825377289) (lf 123159530963008) (lf 3825377289) (lf 3825377289)) (node (lf 141300197728441) (lf 1130512370469748792) (lf 141300197728441) (lf 141300197728441)) (node (lf 9224444023324234301610) (lf 7305649324896429572116) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 864786796906020910)) (node (node (lf 15637880997) (lf 1130538755527983112) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874249) (lf 1062977065811017832) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805189939383) (lf 11140464678) (lf 135805189939383) (lf 135805189939383)) (lf 138552827732054))) (node (node (node (lf 11208417415) (lf 954868684722536478) (lf 11208417415) (lf 11208417415)) (node (lf 93089501971846011145191444) (lf 1130537656821645332) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976533143) (lf 8781623031379431981064) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309863) (lf 7305739405685070168100) (lf 3309863) (lf 3309863))) (node (node (lf 44531361882121) (lf 123156979892270) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564843) (lf 1098968479434702884) (lf 1564843) (lf 1564843)) (node (lf 7852564517) (lf 90169483231246) (lf 7852564517) (lf 7852564517)) (node (lf 3342703) (lf 8560262136579375169606) (lf 3342703) (lf 3342703))) (node (node (lf 122606218043535) (lf 15034056782) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953940559313576148996) (lf 972885282054144068) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307497500845) (lf 8707908119275567382548) (lf 130307497500845) (lf 130307497500845)) (lf 864791194952532022)) (node (node (lf 8633859947400709554314) (lf 1130511268005314572) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258696) (lf 1130538762775740532) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1693418338862825528) (lf 15838576688) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 7084324422609508073488)))) (node (node (node (node (lf 1204363) (lf 1135007171319611408) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 1130485979371716622) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523123217) (lf 1153003977105915912) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248821441) (lf 130855037943876) (lf 17248821441) (lf 17248821441))) (node (node (lf 7453250302387237781643) (lf 1008923974879068190) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65425170161703) (lf 1130538756467507222) (lf 65425170161703) (lf 65425170161703)) (node (lf 1827019) (lf 675616913140924428) (lf 1827019) (lf 1827019)) (node (lf 3440955) (lf 9002983976757023670310) (lf 3440955) (lf 3440955))) (node (node (lf 116558232961156) (lf 123159530864692) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685058221) (lf 1071947981182058534) (lf 12685058221) (lf 12685058221)) (node (lf 7986798663) (lf 140747018207246) (lf 7986798663) (lf 7986798663)) (node (lf 864780748316999696) (lf 8707908156658962727000) (lf 864780748316999696) (lf 864780748316999696))) (node (node (lf 11611185285) (lf 1130481580922486792) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821732469624815622) (lf 1130533262130511942) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852679219) (lf 7305649325995941199894) (lf 7852679219) (lf 7852679219)) (lf 109964249645128))) (node (node (node (lf 4630814725) (lf 138552156487696) (lf 4630814725) (lf 4630814725)) (node (lf 131404458745999) (lf 1062934733740933134) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704738771141) (lf 1153011673687425032) (lf 134704738771141) (lf 134704738771141)) (node (lf 3326217) (lf 16375513168) (lf 3326217) (lf 3326217))) (node (node (lf 1171471) (lf 918844286689673260) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 14496784472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17181712606) (lf 17181016076) (lf 17181712606) (lf 17181712606)) (node (lf 3162439) (lf 1044953867785797680) (lf 3162439) (lf 3162439))) (node (node (lf 118208171532423) (lf 123159530881078) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575583) (lf 138004279394352) (lf 12953575583) (lf 12953575583)) (node (lf 1621353597059760200) (lf 9932505108) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 783720904101576748)) (node (node (lf 15503646887) (lf 85221278613512) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 134150821412944) (lf 44535120453641) (lf 44535120453641)) (node (lf 1135041812513980596) (lf 11006246948) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 16913105059))) (node (node (node (lf 2617368583) (lf 783713201815928862) (lf 2617368583) (lf 2617368583)) (node (lf 16308936883) (lf 137998641790996) (lf 16308936883) (lf 16308936883)) (node (lf 12618104419557713690646) (lf 7969885227341442498568) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3359007) (lf 134156391448686) (lf 3359007) (lf 3359007))) (node (node (lf 783705509597364358) (lf 1008905284254859310) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12953526453) (lf 1130504672546062372) (lf 12953526453) (lf 12953526453)) (node (lf 1925283) (lf 8707754992490189996044) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 140750642348100) (lf 3318163) (lf 3318163))) (node (node (lf 1261056277933637652) (lf 138553499058240) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 140750441922748) (lf 1130531062167699512) (lf 140750441922748) (lf 140750441922748)) (node (lf 200118431989804) (lf 891794094777827348) (lf 200118431989804) (lf 200118431989804)) (lf 112163273687086)) (node (node (lf 127555698213028) (lf 1130484879725854732) (lf 127555698213028) (lf 127555698213028)) (node (lf 128106595147973) (lf 1099005862830047336) (lf 128106595147973) (lf 128106595147973)) (node (lf 1112522164304265398) (lf 118758396592166) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 16913268931))) (node (node (node (lf 4899086345) (lf 900806792127774750) (lf 4899086345) (lf 4899086345)) (node (lf 134702591025331) (lf 747682760361295894) (lf 134702591025331) (lf 134702591025331)) (node (lf 8191327264458147414166) (lf 1153049057083326472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3457325) (lf 8560172045895129923620) (lf 3457325) (lf 3457325))) (node (node (lf 79724190736521) (lf 138553498910766) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466523) (lf 140748495478820) (lf 1466523) (lf 1466523)) (node (lf 15638241477) (lf 107761669537806) (lf 15638241477) (lf 15638241477)) (node (lf 3375481) (lf 8707908146763358076998) (lf 3375481) (lf 3375481))) (node (node (lf 999903581552459918) (lf 123159665279062) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125907840344261) (lf 1130533261996294212) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449960495) (lf 90170020102166) (lf 7449960495) (lf 7449960495)) (lf 963870386754863158)) (node (node (lf 59926672416811) (lf 137998105182220) (lf 59926672416811) (lf 59926672416811)) (node (lf 1053954476615417994) (lf 630578719991365640) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2072827) (lf 2097200) (lf 2072827) (lf 2072827)) (lf 1008900884195016720))))) (node (node (node (node (node (lf 90117) (lf 7895990169053459496976) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 1062934733606715404) (lf 59926403915789) (lf 59926403915789)) (node (lf 129756131049668) (lf 8707502788712033533960) (lf 129756131049668) (lf 129756131049668)) (node (lf 1153060609606975724) (lf 127555697705016) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 9731907717) (lf 116561924046878) (lf 9731907717) (lf 9731907717)) (node (lf 134702859460757) (lf 1130511268676403222) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973401673) (lf 1153055654153191432) (lf 5973401673) (lf 5973401673)) (node (lf 3211569) (lf 8707755005684329529380) (lf 3211569) (lf 3211569))) (node (node (lf 9731932296) (lf 864790089736650804) (lf 9731932296) (lf 9731932296)) (node (lf 9224227824150015983770) (lf 1130511269750145062) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 129751902421006) (lf 16443547845) (lf 16443547845)) (node (lf 3416479) (lf 1153056757825585222) (lf 3416479) (lf 3416479))) (node (node (lf 417827) (lf 16913170510) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 1107993270875504708) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911023) (lf 108861718052886) (lf 16040911023) (lf 16040911023)) (lf 963875884313002048))) (node (node (node (lf 7158066364012550996100) (lf 1008911879311458320) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 747682759824424974) (lf 26941189316623) (lf 26941189316623)) (node (lf 184723389874192) (lf 107761266884616) (lf 184723389874192) (lf 184723389874192)) (node (lf 3219847) (lf 118760544075846) (lf 3219847) (lf 3219847))) (node (node (lf 112709673787531) (lf 1008901985585709100) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407757334) (lf 16845684774) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 91268860657676) (lf 1728667) (lf 1728667)) (node (lf 3408193) (lf 1044936275599491120) (lf 3408193) (lf 3408193))) (node (node (lf 1237015) (lf 7896071254737473241142) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 140748629696550) (lf 4362592303) (lf 4362592303)) (node (lf 15638257863) (lf 1153030365788028942) (lf 15638257863) (lf 15638257863)) (node (lf 783715955963707422) (lf 1153056760107286632) (lf 783715955963707422) (lf 783715955963707422))) (node (node (lf 125906229502117) (lf 1130493675550572552) (lf 125906229502117) (lf 125906229502117)) (node (lf 963880284776317062) (lf 1107994370387132486) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577880243) (lf 1153022669743390742) (lf 16577880243) (lf 16577880243)) (lf 138551887462467))) (node (node (node (lf 10000375941) (lf 138552693358608) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 1107970730014720014) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 972894631594852500) (lf 972852292208689160) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3211535) (lf 130856380121176) (lf 3211535) (lf 3211535))) (node (node (lf 81604190059559036492267526) (lf 1135017068803457068) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3825655861) (lf 15973179502) (lf 3825655861) (lf 3825655861)) (node (lf 843843) (lf 9002749775282748817420) (lf 843843) (lf 843843)) (node (lf 3375433) (lf 1153030368606601272) (lf 3375433) (lf 3375433))) (node (node (lf 963870386419851410) (lf 1008916280579260480) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11806208975238779568176) (lf 134150821412912) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241481) (lf 118757188632596) (lf 15638241481) (lf 15638241481)) (lf 112161730093100)) (node (node (lf 12416508069) (lf 1062934733338279944) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874309) (lf 1044953871208480856) (lf 57729796874309) (lf 57729796874309)) (node (lf 974963) (lf 118758262374436) (lf 974963) (lf 974963)) (lf 117661971955779))) (node (node (node (lf 9597689991) (lf 1008905283181117470) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 1130512368053829652) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 972852292208951304) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195173) (lf 17181884534) (lf 3195173) (lf 3195173))) (node (node (lf 9346855575561) (lf 1008911881324724270) (lf 9346855575561) (lf 9346855575561)) (node (lf 1414164371881738282) (lf 1130522264732368932) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 7852597349) (lf 1153049057351761932) (lf 7852597349) (lf 7852597349)) (node (lf 3211625) (lf 8707908145663846449220) (lf 3211625) (lf 3211625))) (node (node (lf 1269899) (lf 963880277192065096) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 1130538758749208632) (lf 1614019) (lf 1614019)) (node (lf 130307900154029) (lf 7305793440084505690132) (lf 130307900154029) (lf 130307900154029)) (lf 819754099167117364)) (node (node (lf 3154485291) (lf 1130493675819008012) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 1130534364192292972) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986913337) (lf 17181229094) (lf 7986913337) (lf 7986913337)) (lf 7379409277394614468624)))) (node (node (node (node (lf 1204357) (lf 918833289694183440) (lf 1204357) (lf 1204357)) (node (lf 130303739125925) (lf 1098963530625744908) (lf 130303739125925) (lf 130303739125925)) (node (lf 129756131000460) (lf 7305577260705321746440) (lf 129756131000460) (lf 129756131000460)) (node (lf 1139548161054703804) (lf 135252279214136) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 900799099506311300) (lf 116558836383774) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9002857885867424759956) (lf 972862741730230294) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764553) (lf 6789041407241773760524) (lf 119311441764553) (lf 119311441764553)) (node (lf 3424565) (lf 7969822193439333613606) (lf 3424565) (lf 3424565))) (node (node (lf 12013723795) (lf 918844287226544180) (lf 12013723795) (lf 12013723795)) (node (lf 532541) (lf 137999850012710) (lf 532541) (lf 532541)) (node (lf 1892455) (lf 6125057700878335901710) (lf 1892455) (lf 1892455)) (node (lf 3441023) (lf 140751984590928) (lf 3441023) (lf 3441023))) (node (node (lf 1466531) (lf 123159665344598) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 108862053679174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17248936169) (lf 129752439291926) (lf 17248936169) (lf 17248936169)) (lf 123158390112320))) (node (node (node (lf 2483101701) (lf 7896107262643771342864) (lf 2483101701) (lf 2483101701)) (node (lf 91276186993368266130636814) (lf 891797947900542990) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309215443) (lf 127552476479496) (lf 16309215443) (lf 16309215443)) (node (lf 3514795) (lf 134153707094086) (lf 3514795) (lf 3514795))) (node (node (lf 112711552835717) (lf 1008905284120641580) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802102669463) (lf 16845832248) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321431) (lf 108861046964236) (lf 15101321431) (lf 15101321431)) (node (lf 3522881) (lf 1098986069003108400) (lf 3522881) (lf 3522881))) (node (node (lf 5838921751) (lf 7896107283534492270646) (lf 5838921751) (lf 5838921751)) (node (lf 4228309023) (lf 108862053597232) (lf 4228309023) (lf 4228309023)) (node (lf 16040911015) (lf 9076770939857856561166) (lf 16040911015) (lf 16040911015)) (lf 864777994370547742)) (node (node (lf 10847144912193109418018) (lf 137997836484616) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1646665) (lf 138003205521488) (lf 1646665) (lf 1646665)) (node (lf 139104664576213) (lf 972859988790345750) (lf 139104664576213) (lf 139104664576213)) (lf 14228750403))) (node (node (node (lf 13221666949) (lf 6420241643651337650206) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605713) (lf 1130485979774369812) (lf 35737416605713) (lf 35737416605713)) (node (lf 65426915254343) (lf 882780299124572168) (lf 65426915254343) (lf 65426915254343)) (node (lf 3424537) (lf 134155988795496) (lf 3424537) (lf 3424537))) (node (node (lf 87420906365063) (lf 123158993928236) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362543157) (lf 16846340214) (lf 4362543157) (lf 4362543157)) (node (lf 1990885) (lf 972854491231944716) (lf 1990885) (lf 1990885)) (node (lf 3211601) (lf 7969885260326791331908) (lf 3211601) (lf 3211601))) (node (node (lf 3825393685) (lf 123158187851840) (lf 3825393685) (lf 3825393685)) (node (lf 1441187619047669808) (lf 882806692436803640) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906726091) (lf 135249863294996) (lf 15906726091) (lf 15906726091)) (lf 138550009159724)) (node (node (lf 15637880999) (lf 1098963530357309448) (lf 15637880999) (lf 15637880999)) (node (lf 57729259970569) (lf 1130537661385048152) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986667575) (lf 134151425392676) (lf 7986667575) (lf 7986667575)) (lf 16913170499))) (node (node (node (lf 10134610055) (lf 1008906382692761630) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864357) (lf 1130531059751780372) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 140746615816200) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162407) (lf 891802890870849572) (lf 3162407) (lf 3162407))) (node (node (lf 44531361898505) (lf 1008916279371300910) (lf 44531361898505) (lf 44531361898505)) (node (lf 1548443) (lf 1130533259848810532) (lf 1548443) (lf 1548443)) (node (lf 7315693637) (lf 675618014800035854) (lf 7315693637) (lf 7315693637)) (node (lf 3244397) (lf 1062958370958999622) (lf 3244397) (lf 3244397))) (node (node (lf 157234323775510) (lf 1008923977697640520) (lf 157234323775510) (lf 157234323775510)) (node (lf 1613893) (lf 1130512371275055172) (lf 1613893) (lf 1613893)) (node (lf 16980484301) (lf 891794095449096212) (lf 16980484301) (lf 16980484301)) (lf 123157383241780)) (node (node (lf 15772000427) (lf 828747552983023628) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258756) (lf 1108016360619688046) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7852597305) (lf 655408) (lf 7852597305) (lf 7852597305)) (lf 6420241635954756255760)))) (node (node (node (node (lf 1204359) (lf 918834389205827600) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 140747891376140) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197523471) (lf 6124994647185017716744) (lf 61028197523471) (lf 61028197523471)) (node (lf 17249050849) (lf 118760409858116) (lf 17249050849) (lf 17249050849))) (node (node (lf 13624254603) (lf 963886879093735454) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 1130533258909286422) (lf 1499191) (lf 1499191)) (node (lf 123159866687688) (lf 6124985642184786214924) (lf 123159866687688) (lf 123159866687688)) (node (lf 3424567) (lf 972868784883367974) (lf 3424567) (lf 3424567))) (node (node (lf 434197) (lf 123158993993780) (lf 434197) (lf 434197)) (node (lf 12953559221) (lf 1130531060959739942) (lf 12953559221) (lf 12953559221)) (node (lf 7047274535) (lf 8781388847497343172622) (lf 7047274535) (lf 7047274535)) (node (lf 774708755769425936) (lf 140753326932048) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 10773348923200854310916) (lf 698134917183275016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47834058006599) (lf 1044943975603830854) (lf 47834058006599) (lf 47834058006599)) (node (lf 17181819116) (lf 17181098006) (lf 17181819116) (lf 17181819116)) (lf 112163608395843))) (node (node (node (lf 4630618117) (lf 116561923932176) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 972862741193359374) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307530437) (lf 135249057988616) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211529) (lf 15570108496) (lf 3211529) (lf 3211529))) (node (node (lf 918828891648401546) (lf 918839888643096620) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361651925158) (lf 16845946950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589668568) (lf 129751768203276) (lf 140752589668568) (lf 140752589668568)) (node (lf 3227973) (lf 118753162035248) (lf 3227973) (lf 3227973))) (node (node (lf 118208171532435) (lf 123158994010166) (lf 118208171532435) (lf 118208171532435)) (node (lf 516127) (lf 118757658394672) (lf 516127) (lf 516127)) (node (lf 9076870068535266164902) (lf 1153003977911222292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 123155906060318)) (node (node (lf 11745419399) (lf 1130511267736879112) (lf 11745419399) (lf 11745419399)) (node (lf 40136939708425) (lf 138004547862608) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104664461493) (lf 1153049058022850582) (lf 139104664461493) (lf 139104664461493)) (lf 15034056867))) (node (node (node (lf 1543577607) (lf 7895981169550786134046) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 1130493676355878932) (lf 3691421747) (lf 3691421747)) (node (lf 1540295949653041222) (lf 8781532959386884407304) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 3440925) (lf 134156257230956) (lf 3440925) (lf 3440925))) (node (node (lf 96217938911367) (lf 1008923975818592300) (lf 96217938911367) (lf 96217938911367)) (node (lf 106115288719541) (lf 1130494776941264932) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892547) (lf 8707691942095406694412) (lf 1892547) (lf 1892547)) (node (lf 3424599) (lf 1044942872669454404) (lf 3424599) (lf 3424599))) (node (node (lf 5972860937) (lf 138552693751872) (lf 5972860937) (lf 5972860937)) (node (lf 106115624304824) (lf 101165472284728) (lf 106115624304824) (lf 106115624304824)) (node (lf 1941613) (lf 8707601874500905631764) (lf 1941613) (lf 1941613)) (lf 900815593925050414)) (node (node (lf 15637717129) (lf 140747891343368) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745161) (lf 1130533264412213352) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805928259798) (lf 101166210285606) (lf 135805928259798) (lf 135805928259798)) (lf 138552827101251))) (node (node (node (lf 13355901063) (lf 1008911880250982430) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337364) (lf 1130538756333289492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068439) (lf 1153040260990173192) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326247) (lf 8707691955289546227748) (lf 3326247) (lf 3326247))) (node (node (lf 44533509398541) (lf 123159530815534) (lf 44533509398541) (lf 44533509398541)) (node (lf 1564827) (lf 1130537657895387172) (lf 1564827) (lf 1564827)) (node (lf 6778560549) (lf 91268994875406) (lf 6778560549) (lf 6778560549)) (node (lf 3482023) (lf 8781623065464292442182) (lf 3482023) (lf 3482023))) (node (node (lf 855771350710796430) (lf 16913104974) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940559313576148996) (lf 1130522266879852612) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104127393965) (lf 1153049057888632852) (lf 139104127393965) (lf 139104127393965)) (lf 900819985864613942)) (node (node (lf 1417261) (lf 891797947766325260) (lf 1417261) (lf 1417261)) (node (lf 1044953874296242312) (lf 140753998405750) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1693418338862694456) (lf 15972810800) (lf 1693418338862694456) (lf 1693418338862694456)) (lf 918828891647606800)))) (node (node (node (node (lf 1335435) (lf 7379562399781945344016) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674252) (lf 10403037198) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 184723389923400) (lf 90169080578056) (lf 184723389923400) (lf 184723389923400)) (node (lf 141304157438144) (lf 134153572876356) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1155085) (lf 1135024764445442078) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 140747891458070) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 7231799293808627335180) (lf 2056415) (lf 2056415)) (node (lf 3506491) (lf 9076770953051996094502) (lf 3506491) (lf 3506491))) (node (node (lf 116560313360530) (lf 1008923976355463220) (lf 116560313360530) (lf 116560313360530)) (node (lf 16980091061) (lf 1098969578946330662) (lf 16980091061) (lf 16980091061)) (node (lf 7986798631) (lf 828740402130911246) (lf 7986798631) (lf 7986798631)) (node (lf 112163273441296) (lf 1153049062452035672) (lf 112163273441296) (lf 112163273441296))) (node (node (lf 15369347237) (lf 1130484879457419272) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768159698950) (lf 1071965573368102982) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577896691) (lf 8560027923010472411158) (lf 16577896691) (lf 16577896691)) (lf 116561654906947))) (node (node (node (lf 9463472261) (lf 116557896859664) (lf 9463472261) (lf 9463472261)) (node (lf 855780147877691534) (lf 1130533258372415502) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307415701) (lf 7305658325498614562824) (lf 119311307415701) (lf 119311307415701)) (node (lf 3522827) (lf 16509747280) (lf 3522827) (lf 3522827))) (node (node (lf 25840603766799) (lf 900814488709169196) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653868811560468630) (lf 16846094424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17181712600) (lf 738667307924226060) (lf 17181712600) (lf 17181712600)) (node (lf 3211591) (lf 1098997064119550000) (lf 3211591) (lf 3211591))) (node (node (lf 118209782210711) (lf 1008923976489680950) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 129752774836272) (lf 12819292335) (lf 12819292335)) (node (lf 15638257865) (lf 101165002326036) (lf 15638257865) (lf 15638257865)) (lf 810742501865848876)) (node (node (lf 15503515783) (lf 137997836746760) (lf 15503515783) (lf 15503515783)) (node (lf 57730333745223) (lf 138005084799056) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135041812513849524) (lf 101166076067876) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 16913104963))) (node (node (node (lf 4764852231) (lf 954858789117739038) (lf 4764852231) (lf 4764852231)) (node (lf 12282388627) (lf 1130504671472320532) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 8560181037701221892104) (lf 119311441748167) (lf 119311441748167)) (node (lf 3408159) (lf 135255903092846) (lf 3408159) (lf 3408159))) (node (node (lf 783713206245908618) (lf 7084369475098456277038) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 105565532897460) (lf 882795697320525860) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990819) (lf 972854491232206860) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 8560262135479863541828) (lf 3514795) (lf 3514795))) (node (node (lf 1261056277933637640) (lf 116561924390984) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 140750441922744) (lf 1071957876786708536) (lf 140750441922744) (lf 140750441922744)) (node (lf 200118431940652) (lf 81369229557780) (lf 200118431940652) (lf 200118431940652)) (lf 95668451000366)) (node (node (lf 127554490237064) (lf 698140415009931276) (lf 127554490237064) (lf 127554490237064)) (node (lf 110514274869385) (lf 1130537662458789992) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805122822326) (lf 127554489745446) (lf 135805122822326) (lf 135805122822326)) (lf 6346391609265000529936))) (node (node (node (lf 9740205138888510980100) (lf 954873082769113118) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103916265447573) (lf 85222217875478) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 8781713103371979554824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3359023) (lf 9002893903664964468772) (lf 3359023) (lf 3359023))) (node (node (lf 79724123619464) (lf 7084369478396991160372) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056371) (lf 91269867372582) (lf 2056371) (lf 2056371)) (node (lf 15638241445) (lf 108861181181966) (lf 15638241445) (lf 15638241445)) (node (lf 3424633) (lf 9003056051943247773766) (lf 3424633) (lf 3424633))) (node (node (lf 8191210140077751713934) (lf 138552828067926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 1071964473856475204) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927727) (lf 91269531746326) (lf 7449927727) (lf 7449927727)) (lf 963877534855512118)) (node (node (lf 24741897609229) (lf 972862741059141644) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 7969624018563054534664) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056435) (lf 107764488110136) (lf 2056435) (lf 2056435)) (lf 1135001673761390608))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008901983706660880) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90671650296583557193433100) (lf 1130533258238197772) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 112713499443340) (lf 1152999579059339272) (lf 112713499443340) (lf 112713499443340)) (node (lf 9445872513900345131196) (lf 129754720993336) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 110510650499205) (lf 963882481047224350) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702322458773) (lf 891797948437413910) (lf 134702322458773) (lf 134702322458773)) (node (lf 729175) (lf 1153056753664835592) (lf 729175) (lf 729175)) (node (lf 3244337) (lf 1153030367264423972) (lf 3244337) (lf 3244337))) (node (node (lf 1204243) (lf 7896071253637961613364) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 891803996086911014) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 130851414065166) (lf 16443547813) (lf 16443547813)) (node (lf 3359103) (lf 1044953867785797712) (lf 3359103) (lf 3359103))) (node (node (lf 1351843) (lf 123159664312398) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 1130538759554515012) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407344877742) (lf 10066984982) (lf 131407344877742) (lf 131407344877742)) (lf 963875879145463872))) (node (node (node (lf 1089541) (lf 1135012668877832208) (lf 1089541) (lf 1089541)) (node (lf 61026184060967) (lf 1130494775464869902) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 108860778528776) (lf 14430150867) (lf 14430150867)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935))) (node (node (lf 95117487743109) (lf 1135002775152082988) (lf 95117487743109) (lf 95117487743109)) (node (lf 135802505339063) (lf 1269808) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056395) (lf 9395634188) (lf 2056395) (lf 2056395)) (node (lf 3440961) (lf 1062950674377408560) (lf 3440961) (lf 3440961))) (node (node (lf 2080563219) (lf 1008911881861595190) (lf 2080563219) (lf 2080563219)) (node (lf 4362592287) (lf 138001057775664) (lf 4362592287) (lf 4362592287)) (node (lf 15638257831) (lf 972855590743834638) (lf 15638257831) (lf 15638257831)) (node (lf 810737553727979550) (lf 1153056760912593012) (lf 810737553727979550) (lf 810737553727979550))) (node (node (lf 8412526040113556504708) (lf 747682759421771784) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 1130538759688732742) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9224480056519836713138) (lf 8707745990788493377558) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 138551888470088))) (node (node (node (lf 11074117765) (lf 1008923973939544080) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622125) (lf 1130538755930636302) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098997070630109332) (lf 140746615554056) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244303) (lf 135254426697816) (lf 3244303) (lf 3244303))) (node (node (lf 81605370723237347941498886) (lf 112161729396780) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4362543159) (lf 16846274670) (lf 4362543159) (lf 4362543159)) (node (lf 106994141370981130044981282) (lf 828739301008605196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457359) (lf 140749837041720) (lf 3457359) (lf 3457359))) (node (node (lf 963870385950048390) (lf 1135017070145634368) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806208975238779568176) (lf 138005084799024) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908937) (lf 127553281785876) (lf 1908937) (lf 1908937)) (lf 112163273670700)) (node (node (lf 11208532105) (lf 1130533257969762312) (lf 11208532105) (lf 11208532105)) (node (lf 44535120437257) (lf 1130533263338471512) (lf 44535120437257) (lf 44535120437257)) (node (lf 974951) (lf 127554355527716) (lf 974951) (lf 974951)) (lf 15034122403))) (node (node (node (lf 10134560903) (lf 7379517371482252951582) (lf 10134560903) (lf 10134560903)) (node (lf 29140480991253) (lf 85222083919892) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 1044909887320621064) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227941) (lf 7305658340891777351716) (lf 3227941) (lf 3227941))) (node (node (lf 26939175854093) (lf 1135012670891098158) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564861) (lf 1044925283906158628) (lf 1564861) (lf 1564861)) (node (lf 7047258181) (lf 81373390077966) (lf 7047258181) (lf 7047258181)) (node (lf 3309929) (lf 1153049061109858372) (lf 3309929) (lf 3309929))) (node (node (lf 156134677839884) (lf 123158724722760) (lf 156134677839884) (lf 156134677839884)) (node (lf 1630403) (lf 140749837656120) (lf 1630403) (lf 1630403)) (node (lf 16980484325) (lf 882786896194338836) (lf 16980484325) (lf 16980484325)) (lf 864790095440904244)) (node (node (lf 3154468875) (lf 747682759690207244) (lf 3154468875) (lf 3154468875)) (node (lf 119310502109321) (lf 1130537662727225452) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986815065) (lf 12348489776) (lf 7986815065) (lf 7986815065)) (lf 918821195066097680)))) (node (node (node (node (lf 1335429) (lf 7896017190651223769104) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 1130537656284774412) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806791) (lf 666607517010395144) (lf 61028331806791) (lf 61028331806791)) (node (lf 25636552766) (lf 17181376568) (lf 25636552766) (lf 25636552766))) (node (node (lf 1006739467) (lf 963857187447881758) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 1130522263792844822) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 7305550241306580729868) (lf 123709622509769) (lf 123709622509769)) (node (lf 3506485) (lf 9076626837863919976486) (lf 3506485) (lf 3506485))) (node (node (lf 14161207443) (lf 954873084245508148) (lf 14161207443) (lf 14161207443)) (node (lf 4094074925) (lf 972868789379727398) (lf 4094074925) (lf 4094074925)) (node (lf 7449944167) (lf 7231862345302922264590) (lf 7449944167) (lf 7449944167)) (node (lf 3473791) (lf 1062977062656868432) (lf 3473791) (lf 3473791))) (node (node (lf 1351717) (lf 138552828133462) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 138001997496390) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17248919785) (lf 130851950936086) (lf 17248919785) (lf 17248919785)) (lf 138551351337024))) (node (node (node (lf 4630585349) (lf 1008916277358034960) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122169870) (lf 1130512367651176462) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 129751499767816) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 135253218738246) (lf 3547567) (lf 3547567))) (node (node (lf 774698310208405636) (lf 7379517379178834346028) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135801968418967) (lf 13154607172) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101321375) (lf 9395896332) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 108857020432432) (lf 3547567) (lf 3547567))) (node (node (lf 30238650327059) (lf 1008916279908171830) (lf 30238650327059) (lf 30238650327059)) (node (lf 516151) (lf 138001997414448) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 1153040261392826382) (lf 16577781959) (lf 16577781959)) (lf 900806791725080606)) (node (node (lf 10847144907794593103878) (lf 828747552714588168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 127553751547984) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104664576181) (lf 1107967979624726550) (lf 139104664576181) (lf 139104664576181)) (lf 14228750531))) (node (node (node (lf 13221798021) (lf 7379472335485979164702) (lf 13221798021) (lf 13221798021)) (node (lf 1369121227842879504) (lf 10403086356) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48934106488855) (lf 7969876220142187741192) (lf 48934106488855) (lf 48934106488855)) (node (lf 3490073) (lf 135255500439656) (lf 3490073) (lf 3490073))) (node (node (lf 96216999387271) (lf 138552156717100) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362543157) (lf 2097307) (lf 4362543157) (lf 4362543157)) (node (lf 1876131) (lf 1098955282677366796) (lf 1876131) (lf 1876131)) (node (lf 3244369) (lf 8560181070686570725444) (lf 3244369) (lf 3244369))) (node (node (lf 3825393673) (lf 138551350640704) (lf 3825393673) (lf 3825393673)) (node (lf 1441187618913452080) (lf 1130511270958104632) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16040943819) (lf 17181081620) (lf 16040943819) (lf 16040943819)) (lf 810743601377476654)) (node (node (lf 15637733513) (lf 1130537656016338952) (lf 15637733513) (lf 15637733513)) (node (lf 57730333810761) (lf 1130538760896692312) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986667575) (lf 135250937036836) (lf 7986667575) (lf 7986667575)) (lf 16913170627))) (node (node (node (lf 11208351879) (lf 7379562407478526738462) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864341) (lf 1071941933398343700) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 8560262102494514708488) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211559) (lf 1098968476816900132) (lf 3211559) (lf 3211559))) (node (node (lf 44533509398543) (lf 1135017068937674798) (lf 44533509398543) (lf 44533509398543)) (node (lf 2056381) (lf 1071946881670430756) (lf 2056381) (lf 2056381)) (node (lf 7315693605) (lf 7969669057857863204878) (lf 7315693605) (lf 7315693605)) (node (lf 3162479) (lf 1107994367903793222) (lf 3162479) (lf 3162479))) (node (node (lf 157234323775502) (lf 1135024767264014408) (lf 157234323775502) (lf 157234323775502)) (node (lf 1459221259681833026) (lf 107762542051396) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16980484269) (lf 1153030366190682132) (lf 16980484269) (lf 16980484269)) (lf 123157382455348)) (node (node (lf 11745452171) (lf 1130504670935449612) (lf 11745452171) (lf 11745452171)) (node (lf 972888033719779464) (lf 1130538762373087342) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7852466233) (lf 14496235568) (lf 7852466233) (lf 7852466233)) (lf 6641602564839673528336)))) (node (node (node (node (lf 1335431) (lf 7896026197850478526480) (lf 1335431) (lf 1335431)) (node (lf 846771849111306380) (lf 698139315632504846) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1504262754050629646) (lf 7305586267904576503816) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 17249050817) (lf 127556503011396) (lf 17249050817) (lf 17249050817))) (node (node (lf 11476787339) (lf 123159530684446) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 1130534358420930582) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866671304) (lf 7231790286609372577804) (lf 123159866671304) (lf 123159866671304)) (node (lf 3359035) (lf 1107976775717748774) (lf 3359035) (lf 3359035))) (node (node (lf 117110136283283) (lf 138552156782644) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559213) (lf 1062940781927301158) (lf 12953559213) (lf 12953559213)) (node (lf 7449927751) (lf 891790796242944014) (lf 7449927751) (lf 7449927751)) (node (lf 774698305241579536) (lf 140753863868496) (lf 774698305241579536) (lf 774698305241579536))) (node (node (lf 10773348927598900822020) (lf 1130480481410842632) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98530627489893313900199942) (lf 1130531063107223622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17181819112) (lf 738672805482364950) (lf 17181819112) (lf 17181819112)) (lf 112163609403464))) (node (node (node (lf 2483200005) (lf 963882480107700240) (lf 2483200005) (lf 2483200005)) (node (lf 105015105872015) (lf 1044920335231418382) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704470319301) (lf 17180983304) (lf 134704470319301) (lf 134704470319301)) (node (lf 3227913) (lf 15838576720) (lf 3227913) (lf 3227913))) (node (node (lf 918828891447050372) (lf 7896071249239915102252) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925142) (lf 1269840) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101313240) (lf 134149814779916) (lf 15101313240) (lf 15101313240)) (node (lf 3293509) (lf 129749620490288) (lf 3293509) (lf 3293509))) (node (node (lf 118209782145171) (lf 963870381587415094) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575607) (lf 138003205521456) (lf 12953575607) (lf 12953575607)) (node (lf 1908841) (lf 90169885884436) (lf 1908841) (lf 1908841)) (lf 123158389833758)) (node (node (lf 15503581351) (lf 891797947497889800) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852103) (lf 130852286480464) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104664330421) (lf 1153056754604359702) (lf 139104664330421) (lf 139104664330421)) (lf 15034056771))) (node (node (node (lf 2617319431) (lf 1008900885134540830) (lf 2617319431) (lf 2617319431)) (node (lf 12282405043) (lf 747682760227078164) (lf 12282405043) (lf 12282405043)) (node (lf 1540279456911376406) (lf 1153029265873731592) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3473693) (lf 135255768875116) (lf 3473693) (lf 3473693))) (node (node (lf 6420178585566483398790) (lf 1135024765384966188) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416639157) (lf 90170355744804) (lf 12416639157) (lf 12416639157)) (node (lf 1892515) (lf 891789697402585100) (lf 1892515) (lf 1892515)) (node (lf 3473751) (lf 1062957271447371844) (lf 3473751) (lf 3473751))) (node (node (lf 5973155861) (lf 1008923977160769600) (lf 5973155861) (lf 5973155861)) (node (lf 1153027620231151800) (lf 138001057972280) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1639370194860933164) (lf 7969741118750436147220) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 900827139535339566)) (node (node (lf 15637880969) (lf 698136016963354636) (lf 15637880969) (lf 15637880969)) (node (lf 99135754527523827993837576) (lf 1071984265065775208) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 135805928259766) (lf 107763280150566) (lf 135805928259766) (lf 135805928259766)) (lf 16913268899))) (node (node (node (lf 13356032135) (lf 1135012669817356318) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593222676) (lf 10403102742) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 8707908112678497615880) (lf 135804116066455) (lf 135804116066455)) (node (lf 3375405) (lf 7305793448880598712356) (lf 3375405) (lf 3375405))) (node (node (lf 44533509398537) (lf 1008923975952810030) (lf 44533509398537) (lf 44533509398537)) (node (lf 2056383) (lf 1107975678689460260) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 9529851918) (lf 15906709733) (lf 15906709733)) (node (lf 3178869) (lf 9076770970644182138950) (lf 3178869) (lf 3178869))) (node (node (lf 999886538786652302) (lf 117661972922454) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1459221259480481796) (lf 1044942876092203076) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9298226494919463764140) (lf 9003074038853966594068) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 900827140072210486)) (node (node (lf 26941055131685) (lf 1130512367516958732) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 76974940848136) (lf 15772262603) (lf 15772262603)) (node (lf 1693418338057388088) (lf 16375513136) (lf 1693418338057388088) (lf 1693418338057388088)) (lf 774698305979777040)))) (node (node (node (node (lf 1597579) (lf 918839886764048400) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 16845488142) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513254010252492816) (lf 91268592222216) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3162371) (lf 135253084520516) (lf 3162371) (lf 3162371))) (node (node (lf 3020038157) (lf 138553498779678) (lf 3020038157) (lf 3020038157)) (node (lf 93694038668630720082395158) (lf 11007123492) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826971) (lf 7305586270103599759372) (lf 1826971) (lf 1826971)) (node (lf 3522875) (lf 8707908129171172032550) (lf 3522875) (lf 3522875))) (node (node (lf 954862087049461892) (lf 1135024765921837108) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 1130537658029604902) (lf 16980091053) (lf 16980091053)) (node (lf 6912794663) (lf 891790796914212878) (lf 6912794663) (lf 6912794663)) (node (lf 123154966536208) (lf 1153055659521900632) (lf 123154966536208) (lf 123154966536208))) (node (node (lf 12148056197) (lf 1130485978969063432) (lf 12148056197) (lf 12148056197)) (node (lf 127008023060679) (lf 1130534361642156102) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443662547) (lf 7305658333195195957270) (lf 16443662547) (lf 16443662547)) (lf 963880277192015939))) (node (node (node (lf 10000343173) (lf 963849490866487312) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260774) (lf 1071941932995690510) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771093) (lf 7969741112153366380552) (lf 134704738771093) (lf 134704738771093)) (node (lf 3195149) (lf 2097232) (lf 3195149) (lf 3195149))) (node (node (lf 43432789811215) (lf 954873083708637228) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515577) (lf 15570526312) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 6789140486433576091660) (lf 843877) (lf 843877)) (node (lf 3227975) (lf 1099005860212703280) (lf 3227975) (lf 3227975))) (node (node (lf 118209782145159) (lf 1135024766056054838) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292319) (lf 138004547862576) (lf 12819292319) (lf 12819292319)) (node (lf 1908967) (lf 107762072190996) (lf 1908967) (lf 1908967)) (lf 819749701120606252)) (node (node (lf 100617059360903) (lf 1130522262853320712) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964745) (lf 135250333057104) (lf 48933166964745) (lf 48933166964745)) (node (lf 1103514964915290292) (lf 107763145932836) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 16913105091))) (node (node (node (lf 2617434119) (lf 1008901984646184990) (lf 2617434119) (lf 2617434119)) (node (lf 16308953267) (lf 882790749048438804) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415315) (lf 8707754990291166740488) (lf 135804250415315) (lf 135804250415315)) (node (lf 3440927) (lf 17181818990) (lf 3440927) (lf 3440927))) (node (node (lf 783713206245908614) (lf 7896026214343152943150) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 516157) (lf 891802896575283236) (lf 516157) (lf 516157)) (node (lf 8929278100447367282850) (lf 1062926485121794060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162467) (lf 8707836088069808390212) (lf 3162467) (lf 3162467))) (node (node (lf 1261056277933621256) (lf 963882483865796680) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 140750441906360) (lf 1130534360702631992) (lf 140750441906360) (lf 140750441906360)) (node (lf 16980484331) (lf 1044916484390125588) (lf 16980484331) (lf 16980484331)) (lf 107214061289518)) (node (node (lf 127555698213000) (lf 10403020812) (lf 127555698213000) (lf 127555698213000)) (node (lf 128107668906183) (lf 1108013062084804712) (lf 128107668906183) (lf 128107668906183)) (node (lf 1112522164304265398) (lf 129753513033766) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 6420178585559972954128))) (node (node (node (lf 9731907719) (lf 7896107270340352737310) (lf 9731907719) (lf 9731907719)) (node (lf 101716973625493) (lf 137998776008726) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 9003074032256896827400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3457327) (lf 9076680879959936892964) (lf 3457327) (lf 3457327))) (node (node (lf 79724123619464) (lf 7379517383576880857140) (lf 79724123619464) (lf 79724123619464)) (node (lf 1400987) (lf 137999849750566) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 9530114062) (lf 16443613413) (lf 16443613413)) (node (lf 3449251) (lf 1153049061244076102) (lf 3449251) (lf 3449251))) (node (node (lf 303139) (lf 16913268940) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 1130534361507938372) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449731119) (lf 10066722838) (lf 7449731119) (lf 7449731119)) (lf 123157516673078)) (node (node (lf 26941055082509) (lf 1130522263121756172) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 8707493781512778776584) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056427) (lf 108863999754296) (lf 2056427) (lf 2056427)) (lf 7379481334988652527632))))) (node (node (node (node (node (lf 1106053) (lf 1135002773273034768) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 1071941932861472780) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 129756131049612) (lf 81372987424776) (lf 129756131049612) (lf 129756131049612)) (node (lf 1153060609606975676) (lf 130854232637496) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 13490004101) (lf 123158993813534) (lf 13490004101) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 1130512368188047382) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 729161) (lf 5534662810227242549260) (lf 729161) (lf 729161)) (node (lf 3375413) (lf 8707908128071660404772) (lf 3375413) (lf 3375413))) (node (node (lf 1543675923) (lf 1008911881727377460) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 1130512369261789222) (lf 4362575925) (lf 4362575925)) (node (lf 15369543845) (lf 135249460641806) (lf 15369543845) (lf 15369543845)) (node (lf 3383707) (lf 1071975465952673872) (lf 3383707) (lf 3383707))) (node (node (lf 1368227) (lf 138552827101262) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 140750642962500) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040960233) (lf 118757322850326) (lf 16040960233) (lf 16040960233)) (lf 123158188548160))) (node (node (node (lf 872488965) (lf 918844284810625040) (lf 872488965) (lf 872488965)) (node (lf 61026184060943) (lf 85221681004558) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309199059) (lf 9127460872) (lf 16309199059) (lf 16309199059)) (node (lf 3449251) (lf 129755660517446) (lf 3449251) (lf 3449251))) (node (node (lf 112709673787525) (lf 918833291573231660) (lf 112709673787525) (lf 112709673787525)) (node (lf 101717107859607) (lf 2056240) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 101164465455116) (lf 1663131) (lf 1663131)) (node (lf 3473729) (lf 1107986671322202160) (lf 3473729) (lf 3473729))) (node (node (lf 3691241495) (lf 1135012671427969078) (lf 3691241495) (lf 3691241495)) (node (lf 532543) (lf 107762541953072) (lf 532543) (lf 532543)) (node (lf 16577847527) (lf 140747018469390) (lf 16577847527) (lf 16577847527)) (lf 819744752982736926)) (node (node (lf 1368103) (lf 1130494775062216712) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 140750777180230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007157) (lf 891795194960723990) (lf 2007157) (lf 2007157)) (lf 13691543630))) (node (node (node (lf 13221601413) (lf 1135024763505917968) (lf 13221601413) (lf 13221601413)) (node (lf 26941189365777) (lf 140747891392526) (lf 26941189365777) (lf 26941189365777)) (node (lf 1098995421161226388) (lf 1153022668803866632) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3457297) (lf 17181638744) (lf 3457297) (lf 3457297))) (node (node (lf 87420906365067) (lf 116561924161580) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362543159) (lf 16846323828) (lf 4362543159) (lf 4362543159)) (node (lf 1892581) (lf 891789696731316236) (lf 1892581) (lf 1892581)) (node (lf 3539279) (lf 9076770962947600744504) (lf 3539279) (lf 3539279))) (node (node (lf 963870386419851398) (lf 123158994092096) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1441187619047702584) (lf 135250333057072) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449976939) (lf 129752305074196) (lf 7449976939) (lf 7449976939)) (lf 94568939372588)) (node (node (lf 15637733541) (lf 1071941932593037320) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745221) (lf 1071975468972752984) (lf 57730333745221) (lf 57730333745221)) (node (lf 974935) (lf 129753378816036) (lf 974935) (lf 974935)) (lf 15034122307))) (node (node (node (lf 11208302727) (lf 918834390145351710) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412517) (lf 1130522263658627092) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 1062924286098538504) (lf 119311441649815) (lf 119311441649815)) (node (lf 3309861) (lf 828752495148138532) (lf 3309861) (lf 3309861))) (node (node (lf 44531361898509) (lf 918844286823890990) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548467) (lf 1130531060825522212) (lf 1548467) (lf 1548467)) (node (lf 7047258149) (lf 675618012652552206) (lf 7047258149) (lf 7047258149)) (node (lf 3342697) (lf 972886377069412422) (lf 3342697) (lf 3342697))) (node (node (lf 1302559) (lf 123159531028552) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 140754334187576) (lf 1663171) (lf 1663171)) (node (lf 15906676941) (lf 8707745989688981749780) (lf 15906676941) (lf 15906676941)) (lf 112162266964020)) (node (node (lf 11745468587) (lf 85221546786828) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 1099009161364930670) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986815033) (lf 13153894448) (lf 7986815033) (lf 7986815033)) (lf 7895918111459421437968)))) (node (node (node (node (lf 1597573) (lf 1008905282241593360) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 1107970729880502284) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 1153002877594271752) (lf 44535523106831) (lf 44535523106831)) (node (lf 25636487230) (lf 108864805060676) (lf 25636487230) (lf 25636487230))) (node (node (lf 1197980591564357643) (lf 123155906150430) (lf 1197980591564357643) (lf 1197980591564357643)) (node (lf 9002857884217955877012) (lf 1044920335768289302) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622493385) (lf 7969633027961332547596) (lf 123709622493385) (lf 123709622493385)) (node (lf 3359031) (lf 7969876236634862157862) (lf 3359031) (lf 3359031))) (node (node (lf 7748434236364146507923) (lf 1008916279773954100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499765) (lf 1130522264866586662) (lf 499765) (lf 499765)) (node (lf 7986815079) (lf 7305649321597894688782) (lf 7986815079) (lf 7986815079)) (node (lf 3506559) (lf 1099005860212703312) (lf 3506559) (lf 3506559))) (node (node (lf 10773132750418740527108) (lf 16913268948) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172895966150788) (lf 972886381565771846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140753462198504) (lf 134150485868566) (lf 140753462198504) (lf 140753462198504)) (lf 138551350550592))) (node (node (node (lf 1409392645) (lf 1135017066924408848) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943849737030778894) (lf 85221681266702) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16309182611) (lf 130851011411976) (lf 16309182611) (lf 16309182611)) (node (lf 3383707) (lf 17181491270) (lf 3383707) (lf 3383707))) (node (node (lf 918813498284261508) (lf 7896026213243641315372) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135801968320663) (lf 16845930564) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038111) (lf 118756651761676) (lf 14967038111) (lf 14967038111)) (node (lf 3178821) (lf 1062958370958917680) (lf 3178821) (lf 3178821))) (node (node (lf 47832447049751) (lf 1135017069474545718) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 10402529328) (lf 4228243487) (lf 4228243487)) (node (lf 16577781927) (lf 8781695092272004923406) (lf 16577781927) (lf 16577781927)) (lf 112160789782558)) (node (node (lf 10847144912192639614982) (lf 1130504670667014152) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 138004279394384) (lf 48933166964805) (lf 48933166964805)) (node (lf 134706483601589) (lf 140747555340310) (lf 134706483601589) (lf 134706483601589)) (lf 117661435084867))) (node (node (node (lf 1105927) (lf 918828892587130910) (lf 1105927) (lf 1105927)) (node (lf 1369129474381430800) (lf 16845537300) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 65426915254295) (lf 8560172030501967134728) (lf 65426915254295) (lf 65426915254295)) (node (lf 3375389) (lf 17181769832) (lf 3375389) (lf 3375389))) (node (node (lf 96217938927759) (lf 123156845674540) (lf 96217938927759) (lf 96217938927759)) (node (lf 466997) (lf 2097403) (lf 466997) (lf 466997)) (node (lf 1925351) (lf 140746883989516) (lf 1925351) (lf 1925351)) (node (lf 3293521) (lf 1153030369411907652) (lf 3293521) (lf 3293521))) (node (node (lf 5972877321) (lf 963886881375436864) (lf 5972877321) (lf 5972877321)) (node (lf 141300197744825) (lf 891813891691561016) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040943787) (lf 738671705970737172) (lf 16040943787) (lf 16040943787)) (lf 819750800632234030)) (node (node (lf 12416491657) (lf 1107970729612066824) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852041) (lf 140751985139800) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805995245751) (lf 17181212708) (lf 135805995245751) (lf 135805995245751)) (lf 123159664312387))) (node (node (node (lf 13355835527) (lf 864777995108745246) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 1130534358286712852) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 8707836055084459556872) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227943) (lf 1107975676205858852) (lf 3227943) (lf 3227943))) (node (node (lf 26939175837705) (lf 123158993944622) (lf 26939175837705) (lf 26939175837705)) (node (lf 1564851) (lf 1130534359360454692) (lf 1564851) (lf 1564851)) (node (lf 7852564549) (lf 9076473702282449567758) (lf 7852564549) (lf 7852564549)) (node (lf 3244399) (lf 140750776565830) (lf 3244399) (lf 3244399))) (node (node (lf 105014031999119) (lf 138553499123784) (lf 105014031999119) (lf 105014031999119)) (node (lf 1459205866317692932) (lf 138001863278660) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15906480301) (lf 140747421122580) (lf 15906480301) (lf 15906480301)) (lf 138550546030644)) (node (node (lf 15772016811) (lf 882790748511567884) (lf 15772016811) (lf 15772016811)) (node (lf 1044945627757707400) (lf 140753461534830) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047159865) (lf 15570108464) (lf 7047159865) (lf 7047159865)) (lf 6715389541134645952528)))) (node (node (node (node (lf 1597575) (lf 1008906381753237520) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674276) (lf 698140415144149006) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1504262753983447054) (lf 8707538817509052563464) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 141304224555201) (lf 129755526299716) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 13624270987) (lf 138552693473310) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508519) (lf 1130537656955863062) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 7305577262904345001996) (lf 1827027) (lf 1827027)) (node (lf 3391803) (lf 140748629082150) (lf 3391803) (lf 3391803))) (node (node (lf 98966046916740) (lf 123157382545460) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980123837) (lf 1130533259983028262) (lf 16980123837) (lf 16980123837)) (node (lf 7449927719) (lf 972855590743572494) (lf 7449927719) (lf 7449927719)) (node (lf 783715955024183312) (lf 140753998102608) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 12148121765) (lf 698136016694919176) (lf 12148121765) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 1062958374113345606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17181802728) (lf 7231862349700968775702) (lf 17181802728) (lf 17181802728)) (lf 109962102161480))) (node (node (node (lf 4630683653) (lf 123158993698832) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 1130531059349127182) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 8707601867903835865096) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 15972810832) (lf 3293449) (lf 3293449))) (node (node (lf 918828891648401540) (lf 1008911881190506540) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9076626847213796245654) (lf 2056272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140752589668568) (lf 135249326424076) (lf 140752589668568) (lf 140752589668568)) (node (lf 3342661) (lf 17180524592) (lf 3342661) (lf 3342661))) (node (node (lf 100615985488007) (lf 123157516763190) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575599) (lf 127553751547952) (lf 12953575599) (lf 12953575599)) (node (lf 7047258185) (lf 91269397528596) (lf 7047258185) (lf 7047258185)) (lf 138549068849182)) (node (node (lf 12282290311) (lf 1130512367248523272) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874311) (lf 138004682096720) (lf 57729796874311) (lf 57729796874311)) (node (lf 1135041812513980628) (lf 91270471270436) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 15034056899))) (node (node (node (lf 4764803079) (lf 7084333437505344225310) (lf 4764803079) (lf 4764803079)) (node (lf 12148170899) (lf 1130494775867523092) (lf 12148170899) (lf 12148170899)) (node (lf 1540295949653041174) (lf 891787498379329544) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 3490077) (lf 17181802604) (lf 3490077) (lf 3490077))) (node (node (lf 711647915559436422) (lf 138553498894380) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12953526455) (lf 137999715532836) (lf 12953526455) (lf 12953526455)) (node (lf 1990891) (lf 7969885229540465754124) (lf 1990891) (lf 1990891)) (node (lf 3490135) (lf 1098986069003206724) (lf 3490135) (lf 3490135))) (node (node (lf 5973155849) (lf 1135024766727143488) (lf 5973155849) (lf 5973155849)) (node (lf 1153027620231151800) (lf 1130522266074546232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1639370194860933164) (lf 828743699055116308) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 112161864310830)) (node (node (lf 101166211170440) (lf 698139315498287116) (lf 101166211170440) (lf 101166211170440)) (node (lf 119310502125765) (lf 1130534363923857512) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805928128694) (lf 11140726822) (lf 135805928128694) (lf 135805928128694)) (lf 16913268803))) (node (node (node (lf 1122313) (lf 918844285750149150) (lf 1122313) (lf 1122313)) (node (lf 101716973740181) (lf 16845553686) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 9003056017858387312648) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3391789) (lf 7969876235535350530084) (lf 3391789) (lf 3391789))) (node (node (lf 10035389090457605750792) (lf 1135024765519183918) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466539) (lf 1130538757407031332) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 101164599672846) (lf 16443580645) (lf 16443580645)) (node (lf 3252619) (lf 1153040265150922822) (lf 3252619) (lf 3252619))) (node (node (lf 999903581552459926) (lf 15034122444) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747322053) (lf 1062957274601717828) (lf 117111747322053) (lf 117111747322053)) (node (lf 1957999) (lf 1153051256911921172) (lf 1957999) (lf 1957999)) (lf 100066497511478)) (node (node (lf 26941055131661) (lf 85221547048972) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 7305541231908302716936) (lf 13758980235) (lf 13758980235)) (node (lf 1693417238545760312) (lf 16509747248) (lf 1693417238545760312) (lf 1693417238545760312)) (lf 954857688666570768)))) (node (node (node (node (lf 1335443) (lf 864770298527350800) (lf 1335443) (lf 1335443)) (node (lf 1062952877763625100) (lf 738675560569667598) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 184723389923344) (lf 9127198728) (lf 184723389923344) (lf 184723389923344)) (node (lf 3187075) (lf 17181474884) (lf 3187075) (lf 3187075))) (node (node (lf 9887652990688889487364) (lf 7379481350381815316524) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93696104730989123407855638) (lf 16845668388) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 675616915288408076) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 1153049059096592422) (lf 3350935) (lf 3350935))) (node (node (lf 954862087049461892) (lf 138553498959924) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 1107976778201088038) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 7969885230639977381902) (lf 16040927463) (lf 16040927463)) (node (lf 138549405024272) (lf 1153056759033544792) (lf 138549405024272) (lf 138549405024272))) (node (node (lf 15369412773) (lf 10402988040) (lf 15369412773) (lf 15369412773)) (node (lf 118210990497927) (lf 1098987171132375110) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443662515) (lf 82468741185558) (lf 16443662515) (lf 16443662515)) (lf 963880284506996808))) (node (node (node (lf 11074084997) (lf 123154966626320) (lf 11074084997) (lf 11074084997)) (node (lf 1071952929991475342) (lf 1130534357884059662) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470204565) (lf 8707610875103090622472) (lf 134704470204565) (lf 134704470204565)) (node (lf 3244301) (lf 127557845188696) (lf 3244301) (lf 3244301))) (node (node (lf 43433863553039) (lf 7896107278036934131756) (lf 43433863553039) (lf 43433863553039)) (node (lf 35737953558581) (lf 16846225512) (lf 35737953558581) (lf 35737953558581)) (node (lf 876645) (lf 7305649320498383061004) (lf 876645) (lf 876645)) (node (lf 3293511) (lf 140753058463792) (lf 3293511) (lf 3293511))) (node (node (lf 819742003734659206) (lf 138553498976310) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819226783) (lf 130852286480432) (lf 12819226783) (lf 12819226783)) (node (lf 15638257865) (lf 108861583835156) (lf 15638257865) (lf 15638257865)) (lf 864785697394393132)) (node (node (lf 127005875364007) (lf 1044920334828765192) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 138005219033168) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135041811574325428) (lf 108862657576996) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 14228676686))) (node (node (node (lf 4764917767) (lf 7379508364282998194206) (lf 4764917767) (lf 4764917767)) (node (lf 16308920467) (lf 1130511268542185492) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748119) (lf 9076689871766028861448) (lf 119311441748119) (lf 119311441748119)) (node (lf 3490079) (lf 135256305746036) (lf 3490079) (lf 3490079))) (node (node (lf 783713206178758790) (lf 1008906383766503470) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 499755) (lf 1130512369127571492) (lf 499755) (lf 499755)) (node (lf 1876069) (lf 140746884251660) (lf 1876069) (lf 1876069)) (node (lf 3195235) (lf 8781623064364780814404) (lf 3195235) (lf 3195235))) (node (node (lf 1302683) (lf 123158994157640) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 1098979474550980664) (lf 565315) (lf 565315)) (node (lf 15906726093) (lf 8707691946493453205524) (lf 15906726093) (lf 15906726093)) (lf 123156979802158)) (node (node (lf 127555698196616) (lf 16845471756) (lf 127555698196616) (lf 127555698196616)) (node (lf 119310502125705) (lf 1130538761970434152) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986913385) (lf 130853024677926) (lf 7986913385) (lf 7986913385)) (lf 6641539514444890226704))) (node (node (node (lf 110510650499207) (lf 1008916278297559070) (lf 110510650499207) (lf 110510650499207)) (node (lf 134702591025317) (lf 1130504671606538262) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 1153051256106614792) (lf 1777753) (lf 1777753)) (node (lf 3506479) (lf 7969885242734605287460) (lf 3506479) (lf 3506479))) (node (node (lf 9731948684) (lf 1008906384169156660) (lf 9731948684) (lf 9731948684)) (node (lf 2056363) (lf 1130504672680280102) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 118756785979406) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 1153051260267364422) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 117661971955790) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 1098986071620747332) (lf 117111478853765) (lf 117111478853765)) (node (lf 13503516619794991923246) (lf 101165136543766) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 138550680248374)) (node (node (lf 59926672416805) (lf 1044920335097200652) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871693) (lf 1152998479547695112) (lf 130305886871693) (lf 130305886871693)) (node (lf 141304224719085) (lf 12348686392) (lf 141304224719085) (lf 141304224719085)) (lf 918829991159250960))))))
set_option maxRecDepth 524288 in
private def p25886 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40960399024a0ff0d940398475074d41f629183a586ca01a41d2507b8826151c2bf46e98e021ba2320c6ff0c811bbe37b86ee9fab3f54126507984420932834c17f20d11bc62bf86730d3e1bc2823c4f90876411a34ac7070d2a0b8a821c17f208541de15485d6a0eb14542098396a0e70a548255071807a022a837c3650a460f841d2451980c214621c6c363071941b61cb906b818a191435e5069835a093c7eacfd50cd5419e174823aa0cb132c2e95063866a0ac41738352a0c30a540d7505986c6011c82c505f88d209ee155814284ef09ec13b83028a33146481b8feb82fe3faa82ec5470aad4096291836507ba4092269c4d309aa008a82dc22101b140de81b86bea0b310041c5505787fa12a2235c46b09511b7e02b8518898b1c0436f84c4a0ab05fc02a8feb8a363faa829c35f005a0dca823c363208d41462cd85ff0b6d3f6e0f783028d633f6c358504f82fe146c14d81aea09b166c2e950478096411a825c17f0a3a06ba824c4690bad411e1f1838ca08b10ec05b5043844606b2820c22101bd40fe35f9037035914661b0851908960e6281ec4490bad40ee00380170a0610e41c650399ee21aea81bc6d90ce140d624c840289af149c2ee846389ae161222fc46308be12a2819cfc30dc140c611281aca05f0d7c27783729f0f01d47c3502d8b36140c26e502b8a0610e47e34f3f86c63cfa814c29b203d33060158027198118de28c845107310bbe36c8636857314b403483a6856f0adc17782b8a00300ec07c90009f6f05f47db501f82fe407a813c66f0c8b1bdc322502588ce0e9a811c00b000e04fa810c0070281407e289805d035d0e861b283a0852301bc1d2428d85220b9c146501d8c1a406e796816aa03312ac25a501788ca0e820a3c1471a76054c700414782a2055c6a14143828e004c0a14e619cc2373c1378d4ca02b301c618826f1835404e08481168b7f123c25a45bb8b7e132c2dd50118c2612e233cc6f30cf1403e28381a4a01b10dc254500b812202b2804c5850b21070619e833f0381401e19d82b0a00b04240a046e78d3e1b9a0c9c17d0062080c0c9500381220352800c0910161176e2fc861a8baf175c26885da9e9b057c7a684a89fff061c29781c08d3b1c4417186ad0d393ff614f870b0d271bf43494ffb842e087c0f480ae9ff317542e982af08f13fde25684b49feb02440574ff382c602ba7f8c4270b493fbe04880d69fa3015c7e84fed9e56045a7f5c297035d3fa619b83529fcf005426e4fe58a3a0e5e1b083969fc70d8403083989fc3061c29584dc9fbf1aac3184fdd80f6198e3318fdb8e0218ca342c6f70d093f6629c81ad1faf1aac37046cf8db21b3a7eac6ff0d013f4e7e186c89fa30d841cb86b980f61ae437f86309f9f004c00c80d69f9b177c5df4fcb87a20edc4db4fc996c209a45384fc786c60f94020838c9f8b13742fd85a109511bee1648e0a868b0c8c1a246278c4e1bea1b8c35f06e13256018803919293f0e37f86b89f83129c2024fbf82fa064a7dec065011516762fd859c9f770d7c27283c306e13ee631f86648b3b16742544fb784d2139c01a81949f6b3ed407980e519f93ed664480ed19593ece2da8606816f042408c40b38166002405b4fb18656049c0b545b1865e03040b6435d8b6216ac26e417782be05da090c6d30cb9046e08d800b02410d6e1ae82e506b5188e02583888c43001431186209f5f15341fc43a980e60ea2325c6fd0c950ea61b284750a5a0ea27d6c4f9070d3eae27381929f5303bc0788dea886b10d42544fa7855e3e522ecc52d0b360aac2ec4e8d84ba0c0a745ce8b0bca3a3274dc5ef0bce3a6a7d2c01902813e8e08481449f430d8c0c2804d00453e7e21284a89f3b0f647c846ed8dfe1bb251eca3f147a12a27cdcf970dc53e66283804d07151ad636c86b49f2f1c043314f958b3617627c9c26305b53e462918f8a9f1f0424334c049050a0472312c6250cd102660b180989f1b025c06b43a386ca0e8a7c5c36507493e26294853104793e1e1b28f869e7b3d9c51346c59e7a1b127c3c53107493e160c381c09f07042c09f4f81821204fa7bfc1e704813df62968f7b86ca0ea27bcc3650a620ea231fc6f70c7d3dde18b83588dd71bdc3754f758b3616da7b9c31b0c1317e43044f718e021ac2368c7070da118a631486c48cef1c0c33b46d78db61b5a369c6270da53dbe35a86d90ccd3db618a8f5c9ed71a2c37e86529ed31ac438086e29ecf057c0b180d69ecb079c11e4f638a4e17527b0c31506a53d7e0c4818b06053d6e7ad83469ebb079c10d4f5b869a183a7acc3f709513d5e2fc831d0ae6182a7aac06b01ad3d4e35186518e0619427a8c2db1bc93d3e0cb831904293d3608681769e971a8c344c7030d113d261b3836909513d1e12982729e8b09547a1c1e706320c0a317c82901821f8a22bc62f0da2115a7a0c253053d3cfe281838c8dbb1984355c6ff0cd50376306834d05b9036e06d801101b918b631686aa8c3f187c36e84c49e7b1bcc3864f3b8c1e08b4386867d8de619f233dc7070cf53ce6084802282f3057c0bc4f37884a111279ac06301ad3cce0b68f318d42196638386589e5f05b4796c70f0cbf1b6c32f47058e0e1c12795c2d906260d4a794c319042d18ae1a4834d8e0a1c1c350434b8c56195a16ec34d05ba0d2a793c3f50805) (q (ReplayFast.packedGroup 6 0x33c621f838e8c870ce41ac45d999e236dc32183ab0bb237046868db88cd705d46cc45d99b6e190c2ec83e11b7d0476220811c8bb3190c2ec8dc307be36fa2ecc643075611fc6cd8d9707d601a46e285130bca17a42ec866b211e1aac37090c31b79366e6e285ef1b75365e32183db1b7d365602e906086af0cdc1ab4d4f8a523dea686c0591ff119ae2898e691cde39b4861852d1f2a1b84149866a92533a0484745d98a2601642f285e90bb2139429c86e30dc23dc4355869b211e06bc6a790c91b2917666cb8e7d0bb239ea40dc5490d991af614981448c8733c468681cd1b82190c40d8d0d0d7a019c74d89291b7d045608a810e9b3300cc7dd49638b3642a235ecd9b00ce3a6c6cc851100b6103c1cb86bd0d2e3654076842092533704207892890cb219443e812712552196095812910c924a64b1812b025224a47f288789a1b3434678503f835e40dc1cc503988760e32686cd1110363704686909aa05b0b9415d4e778082342e27c838a903737043218d111036342c6bc81d51cee411c6dd814b1a69409e24c84b89fcb0cf40b94fd7812602ba79fc521209939e612d810e9a1734446854e779b7e0eb46de4e71a0720e62732c499096905d634b86b2820f12b40ba402f820e00bc04686209aa310fc79f4d1180d20e8a687c0691d15342e8168dc09037370485b8069207d20261fb80988def2b7456f84a88c87019437b800b028a0a4c0a0816710123a2c01d8dc1039a190c8688d0f197e39ac73280ed1a21190e40481cd0dee020c032800b028a0a4c6a88e8b007a00ec6e086431fca206c68546439a1e32fc07386429aa301944048e8b0dee01040058dc11cee05040a2833d215e05e2688c08d00b2088c8134d0d881e36fa404c6f7008200940328dc11cf23f5c4048d111a1e34342888cbb9ed23eea404cfd71b82019437b80410076002c0a28e79010600f4404840f103720a407680e71975202665f8d5101ce044c40482d504aa0a1c738831305a2206a7ebc06507453da67b490c29d033f5c8614e79874639d673c8e81078639d2868c40f19e1433e04983fd1f5d433686184e5006e432e3718f7106e142de85b8dc0a1930a4c7d150c78a220e5a847c059211d431628981ac8d9f1b3c37250c389ca14e2839c529074d1bde0328dc1074641cc37b808a9fcb3f946e4d03720951bde0e68dc119e236fc6dc80ff1b6e016c20782230a3a430c0d683ad0cde36f437790591b8e1bdc6e4858b1b9d409e06190270351430e0e6909aa0e701941d190c3011603846788dbf081e41ca861c065216f0e8c81f4e79876e0eb473c509b99e236fc6db8db900b6147411186738ce63f9283dc4ff071541ce6788dc51b7e016c322c5111f65190e7358d0f1cca354465f817f04460164017808d018a190c322866f035206b414984c3028a0414310503f9b8a0edc6df502d9b860ed46df4ff9a186147411186729fb318641ad4e7f895a05e2689c40f081a344a360c0c5204e06b2339c6c10ce606b273bcfd91cfe0eb473b4fd987820ed473a4fb3872e1af434b84209f570a4c0a14e9b8a620e9a745c523074d1c1e7a4909a8e0714bc7fc47018a263f6237fc4e10a711bf628a903e8def145483d46f39d363a2a36dc051211d1b6602a90428d9b0d8c816463786c218da35fc06120e51ab60be8faa8d3f17e47d9419182fa06420c7c17d031d06560be819486db0d7c1b6436f86be0dba1bac35f06e906a60bf81a887330d841cc41ad82fe06b20d5c17f03550e561b0839487370d841cd469b878e42da047c6ad011d193636d864c8c731a7c31c46998db21afa323c6f30c8d1a2e37e868a8c3b1c0c30e468f8e0e1a3a34bc6f70d9918f6380863c800b1bfc00242e38d360b8a31dc69905c5187634b82e2811f18ec04740058c3a0012861c51d00c2103c1cb507580b641d2860c4892031412e030904a8dbf0ef436f429186ca0a420e0c1870381403e0c2900e9fe317ec7f8419389da064a7f2c0611fc9325601a8c949f5f0d9c7d7462386c6188a85fc3371ec13eb61b18fac821f058408745a58bf616920f8c18903e10fe61b383f8834b06140d2438986c60e221c7c363071d15462fe85508c0f17e430346058bf21812301c5f90c050e9e1b283a684c3062c130443186d210c20bac15f02e905ee0af817a82e7057c0b9460b8bf2182a1c5c36307150e1e1b18386a0ff14b483f4f9986c63e6285ec05b00c2342a85dc2f705e20aca10fc42508ed086610c82e9043d42e61ed8f8aa16f00dc1b950b5822e42ce00c80aca16314a47c542b987be0d9423282b8a0b313fc82c50af895a124a7a2c33b1e89195e32b82e30db61a6a339c69f0ce542b626d84d50ba542ae29384631ec542a629385d29fb305fc1128fd8a14f3f5c29c50a5828a006406c50a3812e0362850d0330a71405e296901686e70d7c2728372a13f3d4c1a1509386c2424a84ec52f05523e527bcc0731ef1426e2ce84a9021a10c284cc0751ef106be0bf81aea0c305fc2899060a12f0c6c181503f82fe41d4114903ea12b038c03d505189fa4142849c44d073140c60bf9030a12310ec248508f8a26410a846c06f1ef5422e272850d0a714226077807aa0930aac824466b8dfe19ac80f50878b36421629785d2a107012c05b46e78c721b9c29c446f8dce18e2235c46f08d5420629183ab1f15) (ReplayFast.packedGroup 6 0x86c8da51b780aa144c5e851b582061fca8d9d1b317160f3c5c751b387720ef45d451b182c6057c8d7c23701bd46b67cb8682a3572a045a591a5854e408a8d0c9d70292276a59dc22701ca0932574c0df1479280e1e88b6c8d3f2ba434f8a0295d307f41008ae89387270c11382231631270e253849d0946288c1128a3c9353058c0af80de8e8b0bac17e821b094e270c59d89e70e8a101c56a820316ed1d164f38b3b05d60bf410d84a702c2058c0c28fa100461024593836509d600cc5958745013a1c6c8d2879506e2022435b89a90c7246828d2c3b107662cdc0e989a8962b2c041118a289387270c253816102c62c540ff820113c206147d08023081227bc1b289f313ee1ea420783ad13aa1e547b3919f811243962a283ee97a3058c0af80df1ece088407090e497633f7c03d4b1585d60bf410d84a7162a10245bb4b97864a0d1a5bbc16102c61d0c3a28022962b0bac17e821b094e05840b18363162a008a4e1c16102c6280c4e18023030a2ba40fe82eb05fa086c2538b15880e1d0a51cc08903b5270e17582fd0436467c58a8a0302c6057c1b1836516ee2e5c019851d00c2270c57481fd09e63efc51c866093872c541b28b9700c214741b18b770066058c0af8bb117a2074c4e180ef076601ec3188a398d56410c0d6904114712ec658a8365172e0d8c5bb8033076213945d886b506e12ec628e86e521c22ec28cfc4a702c2058c0c3802306c60d94204919f14062ddc5cb8033234a2ba40e281c713862f4407783cb2353015c28891a789ca1b9a8d2c1fd0e89468602b807aa33f129c1b184092342467a8d1d0af0d5946862538363081207fc3a2519f86ca0d8c8cf82010e89467e4f789f313c213ac0e281c7132627fc01683cb0a223e5234fc1ff13c1159e18d869e8abf157c2b384dca33b13fc27e84408a6706d4299518f8312061c11d4139826604e40114f278ad610942458377231e1104793835ca3370a14121519983da09022b2c36306ce100a2aec5650aba13728cbc5ad0b6613728cac33d095e04ec0bb45bd89a2131c2de46d587e60fb42918f7a8c5318a436a5193867a04dc0b951918ad610228c7c53b073a0faa8c6c1b1047d462e0db82b6a313131c26785750b21461e04d9185817203fa8c1c54b07f1454603e810083670ba417281b322a1090e28281a4847f090c178823ea30315ac20148fd859a0b1c47e50bba17608f2116c57d045945fe1a6860ca2fb10b4087517b862e18228bcc31722ef185c1ac5175a0fe3a6c159460f8666183a8b9c2810b711a762e482530d3a18328b8c1f504e145be15380711f0117ce2f991330c1919fe32f867ea2db06c411e516b8c2a0d6a8b4c4ab0971459e0de90068ac315a42b084dca2cb0c9c306516385ae0d4a8b0c3332299450e18e9142814302940508022a2bf1264203515d89fe0e328adc49f080d45660548102a2af1a4c32e51558852043a8a9c1bd22a3033411d51438c26450a8a7c613097545362e3860ca29717fc10b5149862a44ba8a3c42508f124ae2e385c9125545167328406a28715b430451418ade44fe054821aa27b172414f51318b9a094c8985127867e449a89dc3331e5e183289cc52d074144de2be860e8d8b183c3628414a26b0a3c17b8216a267189c38551318d3a1842897c33706b144b62e6860ca2571724095829ea2530cb42e4860ca24b12ac8925127819e39fa892c489096d1b5e36b870e874b14b41d2512387f212a26cec2cf194d30ee0d8823a982b01cc1d14c139b3a3054030805f182530566ce8c3b00ba30526cec05300aa015c6ce512189e6435a687c3e11a1d3ce60358f38a23f14740d650978b7a16dc12a9096a23b435c0778fdca23701b47344669887a19a288cc02b01de3f748815117895e05da88ac5132227139c29c511180de42c2887c27d023540fe2248293207d4436134818ea1f3141c87c510b8ce20eac177807a9ed313cc7b4510983e604040595107808e0e2281cc3d7207144162388f7aa207139c86b51018a0e01341c74faf81263eba87fc511077e00ac2a7c4e70dcd07c62a781f0a1fb139c28690af21ad42560138051212943ee23383d71d3543e6026838c8dcf1b9c03d50f788c2116c25450f58876188a850c50d081a42826a8c04b1aa140c628b9030a1e70aec16d50f180e63e42877c4f306e143b628a802701e210347e8455187ea1542875c255056943a62918290a1cf145c02a80eb0452439603d90e39fbe06b2870c3b70a71437e19a8f2aa1bb016436e9042a14342841cb4e7d80c603e40488e7ca1b7018c86cc0f90115435e01881fd1f7d435601b82690329434e02e8295035d43462338d10a1930c647ae50b78152102a857cf970dc614e284dc531217119162078644a127110c843c497096941ae030851d2061418602c82230a2641a27fccfbf1fcb3dbc1b84125824a00123f1c82b02521f8a7d9c06920dd3e9e01c84e71f2b432c29c4f6980720dc2494c51312511af63558e7d2096006435e46738a3a0184112840d0ce53a0601b836e9cfb147403086ab20b606b273dc56f0b2139be28883b71f6539a611b852b1f09372e7b48d989b8b10bc2d1810e9b7b017c8494db78a5e3e9a300c59b0c0216e26cdc33506a9365e02d9075044e41aa0f7c1ef09b917662ec81c90bb207346dd8dc50bce17ac6e690871b95))) (q (ReplayFast.packedGroup 6 0x129c0b0816313422b940c28fa1080a0fbc45c8795004601240d08a690226242a4d0c0570772009c0b1815f21da01ec88e8bd50c6612f431e869f146a2f4406f823716211b6609286d91579264e1e28b5e8db31b640e584091f220f74473858d16ca055c5e748e7881216344e946d98db2420436c84090b0e275c4d289930db22a9417e816105d60bcc0b1823d138e08944738fa107b208544d081fd113d239e25384050a8a239a4ebcaa516961b6420489d713ca01545e38ba3136a01ec31886ab20622fbe2c38a0697472f1c4eb89e500aa2a945a5816102c63e845d186df140e01ec7ef9030978f275c4fb86d9078a0f3c4f789fb208e40948d049d78db242044eb4ba38db22e1e2c3840896e3012c5324b2394ca05445a949d7954a2d2c36c840913ae161c013836502c2058c5918185004601245b8805500f618cc3188f710d5640c45bd8e8114d92dc6591816302c20d940c28023009229540a4815314f240945864b23804e2c8c5808ad116bf44847b790ee9647009c02a807b0c6618c47cb86ab20622bb48908b7a93af3e7436cc125154a05840b189ff137e2eb458886d916ea3e840ed46d980aa03bc01383c500f618cc3188f710d560dc425e86d9035a275c51a4af982c2012413e8116940708f44d449b5804e00b44f749ad8a2a3f424cbc4f32239027e7dc809e8e2b1b7481846df8056009c4f046b98092466a0bec0570d721b7a092ca03135a0eac552816102c626c47d08125132626844dc81fd0062440c1db8665136a18fc888869f132d049617582fd02c605844d689b11f42085450183ab154a057c1e983d1077e2d2c5d489f7198237045c5817d03fa440c88890730cc203f451784670e2a1f6c0468051024a2a22501c9ad02c2058c57c8fa1136326c41e58a02936326e41e189b095f326b4552816302be2be44c989c7134226e40fe910301e619943428b3b049a265c110810301a92be60b0816307a60f2c1e883bf16962db45d489f7176a37045c5836303fa440c3328685049a0894584818721f6008c544804b150305245324a0b978e422c5b849db8d561b6a4ebc221135126b6552899f135a058c0af8b4b13ae009c4ed8a0b1502144402b8af51fa23704206840f15da287c5e880df046e2b42540c535094e127425186f7223243f402a805100a62e6c5828a2b150a39a4519c2a703bd283e5b48af515b5282e0138b4b0a6a129c0b0816302be3e8420283ef14162da45b685111fa243b42078b7b145246bc8db4a0b804e282c8d48b8a941706140b081631b961e542888023033a0124485811314c1276e4cf8aa5135a275c29a84a702c2128c0b1836513b6282c57081851f42008c20283f30092110c4ad4a0ba23243f402a8051178e2c348d88a3293b72a944d6899f13ae2d2c4ed8a9d08122a944cf89ad13ae283c1b2816102c606147d080230092282c52e89eb02922a02505c36514161b8c7b88b231b3205244f58a889417422c861850b0a1e282c5f54a0f9696276c1b2802702c2058c2a485890a52283c31982ef1ee21b9457c81850a023e8426e8b871b32430c817850f1772166c5de4b2382c2058c0c28fa1004601245328d9914b9283e013909500f6015402989eb14f246c450b49db83fa440c88c866500a2014c342824d044227ac4d48a1693af2d2c4fd8b2313ae2784273802b13b618cc1778f710dca2d7c29c89ef0a1a143c1eb8a07141e11948394b5f93c200ac273837093b701ec02989da93af2c8c1b2816102c60614011804913ae05244edc9eb13b52c8e0b0816313e62c8c28880571f4227bc01691a6969703d407789f6964727844f98af580ae43fa54dc07b00ae2ac2524c08d01ca284e2098d96941711947bd49cb88ca42724d6caa5081205840b189ad1396264c4d88fa1134243f44e3858913a5273e025901293972a9423f840902c2058c2f785e90bca272c7d08a0f139e282c5af8af1223243f402a805117ce2c6c52082a91cd1283e5078af5223243f402a805117d62c7c8d88a42939f058c0b08fa106c6273c8288a1315f2446487e80551645273e21f8a49139e2d92524c43f0b36058c0b08fa109fe0bac17c85ff0b720a1c4e7c16102be053c0a98a49055604fa4e5c4a316962dfc5c38ba3170526b623f840906d617bc2f485e51536128c4d689cb13a6273c5d1c4fd20a2166c2ff917308852a6e8dd8f710dc62a6c8614b9f973e14ac2938b1e973f2fac2978b18953710242f791bb1ee21b8c84585e50bd20dac23f8535094614442898b9f088246742218ba315362fac5f78b5b0b3617fc8b94ba3893a128c5d18b050b361c0a5cfc409237e2e7c54dc47f0b120fcc5f9907f153546fe5f58bef20a22f9a8dec05707312a6e0a78a9aa37700b41b94b2389fa166c8288bef16462e9e2a48fe0973f2e8c5d39051173d46d615485d493d705840af84670281229e27284e7164e013456a44d382c2058c26947f3899e15d2204c40915491d1607987f288131024560469f811a039404f440985d60bf410d8745236a267c34f84a70082102410080830fe603cc55a469f804a129c17582f91326010401f803d081227bc34f89e1237627fc0ea89eb050e0b3c45351bb8d5a199c35a8fbb13ed46d68da89dca373015c0b1815f01be08dc4f2851d17a146de5ba91b7160146d6253840701de080403b82eb05fa) (q (ReplayFast.packedGroup 6 0x3ec23a2c3d117151c6e88186d9a35a093220ec3b921d910261128fd520610dbe0248aa513ba03940778a1b00c6267a092c03916bd0126024841d024a10220d0c5112185012625380490342061c3ae8405154a0bf40b082eb05f2058c4ee80f3039a07240e282150db20d94011803d0106021c14388270e360f0c1b78a5d02261fb238dcae503fa1d1236cc6d916ea2b945c9803303fa13cc7df83ad1fc91b66253849d094618fc36c8d991b961adc288862522061bda36ccb6915b6144434bd10309ce42ba31fc3b707862da220ec0490342061c3ae8aa50c7e07240e28697083a27844ff8a0713de18d601c84e70786432c845441d954a01240d081870eba18fc0e481c50d2e0bac17e8215094e101436c871b0c6a0dbc34f83c3083918d62538aa5009206840c3875d080a18fc17582fd038a08540e486970db203cc5bb80830c6a1fd238dcb9315ca2f5420681fd11891b660c3816102c60d942988023010e3e2a34bc9f716da2ed45d68b531b8243f41e383b117522e2c15c85e7177918d631a866b0e8a021445c83ad07862e4a335cb69081a2dea20ec0f303fa2b94576866b083918fe02481cd03410dbe36c89ee834318fc34b863f06de01240d08ab10c7b0f6c88841a1954a012455a863d05d60bf410a836f170e129c20281a113ba2ab455e83c30eb11a7e253849d094627cc0fe86f68c7f0dbc31e8ab500922a94204875b0e36270c2c38757006207f43d391030cca199c31f86b50d3e366458a469f8d3e28ac02084d321711e9e51a822316211d5e5688223143d1c6e552875b05e60bf411d836f05d618f410a80490e36135439c81fd15ba1d5c85c8fc08e372ad4552875b01e60bcc17e823b06de01240b0816303421c6c011475d82c2058c1b1804100451d6e17982fd04760dbc55a8049154a27cc4f289d501da088c1b2816102c61c6c26980231f16022438b471b894e010420280830ffd0dbe55a8049154a0bf40b082f302c60dbc3ae823b0e3627944ea80ed081e088c3ad88010106008a38dc2f305fa1d7411d84a706de0bac31e8215156a012455284090e36239c20287a7132e07f445c80850e89265e0798ad1217a287c28e840f011a088c83647a782c2058c0118b77132e1e9a473c2f305fa08ec38d80f302c2058c02084d30046136447385851385265e0fe8993881e287a473c71701121d4a38dc16102c60eb4473804100461c6c2c389c30e721d6c0fe8d1291cf2b6c5148b0103fa22f6207822311411d761b782eb05fa18f410a8ab500922a9420484a713ba1a5c5c3875d080a1d641db83ad16e91d660798759010e020c413475981e605840b1875900451d76079816102c60104011871b0eb31d6454e81fd01121c4a3acc74103fa2a7238dc2eb05f20eac1db83b522ba2b945e18439087607f45ec8a69051e09bc39d469785fa0bcc501436f8c7a2ad4552840906c60dbc4f789e513c20eb428e80390ce6281c2c38cbb13fd0dbe34b82eb05fa18f410a84a706c610140078ab500922a940b1815f01ae2ddc1b786d983fa2b6a1b7c3ad06dd1a5e17e8409094e0d8c2028ab5154a0bcc11d86970eb2270c2c386d916222c0428883b71b951b6628e822314520eb46e58a348d2f27944ea840f04461d7231ecab502c605847d084a7080a0614024803f0046068455289dd02c605840c2803f00463e8455680f3075a1c6c1b7c0890f2906861b28ab0824b16245e04049954a0bf4179816302be1b640d089b917162d2c1b78bb5009208f458480df044a03f45178413100101260d089b90db22e2c02b863d154a2d2c4fb8125009205840b181870d2e37040e58b53164622f4011836316da0ecc4cb48bd80ae22f402583b316d922f60fe807b223a18cc2798f9716da44345b84697954a049436c81c7009118d631a89f28c7b05840b186df1f4226d20d0c1a1154a1b6409288e700910dbe5528409024a1b642c380488343102455281250db201242538161093a128c0b18b4b03420ee41e291b313e62da48238fa114c21bdc0fe836f0c7a161c5cd463d82c6057c59d824d208228aa1b7c0270d063e5c089818e83432a945a581250db201240d0836f13e518d62068a0686df015c0b0816306de27847d089b513de01ec31986351ee21a5c1b8841d097a281c7e8840f237227521b7c057081200ac03d86350d2e10745f741a1954a049436c80490812009c1b7899303422da42c390ed16f506860d0836f05d60bf40c682150c7a2ddc45c837f118d18f61b182eb05fa063410a8aa5169605840b1863d0046040c389463d85d60bf40c6821506f60e1445e436f954a049436c80490812129c24e84a30c7a1bdc876836e8c7b06840138aa51696102409286d9009226940e38b0500aa01ec31986310c7a1aac34f90311341269602b81a1004e2a945a581250db20124204807b21da18cc31e869f1343071c2c384a705fa127417984a302c6057c11e8ae8883b103420e41a1934218cc55281fd004e102409286d900922694876836f21da009c0b081631f42161c0d08b7a934b07f40b0816315ba3e840d08b6893432a940fe81250db201244d0805700aa2c140e38adc93432a940138b4b00f50dbe2c38aec809305840b189ff137e2eb45c9802716960ee402b804903fa2b947d08b75034218cc03d41a19ee20dba024c9ff137e2eb45c98b4b0772) (ReplayFast.packedGroup 6 0x7cc10886b70a9e37023acc6bb03762b045c5805700f618cc7b8875906e70dcc36f475980ae01ec3198f971582058c05a81f304221ab46e046bb837603d435d863315351aee7b88f970d763eec55646bb81ea01dc56084a7093a128c0b184ff080241641c780b507e210e40f982110d5a1bdc57880570a22138c03d846f21c106ee5608007008e010c02287590376029c35d8f7106e62da436f8adb0eb703d457a4759808a010c00381f3014a1aec7cb86ad15391aee3ac816102be18cc35d807b01d22ac4288839908923d9c0a08a150292285a3acc16302be015c02a8051160a28ac11b80d483770114021804702be02cc07081bb0c6601ec02b805500a629845828a8502a246945a741bb818a283a0d0cac102c62cac02b8511034206ec03d863305de3dc47cb86e50dfa1d1405a88a70a711d162008b2f1f762c9a37ecac103e608443568ad48377058c0dd41a19582058c07081a1004a00b40578401164d06860708ac102c6068405780ad08022cbc0f98211164e3eec56a86b70a9f189435641a1808e2c9c2888cbb165d000e0028ac1000603840d08b2b167e015c2a786cd82c6281c057454f914e428459741a181c203d45c58bb50a222b040d086df1fe602cc0128047008a07cc56d84e72345068601686fc818b3dc41b94003800a03140c381a100061b345cd850d0a9e1bf6845866b89ca432a2a7cac102c2058c5b48363008e008c335804f0a9d1b36560816300ae14447e8807b0c660bbc7b88f970dca1bf43a2837316f61b3420086ad03e602d23a2c047008a2dec8778aec8dfb2b04206908b15ea1bf40238045141d1bf636f81630ddf02d41088dc08dbf10045b64003830e2b040b0816300020094001802d005600a4366866b142618dc036802306c6283c52e821123362dfc27190a116d919ae253849d0946058c37b866b16d11b360b18b7b0cd62bb231bc163145219ac50f41a1818a0014560816316562cfc28881a1104e06ee01286cc83432cac0c3806d034205840b18025005a008c1b18b26818b00145608163018a015428981bb16562cfc37e8a270c6e26947e886cd805a00ac5938ad50cd71004320c211016918de02a8007004a2f420ddc0c5000a2b0c28980551582058c11290310e0210243378671097e13940f986ef05de15fc03d8025016a10043358b6c818b001403b8ac1160a2c6402b8af515a21404108804503ba069413f8b1b1612138c8504005800a1d6406241a1934a3f42062c04905fa0bcc036823d00ee239a002c0050092013c1b781a117262cac51589f3011a1d1484a86310c8206ec06282270eb22e6a0ddc75914561ffc5c541a183760014024804f06de1b7c1df85111036264c013807b1fa218c41778fc30dca1b343ad804f00e2285c31b8a430a222b0428080170aee15240d08fe114824382366c04900e2103c2098a890343144402783990892005431b81a1034e2e7c5608b6d176a2ef42a486cd177217ac83b8b52932714441df89d5168e18c47e18397081e27da40dc3bf1036009c4f389d513ca34344fb481b80920efc027836f1582129c24e84a300f618c4355881b144e288c8188a3d0b12291a40dc3bf0a220124027836f00f618c43558fd1081e2cbc28883bf1fa2103c8478b088dbf2b0459b8a3513fe280c5248bd50b122f820ddc0050092013c1b786df13b601ec3198f9703762e4c595869f0d5a2b720ddc36f0dbe00144ed81bb0a223f4457a89931b8106ee024807703b606ec038836f009e1b7c560800513b601ec3188fc30c663e5c00a8b3715ca27fc51a8a8f22424474524863716ea13c45ea8bdd10362f624edc9db077e280e1dc8bac93b71d145c94827904e2cac5138b37167e14342098fd0800b012403b8075000a076a1cfc517206206b41148a2681fb2c4458c908b1601001603b804900ea0774179806f05fa08ec039800706de03f45a18005075601dc560839f07a226c41e98a8922ba2ea421d8a80873f2a3c57c8a68800b01bc0398075009e00144ff8a8f146a2c443d38a02800b013c03a807300de00140af8b6513861f743fe8801073e200c4ed8129142d276e5a384110c62276c58c4005945e2a244fb8b09168e009c046822300092d9600a8ac10a92140400b852909ba01bc0398075009e2d945118a1713aa144c013807b0c620bbc35586e5205214e45218a4189c6166c5204b6580ea2d1c31886ab211e2a825a3d09513b92d0e024806f00ea01cc00a8ac115f6289c59b89e714f62cbc289802707a2439c84a8b3f0c6618c417785490a523dc435586e51b3240a45938b470d9a2d0c5afc4e30a711d663ac8ac096972c241118a2e94d305245344b3b887e17a45784b239ece2c5607c80489517058c545804895d3001c01d804895173fcc503c56f0159280e0139095011a0016002863093df3f7c0d449e18dba3efa360c16102c6061c03a802289873f747df412d894e058c05980ad008e100a061c2290a2e1044360400582fe190435581ad0352030c261812d0009275e1e885130a9d271e2698f8a937f103c55849a980de26a24dcc17506e126d603680de934b2cbc2068b2a934316c44cbcf31068d239e0af810301b5209e59b83bf16551ffe208840f17351fd633c86a68eb7129c24e84a3145e28f42068a2a8907120c0948a8a8c8b0edc32247598b122b323abd1291e5a)))) (q (q (ReplayFast.packedGroup 6 0x275e03990fa93ab0d9480b49cb867239fa3f1c5010fc51bf628186fc8d830d9436049c787ce39da4e1c0751d3526fe026900e93630ccc32c8705135a05ac2e0812308f526b6199860c935306c480349a5864e171c8bf88e893270c24125834292d706d42c18f6491d30b4416e48e793fa27ec25448a785e20b9410b4879825205aa42cc6151eed20ae2568619097120a619d8c3a904f0bdc173881b832e085a3ffc44b19d91ff60368ffe8fc7011410881a48fbb0fec25442e189fa2e9a151c511005a13942428e7106e10a8615182e105411e9e0e081768eb3015486247459ee23da237ec04b19e11bbe1f3907c8dbf01947d146db890e12144b540fd82c2058c07e46cd88ca175a359c26f03291a7e0038f8a8c4b40ec7c54373a14e06b2017c06b01bd000e001899f06e600bc1cfc063162900be560802f06e60e7c03e83ab15d2012426990591f16120e5568ab9075e2ac21cfc37315d205840b1807d0112286c55a839f00460d944df8744873f2a9450d82f3030e463c3a9822315410dce5608ae91516020401782fd093a0bcc251862500920dbc034806700c6019411d847906e60e7c34f8b37165629ec5998483089a20aa34fc02f0c4a01241b782f300ce0bf4031823b073e0dcc034849d0946019423c815f0f4e120c3f18a790446285a241c6ef076e0f345c7439f80d21274251806508f2057c3fe880309061f721b9c625009201a424e84a3005e019423c8ac10b0e0dcc0e9869e86e70bcc03382fd00c608ec0348b2b15f60dcc1cf469f809201a403182f300ce0bf411d836f13861b6c3fe880310020e4c34f463f89e61bf2312cac115d21b32017c6b3005e01a41ef8ae9138d00be001899f0c4a1b7c5608ae9005e012482c863f15622ad43a2840f1646286a3a2c16102c61e5c3cc80228c7f18fc5c583b116d900be57486250dbe2b0417e82eb05e60be40af806700c608ec3ac802f160a2e2c515908f044603b433787ff0d0a18fc12684ff20563f1c82c81f30d3e10ec0d281cf051500be0318a1b0dbe18943ac82f300ce0bf4031823b00ca013c5748ac102c6057c01787ff00fa0dbc0769059015a1d145b681f31b82139437e402f86c22b041d883b716da2c2454484ff1f8e41640bf908f087627dc336802f14c91ffe03e862f8c5e1ff23acc2f300ce0bf4031823b02be2cac5978a27076e103c474887900fa02ec41446258c4a2af23a2c163042202b237ec0391ff11b7e001899f0dbe020402446df8dbe2b02377cb4b165d1b7e01d80890d991b6e1b782fd05d61fac0e982148d67000c4cf439f9656018459f815f00c60194513839f14f6104c114867110b21a64094839a8d3715bc057400380061896560858d1599153e00b8fe686e7145428e8b18834310344d6400589e64352001c0771582001400183ab20b226c455e40fd830a01140114003957a0014560816301fa000c012802d0056153a001c0fd000600140d083730c4a0d94360804716d90dce027807506e5068607e800303421a6c027837380de2cbc1b98b088d37068407e862596120154597851317a20dce51780e917621b6a0ddc0e900f5068607e800306ca001403a86c1008606840708aa501d206ec7b38a14837706ec5da850d219906ee03a91b1165e03a451741a180060d943608005008a1394865807501fa01dc56081a10c663dc47cb8373037646c46e091090d59068627290cb00ea01ec0d091b10377422c5da41a180a228ba07ec003000a06840dd8007008e010c02280fd0dbe2a9437791b10dfa1394865908b21862bb4536850f02a22fac5ad82a91ffe088434d86b30d6e1a14312824f032a0d047c9469ba11640bc34d8be71396282a37ec15f15b629742738b7b0a1a14e43718f971f6e05248d546ef800e011c36f804500860d9456086fd15b6297451484e700a201ec31982ef1f2e1b940ca853904de143c2868b7f17061bbc5bd46fd800e1b7c7dd815f0d6e3dc431c86e300f6430c02880530a1e285c52182af20451bbe2a4859b09fa3f8236fc15f01c203d40758fef144d03f60dd800701fa038407a80eb1e7903f600281bb0086001c0d0800301fa01ec02a805314aa29e44f58153161903f600281bb008a011c00681a100060bbc37286df01fa01544eb40fd85de1b943198f7106ca2b0458080fd0a9214a481790c31636143c27e8b1f0b36137236fcadb15a21aee27286378a2614e20ddc1a100060d940028ac102c2058c36081bb08021bbc35d86df00f618cc3188f710d561d147dd8adb1602061436d802300de18da36fc16102c6013c02a8023030a2b4235dc005034206ec377800306ca1b0436f86ba8ddf2b040b180e101ea02b437e8f6f0e891b7e56084010c660bbc7b886e51f76445458041bb80060d9436081a1000a058c05a8ff303e603840dd86ad0cce0bbc35dc07b00aa2a820ddcff301c22b040b180b504220d943608ad515a20154289807b0c620bbc35586e50db6431486181ba8343000c1b2800500ee2b040b18025005a00ac01486c1034213fc2009059071e02d41eb821115c22cec52841bb8c6e08844d441a195b629742808211034a09f40ee4003800a01dc5608003034206ec012802d005600a435d840115591aee0b180b504222b6c52884ff20b20e3c21d83f08a9f1b7c37741bb9582058c0dd86bb0eb2038405780ad06e6) (q (ReplayFast.packedGroup 6 0x7400780ac998b228c056816306052f66199816a96230c6c2da860a82db0ccc0b64ad58c0a235c5888ad512b12c4616c8bd912b2181446b824b16212fae1648bea99830b645ec4cbb96ea21ca61dc3ab1ed12b561258ad497e7121c4b34bef81c202cc0f88ca697d70b444924be7868e2f767988fb097b308ac1898fe8873b0e741f84bd586420d0a5e8c1d305192f3e1938347069a44a25e3c23d047e07b479a4bc38256049c44c4bbd8aee02e411f448b891610941bb8442965f008c06981ed165d2ee609b9166976b06240c3823c95a306c45684bb1837a459c035823e975b3a94733820319892ea630783331e5d2e8e06b918e973f21543ab88b0973706d411f4b938bfa3f6a5c7c231200d2b76212848b06ee1102561c1370262008a524c5fb1491228e17b81ed015a010c56e422b84560b544514a55800e0362513c31b0c0a18240f88cb8914708ac5c78b93063618145138a55194a07c433f856b04fe2dec6f88db904062b0c4514a558c0a08ac5c78b9306360af407080b30cfe16d45bd8a55153507c604e88ca812b02540f84b938c0a08ac5138ad5171f0b641154a2785b2289a586c0b916191b5e36b8452971710b42544b878b6a234259dc309069129a632e864b02b11ede3d987b7004528ae19e82b2944f29a45c388e2904f1c3c3084675866628ba115c827144e08ac59d8605170e0c6c33f867514552e1e1248247116d2cee413860511c629a4588467f8ad6182a33ac311013a078c33a8b3b0cfd2dfe387865f10f12b3638289ac904f289c115831b0cf71854303422d8a8a0772115ca270c0a209c1158a6911f2181446b81e30cea19ec116898895870c8c1858acd15861a82566c327069108ae11589588ceb0c44327867502ca2b34102467f86220a24145818d022219fa59dc25106621a52570c1e3040919fe33f8164959b04445664adb895e05ea515c6051195289e51585b5063617e4513860501c223cc5bf809d048e2e2c4a88323170e09545c78adb1552329c67b8b3b0d46402c19e867700862b825c7c2d112a12e2e4798247017602fc4a58323112a2e1c8ca89a513092e1e1688a9a96ff18144684b3b994e33dc8018007201528ae51389590c3628aa116c331017e08b258cc4af027605ea576c52d0ba92b0e3829137119d289e11585b506261854304897684570c4c58c88f9066223c451383351586091c0f1889d16ea290c0d3822a9587181446b4a27927e23c459d889c8cff2b0c102422b8cfe08aa413c09d11ad206e09181588c0b206c2b680e10c0a206c7ab81970632289c5bf8ae88c0b206c2b68319032e287c302882705aa295415e881b0b6a2a6e185855b868e1a84382855a904f206c5c380e10b6616b42da81970632209c5748287042e02ac54d818903d60084009919715da14f47f08e7a970f206c2da897697073d4c1a34605903616d4302895096ff010c7fd4b7b8b6a254229dc53b0b212dde031806704752bb60ec81d70a7e022a302c60510b2206a302cb7710360bc41a7856d06322bb43024b77a2d6206a5bac33304aa0acc5ad8b718b82048c80e4b4b969619725b6c58d06b52da6199901b0c1d2d962e3893a962b0ccc58a4b5b84aa0ac25a9c079090e056a5a7c65d00f2121c5a5c64b02b51a6e34d8214968f05dc03581788453374467a82291be52d0e1128e5a967f14f426e4b3b8b9244ea59bc0f519f92cce01d808a965f0c0c2528098965714842ea4b27886212a2591c33313f604bc80d4b1f8662453258dc06502892c560f3823b1eca02e42bb8b1502d92c6619c83529037206c4ac90df1632227449f85c9227602f44c44b199036256419c8f2a962b3cb43074b1185a2379240dc3411035068e2b481a2961b048c0bd4b09824e0a7a580c079090e057207bc41901ed206e58081e710352c1619082c5068d2c0656a824911f12bee185834895f30bdc1474af18c363832570c30915c12bb613f82168ab718342e489388ab3427c0b244bf8ab612fc2ac48278ada209a574c19704312b962b7821895c30a1c181818d03c2081256ec19d050d206e18c897d0ade206a56dc30b068518262b5860895ab186c6fc4711864a28ba316c62d0e212b468c6823d03da035a566c18d05192a060c58a809517058412b8f4281a7034c5454ac38cf2195255ecf3102d12ae61bb840a954304ac0ac4a9b80860462547c2f705d20a22545c0d100452a260bb8f4d02892a1649d812910d51aa632686a89503095c0114a7b88d20faa53cc04707e507be7af81ef060529b6192832110d529a6124824b114529561918a5494cb3d4c16e4a61a2ae0a8252ecfb5194a37ac0738cf494ab0c8446f4a5181e23292524c2590605291e1b1836507d5290e05d816c843b087414748f1948623c405e885c948702ec05f888e9483011c1c745a18b42137251ec377080528d636e8190945f02f40b64a2b85a238322a8c1eb0aa118b631683469453065c4138286944f0c640cb91349447067c0ef421d85ee08720d1c3190346287e0f38216942f16042c184dc85470ec415140c380b2030a50ac0ed0c89284e28986fe82fb0ef40be4a0f876e4282505c51121c1280e1e18dca92530f0c49446b389e21aca4ffc0cd22a127f602c904293f70cb489649f780c2447a4f9c037205d27ae294910493cf019480249e588d236da4edc04b2071) (ReplayFast.packedGroup 6 0x432e27284e3170126e627589b908453cde18b8f36a18b01841b950bd83fe3efa02cc05904460dca85dc5030e0d1e9e15387a6a173147c29581da86e7144c1b94827866216c42be865f104d42d6256833902ed427e149904a9dc33b847778ecf07823bda770d09f1dc20eb4785509f87220ed484f50af80c6022a844c0272111429e015807aa143015403d4fe38a3a3f8a84fced9075e3bba84ec49709652dd60098b749edf3dbc1ba4f378c2e181a383c4891e6d16ce129870685bb16cc16e5095862e185430450818a460e82451c30711450a8e02b82a2942b016c50a49eb866244da359c0350d6510be12f842e80e701cc4f5507385fa000c2a982eb043541b60158dc08d7b01ac35e5051865a44c234ec32d0d390dfe0399174822b0dfc08a802291b70cb446d4e6982c239a21d3c467074d410e17a84a8a08331341e18c6ca01f13e480750398a060e3a80ec4390515400e1928878874f01cc1d34ff18022001c0564e678a621372600c047071503c620080f0966f399c7f88b371801013602683888163006400580b08b5f061480141158852045212cc2590b5d406e1e58ed0a02f15b45884fdb844a3f6a807c047071940162ea847ca007062410b4fffa1f2102a7fec553000533760ff81fd19b93f6e28b90689e6313e41c64b2785b2186a10ecf3116750136026821c94a33f6c528425784ae0bec12c8b269fcf06147f347179ffa1c5c12287129ffb092c12487389ff7029c011411584ae04523f9c4c70fe53fe60a1810e9fe3399c07480ed184d16be2d78ff099ff37b47188dd91c7e33fc4948e129fe702240804fe7830e075a7f2c0b502053f8616a81de9fbf3b9c78283bf18c52fd618c9134948313fc1c340f189fe2902071c0f117ea32b40718c2697eb039c0758bf481e333f464480f11801399e67a8e671bd53f761928f32843b0c64023804b04393f6e7ed8cad01de309a7edc0f301ea2fd2528cdeb14a2307a7e8c0690201377e11382231bbd3f1626884c70b6d047e0098007023d3f061ae860694d312140948a6910f126c621289b096ff169c5bf4bc384a63daa542cbc315093ee628285b89a2b01ac0a042ad889a3452085c2ad02153ed616782d1120d3e7600f814494ab002452a45a18012001c06b42619e921684254410b8216168c13045f5a26617d214ec1270539290e1988a429f270c1c18488aa9eef14b47e24b099f6219743498b089ed7078c186861c9613172412982c11611118e268846296ff04441394b7186662dfc8a64267867606c419989a916e20aca103c6770c3a099c1034997864a265c5174f6982260b2c69d4ba3803600545d14f67863a0c0a7adc10d09513d0e0cd82188457026c1154f3f8a822cfa06ac01b002a035206cc0190026036279ec2c1053d3cd625483fd088d2a862428aa084cb044c187826504e13cbe02181169ba337440898d7f1a76408c8094be786662f9a74dc25d05653a060d8833b162939de0d88cdf86763d92667c3271eb510be21785a497ff2ffc6228ccf01e23ada5ffccdf01e603d45ff4cdf99be03bc6354e719bf234240748c349b5f31ac6b781491b5d39a62fd825f0605365e00c800b015d344e160827099db0c1c5c94cc5866a458a660c185030e076265dc199015608625f7c03b015d1c1e09587069773096c15a4bb186720c541ac4b9f8d5627da2d9c5b30d412e4e19388a2903711fc40d4b878ad6180a5bdc6a10e0a45324c9c65913252cbe1b1836719da464258cc11302c92b567b5816486ab0cd416b835495a3148c26e4a9b867a2c6231dc33910b10996345863a840b099410249938d42264a513c33b03620b5c513865f0e1e26b430785c10aee42ea513c2d7066605b40b580b9024627ee4fd8828853b0cac3478659053a05a40d380b9047527ee17b89a891470b341a3478b9a7608ce02190b4812b08cc04a473585ae0d6a32bc65702c91c1e19685cd1ffa27ea171c1f505c5181612d83028b6719640b645ad898e16e2115c1e1043507be27b85b8833b1264202417183de0b5456a822b03de0cec12a831b0bf2181407088a302e219fc2b585ad0b6606c41b782b31ebe06748ca8f3f12c616420cec1b10676095439a8a1717622b420b8c0e10c0a08ac56a81ef1146372c19d8255063617e40f88bef13ba3d7c5c98303135206c40f682b3144e46545dc813107f205c4144819d165e0b443c541718bf216d44b1870702e24632513c2d11975228e19d8255063617e4059867f0b6a16b42d98cc51146001c84b8f67105109e60598cb883df33040f78ad50636181413c867f03e232944a3824b119509e66608a2704f207bc56a86050b6a17fc13f89511a2632946f88db904062e1a513ccc117d607bc56a831b0c0a2fbc653867f1cd2344c6f2427983de289c56a41ef998203843028ced016608ac54d833f15aa0c6c2fc815f1ebe19fc2b585b50b5a16cc4a88a171a262dec13c8d9703dd2dee6608beb1bc92d962e48b6495372a6c6608b7b0c0a07c46528b9f128d39a604e88b69ccf03ac60f4b9f84962e7a6e8c873024e24925bdc60501c202cc54dccc117d62b5418d867f0b6a2dec5368a9a959b2b343504b7b99822dea6e5c33710b12dee56a831b16f619fa6dbc54503bd365e29e85909a27092c5c34cf18e0a459206ec3210b9203725bac00702311cd65ba873499db))) (q (q (ReplayFast.packedGroup 6 0x17ec5c484dd05162dac01684d7078a2e3226bcb2d0bf6135c2e9846902ae2e4226bcb0700aa2e9482a867105de01ec07a8b8c85170bd417d828b0766135c159854505921dd226bc28b076617ec2e985d5089211a414984d702ae2c3a26bcdc91fc50a2e2fd8b030a3a135c5c285d30baa112423482930516412c81b91bc89af2c0c28e90550ce21a6402b85c707320ee45b7429789ae1bcc0d4811d030a270427d853d171226cc1b588dd136e269c2fe85fb09ba0a5c4e88a190516298e23485d29433147403085fb0ba640fc2ea4297934e0bd417d85c1052e0acc50c85450ee928664db83ad137523762fe85fb06ca2b423cfc5070bf617e41d2477b8bce27423aac5f90bbe43445b084391f891bce3798b4d1712135c29e8b588de704740ee811d135e1bcc5a883b3030a13ec29e8b2515fe17f417f85fb05ea13743bd823d16ba08942a287548ef7162c5b346f38bfa17ec0c2836509ae2d6427d8ad089af047429a81dc874b10e42db41a9823a077429e81a8852b171c46e41a9830a0bec17a82b1023a077427d81a90bfa17ec5c484dd03ba126c250836508fa0bec17a82b10a8a0a5426b83a513a22e941d98b84874b0e9414b829b14fd135e4d38b0707662c0a1d2c5c70ef50a5624d84a106ca11f417d82f505621dd43cf85cd16c62c8414a8a9885170a2c4de8b9107662dca145c28b13660ef45b5428b875e0f244db41a98bf62caa08ec1c5039e04741d581a90516135c1d286f28dbf1b7c5b983c317551bce37982fb05ea0ac424d84a108f2175a379c3ab0572286487c902b14c61bcc5a84a638572286421d902b076e2d542f58a7102962a5a50cc2fb05ea0ac450c83b115062d342fd85f90bd617545c084c70b6e052c21e8a5e94330bec17a82b10bf617e45a88a870296298c2f585d51742131c4f9c43d0b6d1bce2f58ba08dbf0f1c1e68b6e89af06a40e78aab0bce2b2a145c11d07560a2c26b86bb88ce3052274d0ed09d1135e0e7811d07560a2c83f81a909d20a2c08e83ab039e41fc87681a88517073c08e81a90516135c559428b875600fc28c90f91f7a10ec14545198a320edc1e18b6a8a332e341d88b6e85170eac01f82ff05da0bec283838b20560a2c8a081a489d3439c5ab44d787762aea0d4c1d3157d04760e9811d035213a45ca41a9823a074c59486ab039e2d640e28b13167206a45488fc300c227dc8258fe32062088414989f30892135c5eb44e983a607140e7811d16720d9459486ab16b22c4c0d48a910bfa1294180849b030a44145eb8517044a06ac27482971eee2f7a274c5010b2106a62fe805d21a60a54818850b03521bfc5eb411d96523f0c35581cf038a17f417a82fb1b2a1aec3718f71023a0ac436f8513211e2c7437985fb0936128453f8a1900c6146454c84e9150e11e403085dd2062149c54a44e98bfa1294180849b030a0d942968f77171214042828a83152613a454b4519951a126c25085c1052e146423d81ab150e08946a78a94963b423c2898b1d14fe28647f58a99052e412c0d58a87044a0f7c8888a949fd70ae4543806113ee3f8c81882210892135c54a4b1d8a2617f4379c05d21a640a40d6903116ba2d8c11090d4823b07140e78b291b2a1aec3718f710de6142c289811d21fd1bce0e281cf1652365435585fb0de61b7c0d7829313e62c7429684750bb92c767e186ab206206bc14981ad0442175c2fe8449073243824f9cb290d5640c47e181cf13e62d8c5ae910516a2295e2e68fe293e72ca43558feb15951b7e0e28aa2823b0bec17a81c5039e427c1598365007e17f42fd84a1030a2e2426e8b030a0a067c58e89f314ae1b7c08484670239427e1b285fd094a0c0424d81850a5a3ddc5c485010a0a2c0c58b84e916391bce37983a9213d438686a8b9ca13f071487046f3838a073c379909f21de01842f38ba4a1c32acc0308aa2a13f2d440308afe8de707140e790e1213e43ec379510585ea073c84f836503a617f42fd82ed0936061429484dd0a02165c1a985db896a176a87dd09f21f643445b150fba13e0a5c2f78bcca1c3071459486ab21c206ac55150e1838a073c5948d950bfa08848708b21044a2fb42948584a1c3073c84f90d18bce17945ab4d958d56365457e509f87be43427bacb250bce2d226cacb251b2a29f42f38b490bde2cd415c8469165a427c2eb4b29839e074c2fc86af21c22ce459285eb168a14142f38b490bde2cd48158b291eea13941b8843d006e2962870c1d3038a073c37086bb157d43562938584971317f42fd818506c6141c26e44e989d20db237fc2210b091aee2fe84a50602126c0c28b8906ca1aec2838f7721c11aee37f8aff0d762d3237fc3650bfa12942fd83010936061437f8f7709ba14a486a85e71709435684585e717d91bfe28085050dfe144c2f58b1c8dff1bfc2f58be49713435487d8b8921ff14442898b0697131bfc8618b790b122e2287dc5fd0bf606141b1850709ba149c87050ef8bce2c82870d0e121db17bc2f28b62a1c343845ab8b632056177c5b050e18bd64384873c5e71799438681585e717e1435686a8b51173a422c2f585ef16d62e848158b90a1ab43545ae85eb17d243845be902b0bde2f22870c4e514162eda86ac511211614e427190d5160619cc5b750d5a1aa19cc5aa85ef175640ac5dd50d595fe2c742f7902b161d) (ReplayFast.packedGroup 6 0x1bc628a86f095270d947114a919d660eb47544a8d951a3b441d88f04951b0edc1d68eda95073c1c1d68ede9497292c5414a879c26388c1d98c2895070d941b18a83189a31641d68c6295070d941b18a8307720f147654a8386ca0d8c76883b31dcd299e19f817889070d941b18a67150e2a0c2418ab1075a29c2543c36515660ec41d68715157d2a0e5358a6706ce0da453f84b1095129fe1b28a830e2a2742535ca6706ca38bc53f83af14e2391a533ca6b06ca0d8c5578e1f1c1e2ab41da8a671c251c561b28e211c7a29ac1d9858b0b1a38dc6138deb1c6a074c0e684eb1b82375c01c80610e2a42f2541c3c1075a388a378c061044a1bc48184a7f86ca0d8c70f83ad1c5d292e525836506c629e653c8c49076a312a53cc3c1075e315a525c3c91495060e18c819715f23d3a0c0c18103061872539c70513d529c655a8ab714ce38f2537c36506c6467a535c3631c21299e2588f4894bf0c4c1ac4a57864e0d1a525c36506c629161e783bd1d91286601d8a7881d7014407583d100f5130e02b802b09851dee275877a93a3274471f8e31076e388a509ca131b06113c7164a13889a112c6c84a1189da42f24f2c52b0b2127464e88e33077638824e8c3cd076a38924e6c4e7141526ce1ed8d10935f2fb42f38b5c8bb7126c2ed440980aa03d420446b18d620dc2237c51301ea11ba4cec2250eb11ac635890a09337177c2f48bbf09f62eaa4ccc589159d23f62958584900328342ef8a108f3f016c20790c68ef700cc1b847758bf614bc8da47558bc22d12379c3b9156d19ae7e589bb077e2e32151c40f01da20020d4cbed0bbe2fa208ec11d0352070c0e381850546141455f8ac70bd62aaa08ec11d156518de0168fba854717f42fd83651ccd0476151811d0cd626cc31b81a9038e270428881c3135e17ec2fc85eb139a3ee414290cd13351b3629585fd081e161411b89988cd706a40e3811d054627040e189af171214bc3bd46378352071c08e82a313820e4447e446988764072151c1a9038e070c1518b59072217ec24d84a10c6e2f6c2f18bdf0d9a1c0c234814d152118de0d481c703862d642fd85f91f720a140a88a6a854706a41518b890a5e18dc2f585ef0bce2f343cf8bf08c6f06a41518b890a5e070c3aa8b6285470efc28881a903860a8c5a690c3005a19aa151c63703521bcc15187751796053454b85e717e2248623486cc8eeb06a43ba8285054605440a68a67149627942f38a728eeb17ec2fc8fb88de718dc5c0815702a205345b98a5f150610f47c746378352070c31b85eb169918de0d481c30c6e1dd2366c5fb210918de1df85110bf61abc7e191bd0bbe17ac224908516c513ee2fd86f2835306a455143018fc6040a14bc5fd0b0909fe2fd8aec83530c0437086ab023a06a413f89ab052e13ec4e685df0bd227444de863705260aac80f899c8c6f17ec3668f63136e41ac4e44301823a06a413f82970a2617f425283010936061431b89b306c6141c27d89cd09c6177c29c89d11eee23f67e589ba8c6f047413f82970a2618dc4e685e9137a17ec2ef89d121860ec44db86f38a5a11942e9463789f606a213fc1a909f60a5c13f86ab0dc218dc1df88fd052e18dc1df827f0d561b8428981a909f61bcc5af8b448de706a414b827f0ce20bbc35586e10c6e0efc27d86991fc6112402a908914260a5c379829703520b5450c85d709c6177c5058bbe8de71bcc50584e3141a1f8c5f246f397661f8c4fc463784fe1aac37082970a2606a42fd85f90c6e2914379850706c617f425283010936061449084e317422f2c7bb85e517e1291627d8513148a0f2c8614a45970217a45b9477589ca0f2c829463784fe1aac370867105de0a5c28981a9030a13ec31b83630a0e1dd44904a3f8bbe39523bac05509c2138c3ba8b4517422f941e8908907ae4164506492192420f4429c49218bfa1294180849b171a2eec7bb8fcc8c6f06a427d827f0d561b8414b90cb0c6e0f441e58b6e84ff015414b827f07560f441df8b31211e40c4480cbb7171a4444518477589c62eea13fc1a90bf617e43798ac7052e09fc553805511fa1b8c7b890310a2606bc14985df23761dd247ed0cb0c6d1dd62fd8b851ec62df227dc5fb0bf21bca13fcaa700aa0a5c28981a920621dd45db80f509f609fc13e8be914de138c014846f8a7211bc85044fb80aa40c48478a3f0a0e0d8c28981af052617f425283010936061427d8bed1eee2e74480908914121f8c5f18a130dc23f0c7f1812b152a01ac47e49018c623f0c81e8fe289f7015481885fb0bf2177c27d48fd80aa1f8c0488be31f42284c08486e514de0bbc014807a8eeb0a5c8478b890a2601540d781a90bf617e4293877511fa422448089211426177c50c8a450fc63ee45064a458bf617e47dc8be49433141c2fe85f904fe065c5f28a0d080215d2490c2970352144c02a81af211e2e24293877511fa24043708fc314ad240602a9089052629145df8a1101ea01ec0148a7304fa1f8c72a8a130dc23f0c7f1844902562a640358fa291fb144c2fd85f90c620bbc7e186e51fc614e42e584e30de62fc23bacb890a4e14a42fd85f9174a177c5d086f384fe3ee227dcfb917d1135e2948b94852f06a40e88abe835306a408e81dc835314f40d4428b91fa248416189008353061427d88dd052e1bcc0d4811d0bfa)) (q (ReplayFast.packedGroup 6 0x10425280f9080e13141c58389098e10ec33586650d0a41e414b466ba1ae0644506826f13b118d65898b07076e2c2a2e2c9d10b8742c42c844c389f640ac57b85df15e5107626b8409159e04742e18635083a130c6e08ae715d6268c56f83d109c2282c2c886e103b63f0c3cf86df1441130e08e84c30cd6139c0ed85c50dc61b847cb8fc30d5a000401589bb136e283c86386cd139117162e28b8d0de3144488945c5939a444c2e287751749130e5d78bd313822e5407a84ed0772130a20ec6350a3217f42fc84ff20b215d42c486f1175e27045008b95083a2f5a378c00f0de204742fd866b0e8222ec2af81db0a1606d4889889f0dc615f47cb910314111bc608e86f28c6b047431a90590b121bc4379cdc113462b7c4f1841d15dd1bc60fe8a0113f226543ad89f48c6b04742fb863501ea1bc45758bd315ea2e62378c63501ea04740ff8ae715be138402b8a0f1cde27cc2078a2103b61b7e2fe852b046e161231ac11d134607fc4e245c38812170a2fbca6b1765170e7c3811d03b5131608e85c3098a2baa2e1c1ff03fa281228cc11d05fe0bb410a9059148d135e2048abf09ae2b3c08e85c31b822dbc2c48bb70a1a3e9c08e8dc116de13cc01c82f505f6146436f83cb09f626ec03485f7220606544fc82630076022c07080f9039228c45858d1120c2119c1a090f28bef04746e084f300723dba2e1c4d7159e2abc2c48ac50c6a142608e8a9e89af2abc2528403081204742e185f70a121bcc26b86f91b822eec378899b0a311be600784d7023a17f42fd83c30de21e442c88af309ba149c2ef8af689af003c08e82ff05da085c2fe85fb15ce2ebc0ff88b90e860eb42c884d709b91bce00784a50806047417f82ed042e17f42fd850b09ba1bcc57381ff0e851bce28786f90f2117de20485c3094a100c08e82ff05da085c2fb86f30a1e144c37c88b903fe2bdc3ba8ad28df30f0c28c86df09f62efa2fbc5a7023a0bfc176821708120af424d82f515ce2ebc0ff88b9075a0f042c885f7172a15dc88886f902f21c14307884e8de713ac08e86f307620f0c1e58dc114d626ec01c86ad0cc2199435586eb14d641740e4890113fa2c2a379c4eb0a721b8c7b8836c8de313ac01c81ff2345170e08e8bb315d62f4c27983c315fe143c2898e550eea2c5a204c1cb0811131610089e288132b3c378858b0f2e047417f82ed05ea07542c6823d042e131420489c917922edc4f983cf0e821bca204c11d0eaa170c5718b0f137a10245e24755823a370458587551765170e08e85c3134e268c4e28755844a07fc39c86f28b8704741e780f50b862c5c5758753844a145c02a90e3214d170e379811d0e821d4c0ff822515a513160ea811d166a2bf45988ad7168226ac59e851700aa0f3c2a384ed140e41fc5a487550b9205fc0d787730cda170c26247558bf617e416a81ef0ea9281e59a814f14f91e5e17f82f509f608f455382fb05ea409415d8aa3140e1e5c5654a07a04a29da3cbcac5044a0a6c3a786f38a822372204c1ff08111bc6567800f156604742fe82ff0bf60bb417a81d50b16163429e8541047a085c26e86f10de61e5c3a087530afa27cc5a046f19376269c4d589c90de227124f9c11d15de07fc5f147d98a42174a3dec5c911591e9607285648f2b17ec17a82fb05660ac42908a6289ef04742fd82ed0bf20bec27b89f303dd1c6e212848908811c5617b82e9050d15960fe871a8a0339d46e04483801e028c7fd4369801e14045d340fd801e03f40244367801640821b2c94712262a444bc43638b363a6a010c9eb1e5a16c200ec4511c45005e1858b04801f1f6438a8a710fb21c541b28017003a120c247800f06d2035c010400f801e0d9c1b1801d0f7a1014503856489071f641b284830f4a1e548a18b2e8907120c3ec47a99c6e1ea471047bf895e299a1b2c3650fb11e661858a5686cb29bc5848a6f0e2a120c53883650f31008601087be965337fc0a88d40964305346ff4229817208a2169c33505a52c7619b8f648453377c1144879862a3312169c2d321d51ec619988788f53104c67e402180421ea43d8436580420d94717840d1cb92be610181fd1d6929ae08e8dc103fe2cc2523c2ff15f11f3619a91788f6300841b28e2119f61eb62088e288f53103c2068d04804300843ec8565148e16243e68a6b0e291cc60ea859680431f6438a83650042005c3de87ad06d2122424781410e621ec43ca81290f520e4c6c14b098c26120c3d24b03819e2a6a4f9c9f3050d190e1898642952b0c4c54a463f83fe18fa57fc0391f29299e0678a6695f3047410b4aed823a0bfc176821695a3044c0ac47d9801e008400e80170fb2291c3db4ac78a6a17da55dc6150ada45ea558c56d143d2ab630a8566952f0b641ad4a91864e2a4254ac2d31b352a4e1d98c2a95230c1c5bd8b9294d729ac24787a4948f0d9c1b191808e2b1c542a28a468e2b1c5425d86130f490da62fc836706d2057c54a4a478976184c52387150f492a365098d86950712ac23c4a7f86562c22525ceaf1cd6080c663471594962a341da8a7f0e2a2a0a546c36314fe0d947074a8386ca0d8c5418ecd079a3b22541c3bb076a3b4a525ca4b06ca0d8c5498a8d039a2a4454b8e8f1dc23b44546858b0b1a2a0c76e86f1881a151c3784a99895612ca54bca93075a38c254ac4ad0951) (ReplayFast.packedGroup 6 0x63e070800d0036046416a82d7015a003400f81171922064c089818f0ec9064e089873a831f092c6524119813a0464070818f05aa0b5c39d873f03260a1c16e8ba2850f04640c782d70e7e0b5439d830701c21ce438b832306861a8432c828705bb46545488748850f1cfc39c83230e8e1c820c9c0e1067a0cec39087390e2e02ec16e418f823203841438739031e0cf439080d5017633da0c7c1870232374c0c28dbb15522aac266818b05260acc1588f5f031e19847cb86ab0dc6412c6fe907f0756151488a8e02831f00c40c9818f1f7e381413184f10c023822143c185023236ec0c38dd303160a4c110833b13520acc143866d1f2e064c3ba8e04850f412c0d58dfd0a263ea483f8e0307c2308208cc2bd02320a1c19d8775830e0624660858704791dce5b68cc0850f027415e818703160a1c3909195067a42b41594287813a1ce40708167017603543b98a1b143a003400f83351ebe0c4c08b873b0226339208cc09d057a003400f818b030a1dcc167873b06260a1c08c8b110e951dce168873e8ed31d9c6e381fd1be11d9e10182011b711d1e51787468eab094c79e47438a464232381c5c9102d1be60b8882c848309045da80d28def004400380ae8de70ce48bc46df825e0b0c2e5832b1e811b3625684b88d630cfc06781728cd7022c6104645848a0d12317c32705a217de8a6834d0f310da60f38f7f04763d741b482148bcf11144e784408bbb057435483468bb700ac02a89e1035d082e105820f0605171601683c50d6115860488043001d157e08982cb14ca0592170c2e10a9216ac2ba41bb80a206ea2aec06f0745087e255821e8a1f152c04983f8801f003c79c4115801e0452284c00f150113ee0078fc089ef003c56140d3801e034a274c00f174d0b8600782e089bb003c2b044d7801e285a09cc00f02711316007855c894b003c79344a1801e157a20ec00f232d028600780a086bb003c1ae42f5801e1372011c00f00450a2e7c584cf07f106d60da8d29081e3bca0dac40d0822347a0d4ca7907922912032c41d051613140da81a900ca12847c384a505ea04745598a9f158a2adc53b84e700be283a17ac1b505e9129617a89211f0e3dd427484a5135e135c37185091f2e13dc87e89ed1f6e276401e8745208a27c227bc03b21b513a62528ac509ae13a455944d7823a444c26b44e98dc23f0c83a8a1c89af2b642f38af6898b131403242f58bfa23f20dac1b50517019429a81a9023a077a0dac1a900ca3e1c08e82ed05ea0bec03384c506a6135c838828700ce047417f85fb05da022c0da81b100761754145821515b22d8c59289ed03fa1ef226bc221023a03845538ab3153e2adc2b28a1513be03e450e44c59f0e2acc1db8ab6898701041c444a58a1e14345f644a1883a01940d484a50bf6126c250870309d112967c3841d83520474032853503b1019655f80650352150400785fd0bf63f9c59f4065957e06a4567811d05da0bd417d835300ca0a2427b85da80cb003c56781a9157e107417a82ed06a617f425285fb0bf2135c261861b0b1a019420184c480cb003c03285fd0bf613e4020838d039a14f424487951f3a137226bcacf03520bd417683530bb6003c24d82f502ee17e42fd8acf03de06a420e82ed06a617f430d84fb09ae13e4020838d039a1c1c3ca853d09ba1d8c3b48b230e49135e56781a9083a135a28cc2c517cd13ee20e904709af003c2c684a5080617ec2fe84c58ece3cfa20ec5fb0bf2098c0f7800f04c6107401e85fd0bf614f42a084dd003e045a261c2f505da0d4c2ed441d823a107456c8af304da294a20ecfc904d609bc52d4409823a131456b89e904062cf21d2c055214d0a8e08e8ad6852f17ec2fc8503074906a65538409159e135c28c841d052e41642c482a30392129424d84a1035228044fc85c5079a239c27d902b100106a617f82f5047a0474252849b094206a42ee8dc115ce0f341db8ae309861bda2eec5f9154607f411288a483532f5c5db83cd076e2f245ce84fb205606a22e2ca0113f20edc4fa42a38812135c14b9059159e162415145c3a2063e6c88a42a38a122b1455f90fd13bd0a5e26b841d052e17142e181c90545170e020849b05ea022c0bc800f008214642fe84a50bf6126c17a80cf01f2031c20384c502ee0e2c3a0889f11762b0c26381390afa22b42c288bf0bba17345f642a3852e102426b85090a320bfc17a82a3044208f411d8577017244442e181ff17a62e6458b84e72189170e5d4884c8547102426b841d0a12171414b80410a3218bc2fb82a30b8619141118d0d113e07fc5cc464581da2c4c583863580b619122fbc5c30bed18be25290d9080e131445c45f7946e289451d8a2d09ce07fc0308373109a008445d45c5852e102420e850905fe126c17a806700ca018c0bd823b00fa287415180ed0c5d0a8e5d78b0b09ce016214bc40909ae1074284851905fe126c17a829700ce01a403280630c6a05ec11d807d0b8a088c33585f703fe0a8c5cc466b91421fac05e884a8b8b19ac51b42978812135c20e85090082146417f82f50b8607242e2808b0c6a16443668baf17a62e540ff84ed052e08ec45e8a368d9b102426b8519083a14242e181c90b8a010404586350b220bfc17a85f909ce0a5c11d866b044622942fb81ff076e2e62335ca31076e28b214bc0e12056))))) (q (q (q (ReplayFast.packedGroup 6 0x444471d86e71cb50e9e1d38e45079e38ea1d3c3a51c5a0f6427c852313b60e9c6a581491b2119861e28e3a874b0e943308c33077238ea330c3a50cc238741d68e3a8cc30e943a0851d00c238ec1da8e452056411c72f8d4b0d66198435581af03aa1bea39ccd911c16052c6a543a5874a1cec61943a59c7600ac3a0867301ea396c1d286331f2e1ce23a0ce4d09ce1d043a38c3300561d262378e3a8e8f1d0439dc73b1c751d0672683b71c751cfe27386e10a711cf63558e7d211e341a39dc51d1a1a341c39d8e4d09ce282c34b86e11cfa32da39dc6731cb6162c73147399422161c72a46bfa0fa3ef471681d51b22382c35f87450cd91c9603483db01151b9e07a8752834314340c380f507a206843738e2d00a636442b08d4b02a63de42338e448e4317ac70545ef8bde391238fc5ef1c1518160058007028917e60b080a120e50da619d81e7047606f42fc831d06d202840b0860486d30c742fc833b03ce41cc746836886eb2be4664420b823a082a01bc03706e916ce16085b2843f122410f4713862a0d5a287c3b70f3d0ffe1ff850e8aa3158c2a84207861a081a17ccb4715110136520804c84af0be412b45f1859244aa163c2c91541037616380dc86a30cd442c434d863a15cc89f418b863a1d320c4c0a915c900560c58015062a16bc2b6834d0312061418a821501521ee200ac351031606142f885af04320c743c683450ec2092438f80a9002917c60c5856d0ade1ee226cc5f91ecd0d460c5835109b2062c0c38b1d0e8e266457644d989b21e321a8c351031513660c2874a86a306143a585f6851303cc2b24015801a005400f801b0f6d089e3928b9683171d040c3800d031200540c58e0d19823f9c6e982890756022c2c58e07044a1ce42e6823d067617c20c5c741015a1cfc0c4818b0e7a0b5400283510e26089c41485cd01721c841928f33172d089e0c5873d05aa1cec056873f06a21d0439c8323068e1a8432c870515221d248ca872102da089c307418b815a0a4c16d818b0e720a4c26c84d5030e136c2ea85c91bc208942c28e5a83170a4c056873f09aa062426d818b0be217542e4815f067e2b2c731830306360d1430d474185a202b439f409f8062027c7df422984521d0221ec43d01591d362b685ae8e970c745584747866e10f23a0ccf31a0a089467a472785020b6a2afc30b0abd17de3ea8345868a43043e443458e4e136c26a85d3030e17dc15e8345056d17de19385f70fa11cc616a828c8e4f0c9c39887990d421c143934731858e1dfa393d14d22521de2392c6a10cb21c1433d4723891a12ea143c76919661d9c1438ca08d3b26c4350467b82da2ef430745f18e7a1d5c39045cd830e062419f85cc86a30c1c184873a869702740b242e386960b8a144ccc10a8a1d02056c67b05b2061405682e50cf6062c14485a70d3a0c7c1a885350b9218343858627059217c234ec67b015a0cd416c916b0efd19ee33d80ad066e0cd419c831f0d3a1c8439287270e46078c129830d05821a5434387308d3b19ec05683370d3a1ce419a83370e9e1d34129831f024e0b043a3869122791d1e19a83370e9e0b04129830d0d121cc608982728d3b02b419a869d00421dda34ec01f066a005419c813f09b613542ea85c9024e364233dc5a7015a0b9433d80ad066e0cd434e874a8e2f10cc82b469d8ede1dfc3b0869b861a078c34e40ad815a1a6c2fc87d48d3702b4176861906b10d4616c8cc0815b00340c480150316006c05683170606012484a80b4815b02b434d87170e8e0d442a987308e8f1d2c056818903160c0c0c28a9d03fe2a9238bcfd90fa91ad635a8203040239b235accc303fe333234dc0ad0d3606143a58df903fe373a34dc0ad0312062c34d8303030a2a7455281ff0e951a6e1a88fe68b9b033c11d40ad80063d7c2e680ac8c0339cc75281fd19a502b6056869a83df357c6ba826b1aa502b618986b5030e00340c484db030a006c660835b0c0207bc2c680ad01f237c47028dc71bba394c11d8d0304d6088c3a646b58626003400f83511fda1dbc26684db0b720614730469b862613340c3800d003e136c0c281db1fda16e41a0876f030e061480a81131a7234dc6a380550b0e3f6c6a445cd80063d7c2e6800d003603840568a508b9b1734006801b01c202b434d8cc106a232e40798e3c8d37003400d80e1015a0c4c0ea860186b6163426d8185196638146e3876903de1cec1358e528b9b37c43b983511bf110f60c4818b062a16bc7fe8302869b0c540068189030a006c34d85ae868b061c00a801f03160504515814485bb09144f5834d068906a60d48a86850717343aa418f8b4e09ca08cc119031e35ac1e28d62831f0ecc1dc8d648233302c60483ad181903564c98a2e800b03840068015003604640c7800501aa02b4653828301150a1e0ff8ca4850715142f58cb081ab063c7f340058232001419a833d0676038406a8187001a006c0568ca319120a1c652400585ba063c08c80e1099a061c006818909b6062c0c2801b05260acc15880ad13be328465189dd194e425c141843d087232446548c9509e6001433086670d561ad4825837119560eac83f428382320384006801b05ba02b44ee818913be063c0c5818705620c0c6538caf0506055464842838506404a16ec11901c2003400d80ad19690a1e38b82230ea1) (q (ReplayFast.packedGroup 6 0x14470e84e514161b84501873d196d03ae6fb812501d6341a092c0511c3a03a472689291c7503ae6fb80e91c9a144c0288e1d09ca444472d870100023e52074c0e9186603ac0e08de082131a443aa40e981d6378427480e903a2382a074c0511c3a00b40928dcd035a03a43368f7102ae39140a8814d1a9636440848669205e397a0d6c0510cc23872074c0eb1bc201540288e1d005a06b435786b71f8618e40ab807b1c8a053407080e91b2240947168fe308921af20d6c0eb1bc201540288e1d005a0b8425e84eb035a070c72a42e180a20dc470e40e99a0e03a46fb41c381d637842c38b431bed049623780eb80a238740e68c330cc2014470e81cd186600b46fb81c71b9a04943198f97142203aa092c1c31a96014470e81cd186600b40e58e0b1bee071c6e68187037605346838d910ac2049465b41c3839a30cc0e583a681d739542c68e6280a303ac61980511c9a070c0e68de08387014472680eb186607060e984e880a3070c6e680eb186610dc71d83e51c8a0eac0e08e2d0a22014417086e11f8636f42878d911a0e15946f081870ac237dc34b8cb685c3070c6e68e3b0382273471641c380a2070c72f843f050a046a0e1c43701d630cc1f28528838303ac61986ef07b610dc72640eb80a203ac72690471c8a07046e681d102ae382a0e0c46f00a203ac72690471c8a055c0e58e0a81d713046f08e3b01d637340e081c300e20b8470540eb898237840758e2d0eb637da260c4c109d315946e644c1898210dc028827d09d20ddc08d44e980a21bf488085571cbd130626084e881d701d407544e98a6a01dc0ee44c19c1613040e0807105c1130629a807703bd070607581c31c160704170c14d1b210706028804b0382411472241c180ee10dc29a847f07e103ae21b80eb07ae3914298818700a2012c0ab814f1c163644084916f054e008c0e08f8501a64662075c43707ae391407582e11c1637dc21b83ab00a22b2428186fd09823954274840107f6167465b80731b22014c88c8dcd0ade1ae2260c4e10386373401584c085c30b8421bc0511aa2397c2f580511aa2397c21b8dcd21f2155e21d8528886f382c0288d511cbe138c02585c50aca37840e48df7186600ac21b843b22ba3954260ca1103fe19947cb86eb0dc6155c2608538886f072461980511c8a10dc0a78d90886f04248b78071054e05142579083086e3e1c23b45c588de072461983bf0c7914a62f48e4488df15946f0405180a237da04fcf871bc101462e28e4d013e11bc8158e5f00a237340e7872088df171404f80511b9a073c3378e4c81d717a472f409f8b8a39346a58c330052027c0758e2d08de0f4471d446f9866378402a8e4d1c7611bc07a84e100f6395431886ab133a1d6472d82210a521b9a075cc33013e37842e28e4d1a9600a41df8e3b0ce611bc72d84e101d639521d3c1511c150b861eb85ee8343396c075c5891cc5027e0288dcd1a9605440e18e0a80a3014468385c51c9a352c01a83a509ce378404f8c330db2395427f80eb0dc63e5c88186ad0d6632dc0f98e5f080203c41708e3b0342396a075cc331c9a0e9c0758e2c874f0e946f08e4d0a621a641d38531046e1b9e2a485848db330cc1d28de11c9a00d40c68a111f2e1b8c0758e2d0a621a6488981490a1a364472d8a3322351a661d5829081d70efc378409f874a3784726809f1f2e1b8c0758e2d0ccf273471d40eb80da426a04fd1030d5a284465b81f31caa100480040518b8a39340758dcd09ce027c0288c3307b638b471d850f2066282a028c09f075603ac6e683a51bc217147268d4b006a014407481bb2232199c31982ef196e39547cb86e509fe100407886ad0d6607cc72f82e1074f396c2869112813f03ac6e683a51bc2352c01a809f1caa28447cb86e3074e30cc0748666874f171472681c91c1618f4288911307760e9a333c5c51c9a03ac6e68d4b006a284433382ef074a37840dd814915ea0f4c6c88e2d13ae391204fc0eb1b9a171472684e720b232dc072808d03fa027a338ca1103fe1b6231ecf871c5903ae2e28e4d1a9603ac0148c33038a18f2075c0eb186607140758c330b8a393431ecde1211e19c434c863d0b8a39340e78e0b0e7217bc1ed86ba81d717147268d4b02a2382c0e18de1211e19c417780eb1c7519be38f8e448c7b38b42878e3a8b8b18f46e681d303a21714619463d8aca37840e68c3303961716705815702a239148238d4a8acb0e946fb43a79c8a40ac2f58e5e874b0e9471683a71866171470e86ef1c9a19bc683863d1cb6089437380e101f2159465b46e78b8a38741d38c33074a38b435fc0410e4919be1d38c33074a38b42e28e1d0dde393471d83db0446423c3d280ed0cde32dc3429059049a07fc72a45c59c76171468383a718660e9471686bf1cb644441d583e11c9a144c7d346bf8b8a341c1d38c33074a38b428b86e7024a32dc01d80f91f4e39341f086be8dcf0e9471683a7186601a41d583c31f2239322e2c3a718660e9471680691c7624a48378e4c874f0e9c70e84f31c7603d42e243a7805601541d28e2d074e393427385130dce40c48478e5b1a0e44441d587488dcf00ac33686ab1f2e1cfc8818a11075632dc82c8e54874f00ac02a83a51c5a0f641d386e71a0e088c0dd86330c623e5c3558a11035a395425e905921ae32da373c3a51c5a) (ReplayFast.packedGroup 6 0x74410b41a383c6091c10440ab867e057c2b7831903ce068c8648a4915da02ac0cd8a8b048106860d0893c8acb1a8432c8a2f130d146628c8e81127910de0e18436897b211c4228613097a1f9c3798821061612b425082d10d4a333c31388350aee15ac25986030b1e11fc2d38ac68ac315f46674557864e0c244f582450c5508761928245043a16c22a4c0db1a1112f625e8803004220f2295c25504cf0b54133452983ce0cec7a28b1514922bb40df81c2897b0ccc2948821097a203426b86590e0a19ec30681b10b922052294cdcb108d06862eb81a0897b2114423831b0c26182441a42d38cb61c244d68bd90b82048c169412182421f1c09087d7024214a43c484a102421ed429585290f120c9c35086a50e0a192c8b285490eda044c16581c5013615ac55c87c10f4212f42e48b0113d61f3c3be871d16061d7a2a4c1210f6a15ac588452b82421f0439985290f120c2c16884a10a32008466786a10efa1d7c2bb865902da02e48c6452982421f5c84a87b489d311ec0bc44c582260b3c7a340d585960c9406a44c1895e04e40bd44838336164223dc0cb018e007a21fc0cb23250d862b98f57087e42da1afc11302310486090835f08f61e3c26283610242120c252878088f720ac1af836109d21204260847b0e5d13064159095098113a62418793212a1e8a260c35f09060d843d18737094b120423d435f89821f0c26081210f0a129426081210f0a0d7c3e986171e6e10e470f44d589564042266c60f082205b222ac3f50045048626a84550982048419384cd09060d7c1b087d30ad6184c3018e2f1c3e40ec7c8859689ab13040908327099a12ec30987d2898312ac25a84ab091212e430987ca88ab048419384cd0f5e12ac22a84e90f75115624487aa8243120c090872d095a12d423f84d508a904860908483096a12ac260879c882f18a420b450f8c26159a074c4ab01d113ee1d083a3098e001c1c544f787161c6a266c481099913a630984b689bb175c01c412188fe120c09084558f3612243ce412188aa048480144db85a223a43548b5289af1a8467644bd890a1352241c4bd0906135c8a7873689af12f47fb44d5864e133225ec4bd08fe123424783270f8613361b085c70dae453225ec483097a1cdc25685bf0f9512f625e8483098b070439544bd89061bcc84a872e89430b443cc44838942120c8a744a18942131425e87d2898b131430c878e898b12ac24182d10f321a743e544c1a006121432e86d308a912f61b0848508f5129630c84ba8943120c25d447b88f60e9a241c48d091e1f0c23f845508f71b4c385916088ab0d84094845488df0a6c2ed443d82e2212221bc1e705ce096c10b8f5d008a007a20ec33b036208f411382f7057a099a1d3c5c708a50e965c1816486eb01bc745437399ba0dd21b4c4ad042205da1aed18702d90d3e37c890e868b033c11f42f582262432002c00506d10bbe00285f885c300142b042a3800a120a007c005001d0a6600288dc822b001408a4261800a0982137c00509f5084600284f681a7001406941c3800a13720cdc00509ad064e002875c8273001409c418b800a13120c3c0050949061600284a0815b001420e40a1800a028202ec00506b9008e00282f4803f0014011401b80ba413a00ac3311e7500362a28a38800b061c0c28005015a0c540f985af002a2a9c6fc843d069e16340ec40058336001400d81c305a208440c5800d003e061413781171a72064c3d9856b0ed207143b54211842209be18d87b30cfe16d43e2421185a21ecc3b58015030a07142b58768838b0c2c1a386a30ca22c620e1c5f703371e1c00dc01b0f1a135426d90110956066c3c1401b868a184c0c5800d030a006c6fc8dcf002a07f40ff8cb91cae15ac05a4005838a001419380ad038500160568005064e1c6419983310e5217343a841c583160c9c3c6818b03e60c7c26a84cd030e003400f84db087a3cac18a835305ae3fb42dc80150baa29645a282a315fa2d2413782990ec5070e1968770838312b480841bb94e61a820d0c5c90071066e2e980eb8b8e00e2074c425091211ea062c19b143d027e2ca85490b2d01d6246901880b3171c8a684850be901460ee803f03b100e60748e4d00a2387401c83c31c7500e66fb80591bc200e461980511c3a00b403a86e505de06ec683806d013e03a471d83ef07e603d429880ea80eb031472280591bc203a472680511c3a422c72d852b007230cc01684e50a72144471680751c7618dc07a86b70c7203ae03d80531ef6119c6c840c581d2014401c809f08fe0fca02cc0391866014470e802d01d239342728748807338ec02c8e551bee00e46f083a51b9a00fc0748e4d0a26014470e8a03125232dc68380f90422402a02cc0e91c9a00e46f085131bee014470e84e50a7201643718d071ee2018c3bd8cb701f2024471d8fbb0002416c1b940399bee014470e80391caa18fc062403981d2393401c850d034100e601c80511c3a03a472684e51f2900e60288e1d007203160e28dcc813f027c61980511c3a03a4726802d018a03aa0d6c0450c8103ae6fb86e30c66014470e809f186600b40748e4d09ca422c0dd8e5b1a0e44447168a0b1c75027e0758de1013e38b40748e4d00a238740e28dcd0e8a1b8c333409f81d6027a092c25b22f903ae6fb80eb1c5a38ec0748e4d0a26))) (q (q (ReplayFast.packedGroup 6 0x3a9c14181f70d2105660fa826f05b607e41a182cb02260814067833f12662a44676893b0d4a061c56d864b125a048c2438158840b0c3416e41f98596046c08989390642094c6ab861f03ef0c3434491710c3907d61378beb05b63744137835d17d60b6c1028de50cde10940fa81f7030e15ac702820103fe329c6dd80a7137e06941219035088e27fc26584c71f02175434e847c83ef29b4186893304a61a5426b41f583ee07e40fa8ca71c0a1f8c6dd466f8236044c69d420584de2fac10243a796ca3b1a16ec8df05ba24da1aeca850d2d09be1a8826e868b033c21f86b1105204c40f6801f01060402137c35d03620e9c36b80cf068a19bc414858105d209bc4a846d786ba0e9c48388b702260c3443986670c9e05944a3809b0d7315ac20589bf050d0e9e185835d03623ed41d383450aee333a1d3c35d03620c2c7da863d074e15ac193830b044e21540e2809b0dc61da231ec1b10616089c443426f84de01742c4860a8c232fcc67f43a7844e218a1aecfb506b9081e1518206874b0cf421f81730db203fa1aec35d116e238c1d391950dc90d761858205232a184437386ee840b0c9c185820511b2217467681130d420e9432c835c840b081436b8862840b0c2c35c863d048a1a843518659040a026c2ab888f230a05b2377c8d9152223d2308c8ab1522234a1d3c90702260cc4186895512a2171c242894b0afa1844384870b0ca21b4c0b283a7128e026c1c9856b1572250a22bc11308ae0562373c327068e1a84382914d0aae46544c246e590e600844a546e3937e102a22bc4570c911b6609882a28d731ae442a43859bea17fc6f84343858a094c0fd8327061212840e286a103ee1a520fdc32106120d0c351811304a607ea103c40b080e0e141fb801e840b1944102816483f71a24328816504e209cc10181fb040d1b5e01089168d7b175c5b280388d73008446746b78122037a229c39308a518fe257863e8d5f0b5c7ec4529863214a2356c5a1215d1aa65ee8cec8c5b18b48b242759e9609d2353c255051d005e2e4801687933b4c78283c918c91a767c582911fa115660f3833b0ab11a5e0a186968d3304ac09488668d2f173416d8d7e8cf70b545ad4677859e2412075c5d701d519d605084ee8ce70224081466f8b062e6a334c0c9019a007a0dec11d0379199e3828659036219ea330c1cb0b29197e04181da8cb70cc45e146479bd638dc1128dd68c8b0b3c56844c5861e13122b2c4e703290da619e836885070cb414144ef863a159201bc4ef006d0a0e09582828c8307a40f583f886470c8c1228b3a8c7f04e40bb463d86121912077c0ef184118e659b8b3314b900fe0ec81dd007e022a0dec1e70379146e2e78e9a88df146c23744038806368a31bc54100450e6e28e839a886f177c78a41bd837a10dc07e8302886f09740df84368c57346c0728cd0885710ac3ee421b843616440f590d48a93132c26390048983010401e8442826b065c2a44125826a04920aac1db21723e1206cc01900160364260406d80da018c0ee4147828e301c6108155185118a637b8b328ac716d42b140bf87a60f1c62540bb817e02ec43740bf817a02fc42b4627a04602da310c319145101361c385030099187e3518cec8c07079c41445f98afa215a05dc0bb11c117de020907a8beb17d42fb83b1152517de71283cb184917d67078e15077e308a2f7c1611715176e17a8d4c8a9b153404b83f88b9b0b4416485cc827b04f409a801e8ba30b6c70645cd859e23ea2b8c2550575158e2b885630045153e2e885cf0a9d1716193833111b5096e12d82b08b4b10ac2d2459f803210b489145658ada3d722acc25b09b105e6257833f02f205dc09980d28aa3005430a81ba8a931c548a5828c880705246b041bb802a06ec2a48551228615ac3098603097a12ec25c849922be100c7f8902b1fde2cda2a8c015038206ea2a4c1bb097a00548a180ab0166184c65c42df8596044c2ac41bb92aa005425e8171123625e44c281bb05be22620ddc98502e2246c0dd88f50a0a234c193809d038b0b340e241bb82e2246c18381ba8a0b3d5c3a5850503ce057c19f84d912d6167c0cd85510045081633b83070646078c1028f6a802f2b3400b45198b92248a1a4c33b22d90b7e33a865909ad0a561bd840a8413172445741698b920a5207bc5c9126102ae04e88c8802b12f44c8897b002a03dc47b816912ae092c46a830b0156146444d40ab861615bc193833f0156247416581c5199e026c2bb82191cf6071c7b2416981ee23dc30c882b1136261c33a865b0ca2082446a8311013a05940898a27123a24f40a185d705b2049c2e482c91b4103de124824712ae235430c882b062a15bc1aa889b0b2e24f419780bb0a8a049c4b6816905922d3a00ac4bd05be255c00a889b064e159457d4015897a264400a898705be255c185833f095a0c9c1a486a70c8e152407b896c8a9326444c684db895a16fa16fc4bd13221864415889b130e02f433a865f0e1e3adc68c860f081a15dc75887430b29005626d88f7097a261c05f857d002a0b4416f8cce89b7255c4c884db11ee12f444d80bb0c32152226dc82b132103de07b8b0d09b516d62fd8e8c8b5f065c79440f780f203da090c1210c3d1676090862083770c8c12481bb0691163e2e48934848342cc0a04209862a15bc38981e70b2e) (ReplayFast.packedGroup 6 0x83609a845f0281035e3018e77018a070c0cd833b04ba00dc008801901a206c406b41d784ba06c419d81d101af146c0a09006806f031410c81991cee070c0cd825d0c0606c401b81d103a6401c08181d6806f031410c81991cee070c0cd825d0c0606c406b900703ba084400781d701c2022419d80c520e6079c73b81c3033616d418a896b0b02165c30d82191f3206c474d825d200e0ea41b1857b0c0615340f98221052609842588037037b3a044404037890e00dc126855b079100de34186811ee21aac0de8e991aaa00dc74741bd93ee06ac2898ef081af031410c8199067641cc0f38e770386066c2da83150b023d3c30181b1039e165c30d836914a2040c0eb80d7026a153c0de801483af08447aa41c38ad23d0a0dec1c315223a043ef40cf986a35340a98e46818b39dc062820d06320c5418286030122026c0d880cf1fea2fbc023804303b6151488881bd12120d7c4a241bd837a194435184a0837b2c6448a40cf818a083418a83050c0606c406780f903ae0af422982271111031630180911cee079c19d81bd042e0314022819b015e39a433441bd8aa615a400181bc88a725642cc845312ae12244a9445392b2129443a912711ca166423f859f128a171c58f870b129a1b4c22945998b5621d42d48598894b25342cf8945072612922d5cff712b116a680c89588b3f25642cf8875095a16fc4a9459f8b3201d44ac459996e2255a2bdc5fb0bfa008a077cde501de329a2bcc0db14b915ce30081ff040232f22b7c06f1a9d0076509801d00710286050810287933af475d83c71d5502fe40787e90d52205a03fc07f017e15bc1e483c51db515be1e8901a8ac720143f48827107d156e2ad8ea30bda3ae22adc5eb0bd23a822acc5c7066617ca2aac5771ced150e2458b7f15b9070e5b887e0837f0b5c4fd41bd83ce0cec2da819b03ce0cec2da8f65037e06f40e182168a7f0b3c580451983ce0c547b690730ac50afe15f830717a913f619c9116831716ac0c54457859e115a0b9c3a3182a01bc0b944e39ea61e6226cc4c70992402205fc47f017d0d5e18b835689af05842cf437386e6370225fc4fd0b71125654881ba883b15dc20e44559b3e3acc2268eac880736b4784844d1dd90fde1028038874f03ac25e4323a32a06ea0c0c3230fea06021c2c55300061f721b0c4330fb90d5e30a8356813307b406483f7014602621aecfcf1a290c6e18d8014869b3e24846424587723bc210dc24504350d0e6a6815118690c6e22480ea85bb36ac2288ee6853f14fc2a18022852b34b477b840f1e150a0e0f6880884eb0c6c304426f89a216b2122c40302a20534699424394aa42ba10dcc19188e052c60742058b8e14620f5c0a90ade07a67ff8188832f065c0c44191819611ec151829483030c241228ae0807700ec805416d8816101c1c1845480ff02fc03f413585ce40b205fc135017e0f2209ac3c1079a0f3c62740c19c8230b40a98d46815b01ac7d2802e814b31947ef83bb18ad01fe8208c6280bb012c1c5404d810a01fc00f4005800a425400280c10ae602a457480c1000a0d340f481eb05e20bdc0548573043202b418e8f5d1eae3ed485b915f080e32ec24f8135157201741b084390a7a0294026821b0db6084416d83a6826b16f487c85850a8a39ea056c0c1000a0c748a081e9015215cc7ae810301fe01f406f40a582be136402681e902710136087847b02f500160608005032e0134102856d0b5e2ba445381e9014a18fc35e404d82da00140268567112a06043ab8932809b06045f580c1000a065c13188870ada405c2d78ae903d624cc093813503222fd4056853d13ca01320c8c56d03e61c9c3138d8f1b1635e427881910cca1bac2aa854716d101360608005032e076c07c8089009a12543084135863a04d43138d7e840b15b410285ae830303040028181040b07ac17890170ada2ba40cb82d5014a188454780b7015a06e433d4181800a03042b685ae800b00140b6cabb018105660038116800b03040ac822103e603842b680051f6a0b6c7028de5049a1a0c37484be82b3251c477815909421a84539891682b323bc19388a30d421c144f5897082430c1c13a88a2800b0014066867505de1562060c159024215ac58888d102b204842b58b11212a25440ac81210ad642540608beb16220c24193855a81830564090856b162242544a88159024215ac58880c1232a0602060c12102b215ac58884a10d42225432c866702da23cc0608980830318bc4c540a7814e040a090c8cb02b2048455689768243251c0908beb06120c9c1a386a10e0a24cc2e49164824304840c088ef019e2a6c193830905a20d1c3508705229a25e20c0c245134a46544bc4121928e04844998757110d048609088ef05a218f2090c159064e0c2413181e3048a25dc2b38b110aa616242c68323070a37cc6f786a10d4615ec2bc84e30d2a06042cc81210dea16a20fac5ef054505660fa8159212a0c5c30a863b0c0e169c48984c50d0e19647d8888683eb05641379095126505661378159116e22c445581f519d905661378159120e23fc0fcc4a103eb172467886a082b30564089826f124a07d416d820511c61efc0fc42058b920cb412982c1061a078c32d86950d221a1c2f8829f098a255409189470b4e12bc0bb82e50cfd07e649285c9065a094c16085d712aa)) (q (ReplayFast.packedGroup 6 0x6660b882cb1ea104f60d0810902ce04f40de824904220784435819911bd08460b888630b3e06660cc874a83c30c842b6831d03c206341084199833205e435e41e1864215b410c809b038906f62b6831d02e224944398907061e044c12981bd11c60ca4108818d042e08640f0809b0cad084612982c1061e09941158288837b14144a3413d82e206f410882c104a608ec45b830d013a044c09e423b82e23e4c5e74211920e092c45541f792860d3c49681fb118106f6492824b116106ce0598ca50b72232a0d0c109127e06844ac82c5087a247c1838bcf12b106860848959034218bc4c841a182ce22743df88f9021225641858989127e0b142b0410982ce042430a889d127e0cb42e481a1131218343858693059200e435e87bf09fa23e485581230afa1d547038b27123d06862e482c9065a212421e891f02260c3c12985b313221834384870b0d12192c0d9897c8213059c0d08109113906ce48f898f0a7e150c4b74109927e190c48f8bb111ae042434d88f882132ec4321893f065a235c48f82c104a6044c19c86bd0b9212bc3df81771092046409181f70211068654b8abb212a24cc84a88cb0342425448941a18622001484a85b9062e094c160811302ca194c34582730b4e181a0b3c1b3034208440de8dcb02ce42544998a7f0b922364413891682cf372c0b381710e06158a108c005037b24fc54b8210834306f400281a0842329fc48f41bd8eae06cc492881702e223fc16585d08367059c0d981bd0eae249440b8a6d02e223fc45186a10cb21c4449b41bd800a186c0d9c61503431d5c49f419b86561a540f0829c82d7084412d801e827b0cb414482e302c90466089809d1a7208cc65240d185ee2e3a01fc03f05ce331201fc1b105ae0d4c19d8119056601ac85f90df06b63314174823d0b1604f401f81d90752006406889bf14f6050208cc2d71351031630c8044814b02942c082450b1e316204cc5c70341011619b835905ce449c1a985eb0366026402284b922d2409c24b8143080a043c151404581320cdc1ac82e9008a02243918101069a4392022c099066e0d641a981b30bd60ba452f835b2292449c11080e1068208ec06480c5020602d40129023008a05ac0e58f91047a161c1279125023221942818d811822075c6c241198232140c0cd84ed022606f2127c25d0bb506f60ca86650d0a093c6be8149183d066e6e08c1b077236fa0b5c1030476032405a80450cbe446c2ea40c5866e0d6c1ac82e906a608ec04c81b30bd60b9c89380e100ee073c0ea8083039203e4334823d22220314892814322a9031619b835905d208f425d847f05ce0d6c15e8a5f22f208841a085bb092245f4091905f0b4a0314280819b09be06f4089816b10c106f62f8824f0bde1a0c7cb81bc8be3356c6ac83b71ab917be12781fd0d02324c5cf8c9681330cdc1ac8353036617ac1738099224e022439181010206050c0648047003e043c24b84b881330cdc1ac8353036617ac1739127068617bc04c84b9003e45a424b8ff88bdf0d0c1a983370bd60d6417482e706b6449c1c4912502864554334823a8687020c1a145ed9b06052469f4127824e1a6449845eb866e0d64174835b0bd608ee11d81c9020117ae25d833714be046c21d848f066e297c08d912506b20ba41a68353224e44940a18d931c5e38f470f83ad10c91756330823c86a71cd416b81b10baa437c19b8353217e418c174882922da032409ec5270b16076402881a5027a41922eac2d70ba915ce2b98bac8b4b169421781408bab0cec7f482e703620aca2e1c33b22a516e604e88368b6b36640ba84228b63148c8c444f7809613da2d6c4f30329012e38d804b0e0d0aa60ed81df05521ff210fc53d0c6d042e244821f0216451a2d5c3270662238a2d4c5c91259167e46c8249120d16666d98c79029235ca2c7c581076e31b22c0c0a5048a0f341da8c5a848b0f441e78244814b02947ef83d3077a3ba22b4c3df1a21156e7218c2f029e363218cc3190d4d153e86080750719140e6c585031859146e21c90388a0705246a344a59b1a05246a4424d849a3e62093c699024e22120abc1571b0d1286281860a890f11ec083419d833a12d21e4c2cf14d10b7e18582de86d30c9c316436384222ee400f435f8b8e163a1a1c04702050c1646b80050ff105ae1998b4b02d50a260898ad505110bae526899f029229d2096c619225d03f602480fd05fa0bac0018553042e04b20a8ce05185a05446a3428984a6044c689426185a20b3c483826102e2208a130c2d1000a114a12ece2f186a0ecc70f41e9815207a2107c8e30b62252a106c3e700820e320ebc3c51371070e188834a837b32547df40d787e209341f740cf86863832062c2f5037900de062907303ce39dc30181b10676070c0cd85b5006e1624107858701ae44447278e3d1c5e0edc06741bd992234e469a8d410512351209ac11b024a124206bc3ab019f373c7278cb91bf2170c6f140378676031483981e71cee070c0cd85b5062a25ac2bd825d1e9e180c0d88219033200dc008801901a2075c06b81cf022e06f41068261026a050406785a5218216ea067c61b019d09862e7908d07e108362a6820d0b9e42342cb83ef0c3609362479100844f05246a641bd8c0600dc0688e77018a070c0cd80d7003208640e7801103ae44447cc85f50379) (ReplayFast.packedGroup 6 0xb1e19e8362858b0f0c2da41d7805a075a116c089045900ee07c803a8587404400242c188a6209215fc50f0489083627c820c8383070400242b39a22420403f415980260562156cd17055a339a150c3c100950a762a881bb22f60052144c1f30dc615ca00ec01d151901e603c804a85070b840a3427f85a22072139c08300fa007a127c041049d03ee1ff83f9012e03ea138c4a5185d09964e8804a84bb025c07f425b8b7a3e2a0d4c3ed0352012a129c0190026037a128d143000901fe03f83f30095093e83d84a10715091600280be845713fc7e342178726012a0f8c2d703fe07c407080b31b39085630a8cb8841700fc41441ff82e207fc48f83170c2a0d5406e41ff82e2042448381ff10c609844cb891683ff05c448380dd0c5e465448d41fb83f60e8a0fec58b1a9e02920fdcd4f0a763dea0f0c5830a7a14ca0deca4b037a32fc0ff8cd8837b07f41008e82830b10ac0c241a18c5603b40798c8a814b0fc4052804a83371f7483d4199a24e0d1406e418f81ba02fc8ca81bb031e1ae41b2418f91562a4445b417b82be12a404b817a827f0fbc2fa804b83f6012c09f894482f3103c714413f809607ec09f886d02f22dc44a04179809607ec4a1861303f6012c8b48942827f07ec0258943095a404402581fb1289042e1898339095a2d1c4e590b50c3204b454a90a4809708ac415804b212a08ac025818f12b502c608983c8809706840cc804b045606f41878113059e25a40b28961013605e40e188c3062a0784476833703ce3db41b78215031a082c12882710d0e1a340cd864d016204fc28c84ab1f12042a0f0c1bd12d20b3c089819904560cbc534896d0c3244920bcc1bd12d20b3c0898199045607ec0bc832f218229a44b641bd922206860d081bd12d106861158617152a13540d04199833222020dec22b0c3244940de4199a12a21da025c22b009606640f086f310be08ac0cc81e10de6185c2b3887a83c3194410b8199212a012c48541bd952a07820ccc1990096194448882171101066611584ad09721864115413f845625b42428645024604a485a88808097012c09f835112d104fe025822b0c32066411586190ca6192c327865902260b3c09f84ad216a206c25b413f910208ac30c87b1224a25b2025c0b104a60c3c13186530d1608ac161804b05ea04fc4b4404b816208ac30c82630ca61a2c325864f0d1e091408984c5058e169c79b896d0956122438d84250e0e012c27b84f90bce11e408b84c9037a09fc26b42458c324254415912511021b7c4b6423b9b2e3cba115c96f212a257a10bc75705a602c2109c62f037508462e381ba83f70c2c10b8213042207ec3098b7105a2333c2bb895d0ad6164a10bc21109aa07ea109c21103f6184c8a181c1109a0c24069916910f908460fd8211218225a2108c62f12d907ee0fd882d0422092c04e855f069d08460fd882d069e23044b7832719da1a844af86590e0a259451789eb10fe141447541fb800a25ba0f0c92b0286175c4328db4837b078479081bd1e4907860f085df0bd23c7a0f0cf230bc23c6a0dec5e51e3903a619986590e0a2f6430691610246170407481ba831f185c89287cd034105e64768945018a20ba09fc18f1e6d04f66468c87089a323a099c1131231034e2e382d106d102c6497892d0c2624b48b481a0815f072409e81cb054e01c40f08f85037a0fcc057857b09fe0de41be838115da034c0bc813f1f9e02c407184090fed034e0e481cb037a0fcc0f080af0af60e0409e82a700e23e140bc81c9039606f41f981e1015e15ec1bc838109fe0a9c038813f00322bb47f240af827a06f403a82a7039607240de83f103f604f4236847107e601c40f08f85015e0dec82b8211026604e4069828284230a9c038813f0ce63f3c071801683f7057c81186c0815f0724153807103f60844811813f003202ba108c0170392072c0de813d03c20a9c0388f8502f2286452841fb8392040c09e81cb039206f41f8847103c20a9c0388f851432299c0e582a700e23e0c09f8019016a079c080911b046a0c0c1098590837b07240e581bd1f0e0292057c017015e29420fbc38b21760e220decf87054e03740de813d095e12d20dec2a700e204f40d38123057a06f42e08473096a21fc4968a611f6107860e4813d03960a9c03881a7073a14c429780a5037a12bc23b8425095e12d44b341bd82460af409f810d08ee12ac43f892d1f62197434985a9054104f684c81cb03920fc409e82a7034324ac26e413d8396072405240bf82e2005e09e87e9002e1d5c40b4017817e005c4248199862e0d5205fc13d0fd2098441187990d4219643828017107e133471e4017827a1fa40cc882304c20c9418581bd017e203c0cc813d0fd2208c00b852b102d02fe0cc813d1046098c05f819904c204f43f48823064a0c2c0d081bd900a268441f41a18332098409e87e910460c9418583470cce1a820ccc615109104f609e819910460c2c13083690b8e0c8a09ec13d03330ce442c884882cf184c54c4109861e0c2c48340dd8212068406e8005027b208c1858817058a208c381836881bb04f40d0810902ce05c40cc81bd01ba06f40f088b1013a157a0f0c1bd057e1a943258321059600140fd82df0226026c46888cb0ad62ae429f81f6837b05c400288b70232241a0ccc1bd02e2066406ec0dd11fd)))) (q (q (ReplayFast.packedGroup 6 0x4dc06a81bb0252034c43940d581c204cc0c380d4826f038403c866a800b001406e412f80de3e32074c077061a05340ab406d87a20ef202cc12f0fca01643ab881280b30164405806d21be2072036c34104fe04bc3f2830b0682005c5cb86a101d220ca02cc833002e04bc3f2805900da207202cc12f0fca29fc409833500b220e2097c12f103a005c3798838825f0d04109919503f2204a085c3690029036628680bf86da1b3c1b7409d9b52113c781403f807e005c30987fa80a30c2c667403f807e014425e406d873a33b202cc31722ee005a028c017224a1fda01fc0170c5e1fc401f87ed0892186454a87ef0b96175c08587ef002e186422487db025e050c6da403f859e121401f80170ff61bcc2ac87da807f005c2d38f370ff5007e04e88c4800b016416b8005007e06c4105918d037e07c40f6813702620d5400f858b00a100160d08059000a005c0c781a100b20b5c0b98005017e005c0e1909511f201b409d80d903fd04ee2a28a3d06ee09d42c8849f07ea111c137858481b30efc36d807901b20b3c0ae40d982d61922036c33d084a04ec54d80d914aa045c245824300da0bec2fd85fd023a0ad410f82a880db2a6c09d84af067a057c254817b07ea0b1c00f85cf043e01b20b9c17300b206841a888d6834321e402c4173800a005c0ff82cf00b200141888553002e02740b986550cf2068c1df80bf03fe07cc16b81a70f16016400280170342085447c41a185ae00fc0d041a783e604620b9c3bf06950166002801703860cf40ff9195037618bc24285c708ae048c0bb84991296016406a8a3d0ad6256202cc17309260df2002d19500b209840028199034e255447a8989061615820d3c0050c5e256202cc2d700b105ae382833113d618342e3898480b30cf47b08199000a437c47c843f232a03844c883051312247c1678b1f0662078c2be870d00b219f429a816b074a25f20b5c0b9018e08bc0d3805102d50b1e8c582c68387070c00b81c1131d070e0708133067a21644c74133802e07fc4a880dd06e2005c0b8898f002e0984084813312a2048427181c302ca026c46884ef11e20f0a215c56f0b624232211c06f027d108608080f10799106e08180f100fd10661b6840982ea0d62202c6f71b2e0502201c02b00f50fc61f88e10877b0ef476c436786ce3ef2112c547044a145c2bf439b80c20e6a1fcc46107410fce263869c87e3309c1818e2087df308c1878e0e87db0cac616416782ce22ca1e6c5950ade04fa1e5c0891b6d0176208840d19f5004602e900d098e0f340088f8a87630f2c1d88c23065230aa1d8c2df07610f566a08d4505be301a1e9cc471d820cac76243b19c2a0cac1d843d187a20b9c1878c5487a331841958ece840f0cac1918edc8323064425684b5067a10fc0bb84910262081a1e7c31d184d0646256833d1cfe05dc0988190879b13241c183f887970ec461343c99e360b7c78543c785aa2f421e2ce1f1c7a0b9c71743818a461a72141c0f905050cbe197838085eb0bd41e28e1505ce38921e2c3290612383a1e1cfdd0f310f060028016877f044c0ff42f59c42384417a8e32877b31ac1818eee815b02b4080424582c23d6a0f8c2e520cd063e0f880dc81ab005c05f891312e2251c12281f301aa25f4059818f110d0eee43c80dc848b09144a343b981ea075a1a2c515081a0d121dbc33b03ce2dda1d9c3b31a490b7620182dd089e112c6d343b5876a0edc22784511a3d0ede3ff8ce8876b3484695844d19dd0ece68e844d19d50d5e2c6807e848f235c12388f906ae289c44e43b19c660cdc70843af85ce33e21b1c32d042e38821a2c363068d016e02d840f06c60d121d6c4ab1f3d0eae35586e106dd0ea684e8a8286c73f4c1b14395800e0e321c0ce15070238fa1b2cd110aba0402128ce3d1c3e0ca417383951c9d09160b3897d01ba0d04122891304a2005c1b28ced0d4219643829195110e290c307855511dd0e7607486a082cf232c31788c9118e12240b388cc8733381c617814d1b190e5e63b8f0f061e3bea186cc211c02053c6bf42cd96e20052120c3671fe2090213ac2331572046a090c897024209d443841219106225444b91430242214213ad09511050116022839710a1011602282cd04ea2a5c43842cd859a2252022c895008a0b363098896808b0114438827584ea225a022c895008a216c0f18861061a225c42c916911160cd4449857d20a221a2116c2d5036208b213ac883112a0486309832704ea15ac5c388610236169c1668113038a35dc1018120872f22548a18896841f083c4394395a10238ba1c9c017095a1f842558b7109790e261ed90928423084401c432f87120ca41978e308713384c1698e1087030a84719437d842e388a1bdccd519b6113464f4379999632642268cc686e3465424a43698b8e0da203dc3ab00f50dbe1d5853886db0eac2114363875610821adc3ab06d90d661d58370869f0eac1cc434787560e5a1a2c3ab07290ce61d5841a80970f5402543378796012a197c3c700950cb620c804a86570f1402543298786012a191c3cf00950c86240804a863b0efc0254315877a012a189c3bb00950c3e1dc804a86130edc0254307876a012a181c3b300950bd61d8804a85d30ebc02542e7875a012a171c3d300950b7e1e8804a85a70f3402542c98a6e012a0b5c33d02d5) (q (ReplayFast.packedGroup 6 0x1aec4ea8db11caa006c3368f9703e6068422d818f0292415c87c8d7119c23a1c4ed802709be131c0ca8f8b04c6047a0f9c2070d7636c40f9843b029235c2103cf1906463c320fbc01121023e4400381bf1e610046018808d1dc643c46d280110292359a008c0311dc63e44840808d1daa081c0c78b74801300c41128ac11c2e13ec0d0801103ee00240038f8b0516131c1c38435048508965e98b7909f20a62061c6dd0d6502360188c5118ea13e4291808d0d3e0e2a046c52309f2271456090811f223e1c14881a1000e30fc601838d031e091c1fe8c6702762ff4073858b011a030c63d4031845231440188c6f05a6319a018c22508ce00c487a8502806308940c790f9186e139c2338c1708ca395422d81a1138a2b0482b8bfd1f0e00c461f801b0cda3e5c0ca82630bbe31f481d825a844b07cc21c822518f908a616f8e3480230044311422593aa28fa0f9c3a30742131c1ca40dd81ba317c16f8eec839b067412841379dfa0b7c6304133844a0bbc6888137026608941778d11026e388c71f83091c6106d64fd90d513f623f415b413782ca0bec1148225026e271c0f981cd06020bbc6878173036908a60b58164839b08940e68228860304dc11289c7039a08fc0f9c0f902ca16340f942fb8b160592177c1a102ad0896112810085d30ba41778c61060e31aa177c323062a3bba174cf0b18e60c3c77b425f84be050c2eb810f1aa210ba0dac8f7036a18bc47042d782c210a482b4225826e0594081809120b206cc16b80a50b160ba41128e23061e38c2112c0e118c6310c6378c7118b2151c28a840d083e1b2437682250afe30f411089b485d30ba416b8c27062a3882174c2d706460c1c6124137865e0e0409b42d782ae06841b242cb9c32383c2098cf8856b05c40ed81df0f4e3e12128c165038a061c111c2b506ca057471e82511c5e0c3c1848c351c9e07346f180610a3a07346f189c71bf203847ed90691cba088c2c38d0901f2457a15ac3651c7a38bc1878309186a393c16881d51c190a8603b8daf05be1662137ce491c6a0c24713425d8852124210cc2a10432154c032858d00060ad4137818f08be290409f825d1f7a00248c14131867a04c4274426f8b1a0ad417a82190922154c001819d00ca09bc83d42b585421aec10c42b38596386a150c2b30432163415082b505ea154c001806504ba43da167cdff1c060ca46fd42cb9c720ca472542b58b1a0a8415a82b2858f326c64f82e719390ad61b282f485670a842c481730b1a086417a82b3056a270c114823f1a222cdc40342b580ca154c00182f521ee3e1c1ff8229047e297440342b380ca08640ce858d0aa6000c15082b305ea01bc15a8f8d21ed0ad62c682a10aba0bd2159c2b305e90a862a9800302e6163410c819d00ca43d41198a4109fe41642fb82a1031e10e42198a510952152c2ba83d5074e0c64089881084df10cc004826e84bb0ffc12e91828567057c083817700de157419f90a321ed086610c858d065d08662fb858d014a01fc10c8a4085430d0c83d418383060b6a0dac321036a0a82154c32d00b10a8619082171dcd09fe6878375020108660df84fb056505d61b681751875059e10c828702cd09d627c821c82c7058c7ac426fa30612a2133c219007f0a1c01f4137826e384c71182e71c6106460b885f910dd00160c8800484c30e24002424d87520012123c3ad000907de0fb8004848713dc00240c5818a0012119c24d000908be8b48004843f121c002412d825a001210ec54f0009085639180048427421c002420f9cca0012105c4db0009035e06b800483ff1abc002407580ea00120f9d145000907c6366800483db3cdc00241e7905600120f1d143000907168928004820f041c00241c39fb200120dfd0c1000906ce7fb8004834f404400241a38b7e00120d0c4ab000906762588004831f12240024187891e00120bdc48d000905ce309800482e312b4002416b8c3200120b2c4bb0009057625c800482af12d4002413b8966001209bc1371c420ba47084137860e0a847074133826638841698e2482670c1c1898e3281f7152c07d41198ad204262b7810081eb0d848ae40ef800a040c1f483e703390376184831d18d103561a1813e808701a46a74025a13204fa010c30103b5001600280dc802f3ebc2a680fe800b001401283c10086227400b835311f200844c4408798fe3c4c1878efe808700941e08043123e005c22982cb01ba0c2c002889d13120084667841d11f1010e01283c1002e114c06e8005113a26240218305043a23e4012825507820014133889c808700941e080dd131200941e08017000a227401088f903ce14a42e182ee807b0d0c7984025800a009401e80dd06a221e416b8246807b00941dd817103fe009407081b30232425446b402582e2009400280e1077e00f408b8fcf000a03841df80d502e2009401e82db03fe042452e809b04660594301864f0b5619640e2820e807b038401e8079180e42bc69c8ce501da350201ec0e11a82010c60380811a7203cc0768c911fde3392012c3bf007a00940438d41180e010e07a8d38804b038406a803d004a001c1df8079180e073c0ea8b33008234d46a28d39192234f42738f6f224100f601e804314a103561df82611a760354021803d01dd03560b880e1000a09841df8d3b02b204248098d7f15e2) (ReplayFast.packedGroup 6 0x2dc1c882ef03ba005425e81e3015507b606e8fad016e10e40ee81df837607b400a40dd816e03740ed82a9003d037606e8e3283b702dc0b740dd872204fc05b80dd1f3205be0ee816081bb0294248813f08720a7c0ef80dd03b502de1c880b7002e090a06ec5df20ee037205bc0b7038605bc1818e1082df02dc00b8c26816f0c3c0e18017016e05bc00f40b7816e03ca0f3d04b206e0e6a0e1c54103860d0c1c541c3802e03cc09985410a7a15ec0e681c30e2e267c1878ab48387005c08141c183820b4433b41c188a60f0c069419b916a214c16883c2830708dc4da401781e604cc0e6808300fa085421984390876064c00b85410a7a271c0ea81d30af63cd40e1828d0312066c00f8217030607bc14481e70b9a176409881c083df3da445a41e7851a0a24134826b0d6a07ba0c1c1c3120a22a41688288802f03cc099807d042a064c2198083039a005c032819a802f060c079813300fa08540c9843b087210cc04181cd0b2e16440b5857700ca005c79a801f01fe02e40e0813103321714362401781e604cc0e6807d042a064c219859700ca005c25441e183c208aa0c1c309046603cc099807d042a064c21d84390866020c0e680f90382094403281e70262007c254821703c20e142eb8e491bde32c401c82010412065c0c185cd1c0508ce18480f3026601f410a81930866073400f840d081e28dc69784a90457433c07f42158722088c0b5822b01f20852115c22304330e4417a858b003e0b2c17387a8838303cc1c880f904a205ac0e0821585ea16340e9816683bb085c00f41c181e604cc03e81cd073e019421984a9012e09440f080df07220e0c13983f5004606c41498221003e085c1c280f901c2070429a830904de37ac65681dd1bad078610c89c70a9a16420e0c0f3026607341cf8065086612a404b8273087610e4128816b01f201f4070839107060e141fa801f01be008c11082930362070410a8577081a07540e98e7706e637fc16888b48047175c12f81e1004507060e08221052606c410a858b078e074c6a48e77050e22a40ea826d1c0d08561c8826f1bde32c46ed81dd84023f5482541c19cb2162c72540178432271c00b859081a70c2c0e080d3113507060b98251024106e65cb83251579067e807915a826305c409840bd908602f444b416f881a0b9c62941618376425400a415f85ba0ed420785c7090a3bd2096c22b09b23f1a07ec30b08a501260b08049054603f2059c42b014902c66be814f1bd9027604e8ef680a334441324045868611ea00fc01f02e205ba00fc0b1112202c40cf888d0c5e21bc0228051212a007a058c04500a202c4096881f1062425442040b1808a067c166819f0666011405981bb0c5e02c40af894881670114059419f834205be028815c808b01140cf8982808b0144117816f08fe01140e1885903da0af418f83350b4e0d7c2f9404580a2067c0e089491c7a0b4418583690089067e028825082df01440b2415f857e240a028c17302be0144317898680a305cc224805082bf05ac0b9894c80a3260c0df8986808b01144bf894f07861044028413d885a0972079c491026502de2c58250808f011c0bd818f201e03ca023c11d008e02dc0a1904707c6124421c8730823b03c40c3905881e705ec0c780f2816f011c7f08142808f011c0af81710202024403582e108f6142405b810d20ae02d428d8bf4816f0bb40cf40718286047405b8187039a0b540ee89c300e206e4157813f0282096411982d702d902de08180b7015a04fa05bc14321320b540ee40ad81e605ec0db813d008e0e3c1fe80b702de050c16a81dd036202b20b7c171000a095c080816f05f20bb408e819f852e0a3a09ec4c7033e288c0ed82d500e2050c0cc8f8481e71244233813f0532441a076c16b042a165c210810281cf09dc08d40e581c6039c1ed80e506f603b409e40e581ca03cc1d940e781c60f6c22a837901ce0ab2177c2ef05f6335418a8bf885f70c8c1838bf685df336c66b830f17f50ade15b87d8856b01bc0fd424384860ad20f9c1f307e10bae2eb85270ba60cec23142799e063c5c1878c84825b18bc41d81c50979007e02c897303c6007c13c40b381660c5c0968578856f109c2cd84448487090c18782df1c4904a64c6812902410ad671083cf1c6505de62a82df1dc904c619e813102ed0a7e1cb8e2b063a30c214cc3fd03420404032806b03e902ce84a8abb01650a2e12a89c306fe2d6a12dcc23031e061c61381f3065242046154247886612a438b8fd6848730ac1848c24826f091c09b8243061e31e2123cf111dde0c746354243861204da114c06b05d508960c78364840f05ac12841f387de0b9c0f941678816059a0fbc343071907ce1958c24836f022406bc103020202440a883d707c6165c2c8816b01ae0f2c00690b905b606dc11b82b501bd00ae0158a110cc6100a0a8c17b0a8a164408c813e81af035c8ac89be801303841ee8008811b0a7c0ee403180ae0d12004ce27022200240e88150801302343198f71001200c41f18e171876371a046c057005201ec004403182220302004c009185a0c3c71a40098012389a013c19d007a040c1a1843320ae342a008c00900223174633830918e9004600882df061e3be2008cf0d063a3baa004c00907da38d2004c00900620894046801103ee3e1c74e8ac1040e))) (q (q (ReplayFast.packedGroup 6 0x1dc0528e21009200140d98075028501260578293055601240e8906c8093038401d8e9302fa3a5201dc057000a038401d4047800a061c07880d702f601c4023403d804e361403b810102060b845944027804e2c8201dd10b2095009e03b802720da00a40208005030e443c6a04027829e009c718401b9f861aac28e801a804f05247108d41000a061c02b80e100f618cc7cb811b000a098c140827d1b8215940ca84f309e23c3c1f18ed68047047405240179fe600160138065026601f40418017007a0d9434e845b09a612a40028273012e008a002c133002e1a742678365031e019401e84d703d604cc013801706ca1a7400c84c708b601f47c386bb1f22020c002803b03b20694284810f050a0b3c013807d002e04cc7c882b9000a00e42f182b2807704cc013801706ca00f400c807d0106116c35d82bd00760b64284810f02220b0c07e802700ee04cc23f80e105820c9c2ee403b8266009c01a801706ca063c09a816b05b5009e00283b1002e43a40804023812603fa00bc00505ea009c0b5858d000a005c0e98167002e009c2c580050045009e00283c4804703e400f87a901ba08643d6401783e600160028133004e00f40258035098617dc219859100ca01f40c981e10951001600283430266019401e84a301ea456c09e804b014609ca002c13300ca012c03b803d068600ec013847f02c60e14002849121f207dc0f484cb002e16440968023080e03fc2538095030619a411c81d901ce0af40928f6308fa048c0ad86490cb22f64090402387fa415c0fa82f305fa2dda00bc03d232a04e42a44005807a01941c280270b2200f40328163009604cc13982d701fe02e403e804909520fd421d8383031e0e14815803b004e11fc2bb8005033203141618017003e120c011842f1cf21704824812300d237a47138cab03820804310819a800b03fc12980050bae005c01c8e2b0bbe3892025c03b004e090a01ec13303420734079403b826608941f981f6804f00f4013858d04a1009e27c80270076040c0548c008077271c0e98188804f13e4099803d0a7a15ec21981cd0686342c0b18087026601b401e818f04fe081c02581c3004e074c01d81bc809713e4099803d0a7a15ec21981cd0686342c0b1804b010f040407f82d704e5012e03681330686342c01e818f208e13e429e857b086607340b181c3087214d41b5847f0172009c03b82730076012c36186d102da11fc21785c10bae3714098812308b2066a013c1330686342c27c803d0a7a15ec0e690470206009c16b8229054501b6128803c80d3105c22c405988ea09ea01ac165006a0f941f4805901f238f40348cb88037006c0d740699c9e387c07082c480b301646848e3d00cf103c00f4059806a0f7c717404183a2029200dc12b069d0046008801b00d242c47d9859480370f1400d8035845e088a00dc0350022010435f808b215e019c00d81d5010e016404f809d00d9027e1179090813b004435f824d0155021e008801b03aa010404586bf20760934055806d9dde3bf41698ef680b301647428d6d1d22348c7808efd00da3ac202cc0590612349c6b78e971e2a370475b806d8186423a02ccf211a623a7c7448d731d7e1acc28e90dc80370044020808b00ce00d400d81c5041a076200dc01b0022010485786bf006a007c02c9047041a14f412682950642062a02cc0110116019c0ec40358022010487c81c5039e00d435f808b215e10ec05b81d30156165404f81b50bae027201ad0f9038a006e0088d930d7e02ac6b6814b1d85004609d80110a6a04dc00d806d18d60ca462a8535026e01642488465190a3e2c81d803480db0cdc16f8ed913aa3c5c2ef86251e2901660e283a08037004429a8137027601942968059066e0b7c76c8bc11e2e006c21b40598a6a04dc296806518d6274c642832918aa006c01ac5df1905006e26384d1087216f42db8491070e3dcc1fd90f68023364c0088c6b18f2006c0088c79006a31ac0368c610522004463c80590b0e32046358177180901660088c79006a31ac0368c610b264444738810100b101b61c880ab07a207147d64035802231e409d89d318d6019408f83d118c2411c03680ab0436303c0e8845d0342061461c84a920ae021c622859317fe00d41fa86ff0ce1047e0d4813a8037149428f85230a4231046408c6104f20a6c206845103cd004609d80111e22006c8238dae80db056405581a1038a06140cf847c803704ec03689d51e2e42040e28f871d2e3e4476c802d1b2605346d7801b07a6047c33681d104c63e5c2d68dc08023364c008816f03b50776196801e83b701b41958f91210207140a48b751ad106a61fc815c82ef104400f416f9b2604ec823822680230cac09d8177002243d41504011865605dc09d8d9300224244150401197c204dc03281a1038a119422d905721f23c8c3ee8ce31d123e1c0b7801082770ba409d81a903b63c441918c7883b70b8c1698c6a83530ba409d83c918e504ee84081a1027505be74f84ed040611ba0accf912102001c0e28f3080c7018c211412788d63df206eccfd075e33ea05bc551002a05642b38b7481570e4405b80dd03b607740dd8551002a12f431481e3062e18ec055824f06aa050c09382c681bb02dc0b780dd016e0e440f681a9092214f40ee818b802a0a740c581de83db07b406e84f91802) (ReplayFast.packedGroup 6 0x224005400f881a007a006c5890069002e0018001000a03840808103184e002c037804f184a0d1461785870046018a005c00b02021adc08140038076000c0068077020604040488001000a003c052807f00de03c400bc1150041003e001800d00ee040c08080910002002c002817b023a018c09f80df1efa003c19d82bb05ee0d32007c0770202002c08180910002047403180df000a05ec09f8f7d0072423426784d1030e000c05c808d079a031415e8173040a04a407e81b901a5000e03b810300020014001800f02f60474012400f82060014052807f1432426427f821c8007149400084f50af601dc08181c70202024400589b5046a08c40c1800d0aa6000c00280e1003e16340b28251023a0f74013802d001e039c1cc8175081a36fa007c07704e210342f6400d80ee040c080800100160014170800902f604740a1800d054e426409f858d019d003603b810100d6002c0028001001205ec0a0810d02060244017814306760ffc2a98003001a08f417f84a9033a00ec2ca400d82060474002817b0232161c09f40098206059400481bf01e20d5a004c21302ca04040818091001600bc03582e1000a1b540a1840101e20cec0a38445015e17fc0fe8f650b1a02ca000c00100920404081800d1852002402980551b0e376417080af028d002600680010012003c0248c291c820ee4709834302060404048800b000a03840158dc30a0e087400b82e1005e050c6a18221052600a40d8807b13de376200bc00d000200240078049185239041dc8e130686141c10e810101d20ad4020400d80920024000800501c2003400b814f01d2362c00d80a51b06074402b802b1af1006e0068049002e053c004800f1b160ee46c0810302020244005800500de0f6406f8d890442138400c9099211a35ec28583ab0eb1006603a8004802f01240808005002e01d415a4017809200040068c11001e059400280e1014a309402f83450b16156a006c049001e040c080800102ca0b84006806b0182005c0a9801b0686006400f80a5184a103413a81fd185d006e0248001020201ac00280750da900660248001001a040c08082e10182005c0a9800b00b200e400283d90bca30aa00bc0490202040c048800b005e0004057806b05c2003c004820f000a03845278c071a6e0ee402a8d3d00560d0c69a8507043a050c034804100e6337c16a81a4801f01240818101000238c4613814f02a636141708d408013000400280e11bd637c40048def001e0f9c1f08de709d6005c67a80f9194a00cc20c40179bd237b46f5800501c2121402d400f800237b40808103183e02c40a982e11a7100260008ded000a14d402481010206307c0488a190162054c0078d38800300140708001007a005c0048c1f1bde0f941ef8de71bd20b1431a8ca501f233d2004c03d002e000400280e1008a002461583e507be385471284eb06da1b2c7b88359006632c407c80671a01005e002802707be309a004c04509c2000401e80050016006408081030012005c01883d7008e446c6128c1118263074505801b0dc1006602284e1000a03841f283df009a0064707404d808a1444270800501c202fa022c001007a00140708e35185a39241f283df1c2e389c1628a15196603e4681403d80ee00c4000800502f6165c2eb8173013200e2018c0010202040c048800b002e060c00490cf000a011c0db818702f6165c0ce80310026033423190a9086215c4179904280630014005822d01bd005e000859080130404000800502f604fc03181fa8003001407083e907ba0f8c0138009000200b400b8e510062389a016c027000a038470780311c310006013800501c230b46128c23185e0d14275840d067200042044009800a0fa41ee802707c603840048c2d184613ac00cc36d0d963dc41ad4009800a0fa408081030122002c0c183dd004e0f8c0bd80e10012005c7078dd500ae0db436486ab0036412c7d58d80802f03840eb4009800a0fa4081810107c60f740708e171bba389c004802d00c2351c03d82e10c62006c6c5400b8016001403a80190262175c01c85c70016007c00b800500ea006409885d7033200f401c8045015203bc73d404582d2155c104403d801607c400b81b3000a01d400c81310bae06642c58589036e02240cb86731fe600e404d80cb02d208240aa818d0301005e005800500ea006409885d7002e0fda00cc005010a029a00bc005041600f42a280ec801b04041418102801706cc002800d036e005c002820b00ea002c09885d70072171c4ba400d809a011400580190092040c05a81f1000a01d4105806d01e206b42c6813f21320032036c17115da3d3417885ae809b011400580190092040c05a80fb0c8216ba022c005002e06cc0268107043e01140428150809b001403a804d0c0a2c6c23d8100809b001400b81b3026202141a18150802f01b40028017018e032c02680a080db07c4002807502e616343f98017018e423423d804d01a901a61228140804f009c025cc2700930224002403d82d600d201dc5450009009e710800500ee00f402481870206009c01d813f023a02b201dc00502f6072c0e88077020604046eb851d02fe01ac04d80b900ae0014070906d00f600ec319863105261aac7e1814513ee0d1c082859d03ca023c36384150aee191a013c0271b0901260138d85007a)) (q (ReplayFast.packedGroup 5 0x68c0ab818f0016005423482e505160062001c00100160c2c001801b02f6004a001c00902ae00240008017000e46540df800f02ba008400f832d1c42000c10c80050b16297459b86391fe20edc096400380021ab42d08002804346540df845b00120004032800f0016007c1968ab5095204bc05e8cfc800f00040048065001e002c00a801b0922006400f8569074642042ae832d0762001c0718ab5048d0076000800b002a124400c856904b5006600c800e803700240ab401986c6007a00bc001002e002c03a831a802f003c0ee800f00f20d040068c2705a237fc16d81c903aa073c1318deb1bae38cc6e082490496144c0d582c91469003e000800b001e06fc421400f8002002c006881903fe003c160401385a2042a006c009001a00460b5815c801b07e4006400f8c5e0052006c5c90526002c01c85d7037e254a005c1a7001300040d0800d0012005418b855102c20d5400584dc801b068407581ff001300040078001001206840dd85c700720044009862f0019004e00081a10bae05c485482eb08c6168c0d882b106ba180c1208a5c801b000400881a10376171c0b880390bae002400680db017606446824011800206840dd862f0725003600081a102e246341a4835d01a10026004800d0002003e0d08b71037500360b8812080130004004800f0a8a00442cb8173001a068404081fb07d6164424c8a3d039e125c26081bb02e2004c00e85d712c642a416a844508c6045c11d80371f9e039401f4013800206840b8835d080a297413340118002003c004801f001a06840b8849700220d744f3844307b605942c4800480230004004800f0102007c00681c9034206ec0b8816502e61624008801d000a175c1528bc701b500460d08497136609847bd844109a20a0425f400f801200340d081d500a100360008009034205c40ce818706ce0042004c009001a06740c38010801b003400081a10421003600681a1093a126c24c84970bae0294093852d0026001c826800f088900360008009034206ec0068743003a00040d0800d02e216847e785d7056e003e16a8116801b0684006801f0a8a44e40b2858b000900360008009034206ec0d0801f0a7a15141d0815e801300040b881a10012050a005c5c701ed00261558210800b1ea402e81791a09000e121827503e500060248001000a00640018101184e30bc6158743001e3092000c005000600042c3800d185500160008535000a01240818023027d001600c800300120014025400980860422002c019213214d40058001000a08fc03780c900360f5c1ed841b0012005a00dc003000a03840248c2f1846139406c400b800a) (ReplayFast.packedGroup 2 0x24005800d000600140078927000e044c4a9890902ae068c0c780010021001e004800f0026001c0ab81a3031e01e40558c070ad234fa009c00b000600144a98009001e055c0d1818f0876004603c801c800f0014005800312a50016004801080030004004825505aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25886 : (runProg 6 (evenMask 217) (s25886,get4 s25886 0) p25886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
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
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h46 h60 h63 h64 h76 h78 h80 h84 h88 h103 h104 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2338 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s25886 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4818 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1111,Z6080,Z1111,Z1111⟩,⟨Z1969,(R (R Z6733 u16 16) u80 80),Z1969,Z1969⟩,⟨Z3202,(R (R Z7437 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨(R u84 Z177 84),(R Z5275 u62 62),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1349,Z6254,Z1349,Z1349⟩,⟨(R u60 Z2250 60),(R Z6880 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3545,Z7533,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5598,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1498 93),Z6410,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3868,(R Z7795 u64 64),Z3868,Z3868⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5818 u42 42) u48 48) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,Z6560,Z1754,Z1754⟩,⟨(R u120 Z2817 120),(R (R Z7297 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z4515⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4853,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z6116,Z1148,Z1148⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z6782 u16 16) u80 80),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3319,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z276,(R Z5423 u103 103),Z276,Z276⟩,⟨Z1384,(R (R Z6298 u16 16) u80 80),Z1384,Z1384⟩,⟨(R u109 Z2323 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3614,(R Z7636 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z5653,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1554 29),Z6444,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2603 113),Z7143,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z4194,(R Z7841 u64 64),Z4194,Z4194⟩⟩,⟨⟨Z926,Z5974,Z926,Z926⟩,⟨(R Z1812 u103 103),Z6592,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2933 113),Z7351,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4571 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4881 u62 62) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1198 u88 88),Z6158,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2183 u110 110),(R Z6817 u64 64),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3382,(R (R Z7469 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z320,(R Z5468 u48 48),Z320,Z320⟩,⟨(R u12 Z1416 12),(R (R Z6330 u16 16) u80 80),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u49 Z2495 49),(R Z6951 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3651,(R Z7696 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R Z560 u76 76),Z5711,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1606,(R Z6480 u88 88),Z1606,Z1606⟩,⟨(R u120 (R u84 Z2667 84) 120),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩,Z4330⟩,⟨⟨Z988,Z6008,Z988,Z988⟩,⟨Z1829,(R (R Z6626 u64 64) u104 104),Z1829,Z1829⟩,⟨Z2999,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2999,Z2999⟩,(R (R Z4631 u48 48) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5240 u42 42),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1304,Z6198,Z1304,Z1304⟩,⟨Z2220,(R Z6855 u64 64),Z2220,Z2220⟩,⟨Z3488,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z353,(R Z5534 u103 103),Z353,Z353⟩,⟨(R u29 Z1473 29),Z6374,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2523 49),Z7022,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3793,(R Z7753 u64 64),Z3793,Z3793⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5759 u38 38) u62 62),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6524,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2764 120),(R Z7247 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R Z4414 u62 62)⟩,⟨⟨Z1042,Z6046,Z1042,Z1042⟩,⟨Z1854,(R Z6670 u64 64),Z1854,Z1854⟩,⟨(R u60 Z3055 60),(R (R Z7421 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1119,Z6088,Z1119,Z1119⟩,⟨(R Z1975 u110 110),Z6754,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3208 u110 110),(R (R Z7441 u16 16) u80 80),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z5283 u38 38) u62 62),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1355,(R Z6262 u104 104),Z1355,Z1355⟩,⟨Z2269,(R (R Z6886 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3564,(R Z7556 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z434 65),(R Z5606 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1502 29),(R Z6418 u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2574,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2574,Z2574⟩,⟨Z3882,(R Z7801 u104 104),Z3882,Z3882⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5830 u48 48) u62 62) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1760,(R Z6568 u64 64),Z1760,Z1760⟩,⟨(R u120 Z2868 120),(R (R Z7301 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R Z4535 u48 48)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4860 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,Z6130,Z1167,Z1167⟩,⟨(R u109 Z2116 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3335,(R (R Z7457 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z289,Z5437,Z289,Z289⟩,⟨Z1395,(R (R Z6306 u16 16) u80 80),Z1395,Z1395⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6936 u16 16) u80 80),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3618,(R Z7645 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u12 Z519 12),(R Z5664 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1564 29),(R Z6456 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2613 113),Z7154,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4210⟩,⟨⟨(R Z957 u20 20),(R Z5982 u88 88),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1817 u103 103),(R Z6602 u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2971 u42 42) u62 62),(R Z7369 u64 64),(R (R Z2971 u42 42) u62 62),(R (R Z2971 u42 42) u62 62)⟩,(R (R Z4592 u38 38) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4896 u48 48) u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1209,Z6170,Z1209,Z1209⟩,⟨Z2189,Z6839,Z2189,Z2189⟩,⟨Z3432,(R (R Z7474 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z329,(R Z5475 u38 38),Z329,Z329⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z6342 u16 16) u80 80),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u113 Z2507 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3689,(R Z7733 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5725 u42 42) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6488 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2708 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4346⟩,⟨⟨(R u84 Z1023 84),Z6016,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1833,Z6640,Z1833,Z1833⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7407 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩,(R (R Z4666 u42 42) u62 62)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5251 u42 42),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1321,Z6210,Z1321,Z1321⟩,⟨Z2225,(R Z6861 u104 104),Z2225,Z2225⟩,⟨Z3496,(R Z7502 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z359,(R Z5543 u103 103),Z359,Z359⟩,⟨(R u93 Z1486 93),Z6382,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2527 49),Z7059,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3811,(R Z7770 u104 104),Z3811,Z3811⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5772 u42 42) u62 62),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6534,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2773 120),(R Z7256 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4446⟩,⟨⟨(R u93 Z1076 93),(R Z6056 u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,Z6692,Z1864,Z1864⟩,⟨(R u60 Z3066 60),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩,(R Z4779 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4836 u62 62),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,Z6096,Z1140,Z1140⟩,⟨Z1987,(R (R Z6764 u16 16) u80 80),Z1987,Z1987⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5290 u62 62) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1359,Z6272,Z1359,Z1359⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z6902 u16 16) u80 80),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3574,(R Z7604 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z459,(R Z5615 u62 62),Z459,Z459⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6426,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2578 49),Z7089,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3886,(R (R Z7807 u64 64) u104 104),Z3886,Z3886⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z5855 u48 48) u62 62),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1765,Z6576,Z1765,Z1765⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z7305 u16 16) u80 80),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,(R Z4554 u38 38)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4868 u38 38) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1186,(R Z6140 u104 104),Z1186,Z1186⟩,⟨Z2133,(R (R Z6790 u16 16) u80 80),Z2133,Z2133⟩,⟨Z3351,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z296,(R Z5449 u48 48),Z296,Z296⟩,⟨Z1407,(R (R Z6314 u16 16) u80 80),Z1407,Z1407⟩,⟨Z2467,(R (R Z6940 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3633,(R (R Z7659 u64 64) u88 88),Z3633,Z3633⟩⟩,⟨⟨Z550,(R Z5674 u38 38),Z550,Z550⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6464 u88 88) u104 104),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2617 113),(R Z7162 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4220 u38 38)⟩,⟨⟨(R u84 Z967 84),Z5990,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1821,(R Z6610 u104 104),Z1821,Z1821⟩,⟨Z2989,Z7383,Z2989,Z2989⟩,(R Z4600 u38 38)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5215 u42 42),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,Z6178,Z1254,Z1254⟩,⟨Z2209,Z6843,Z2209,Z2209⟩,⟨Z3452,(R (R Z7479 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z340,(R (R Z5489 u42 42) u48 48),Z340,Z340⟩,⟨(R u60 (R u12 Z1432 12) 60),Z6350,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u113 Z2512 113),(R Z6984 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3716,(R Z7741 u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5733 u42 42) u48 48),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1645,Z6500,Z1645,Z1645⟩,⟨Z2731,Z7206,Z2731,Z2731⟩,Z4378⟩,⟨⟨(R u84 Z1030 84),Z6024,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1837,Z6654,Z1837,Z1837⟩,⟨Z3045,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3045,Z3045⟩,(R Z4686 u62 62)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5261 u42 42),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1328,Z6224,Z1328,Z1328⟩,⟨Z2233,Z6865,Z2233,Z2233⟩,⟨Z3505,Z7513,Z3505,Z3505⟩⟩,⟨⟨Z366,(R (R Z5561 u48 48) u103 103),Z366,Z366⟩,⟨(R u93 Z1490 93),Z6390,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2531 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3825,Z7776,Z3825,Z3825⟩⟩,⟨⟨Z768,(R (R (R Z5791 u38 38) u48 48) u103 103),Z768,Z768⟩,⟨(R Z1735 u38 38),Z6542,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2779,Z7278,Z2779,Z2779⟩,Z4470⟩,⟨⟨Z1091,Z6064,Z1091,Z1091⟩,⟨(R Z1869 u104 104),Z6704,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7429 u16 16) u80 80) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4847 u62 62),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),Z6108,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2037,(R Z6778 u64 64),Z2037,Z2037⟩,⟨(R u120 Z3310 120),(R (R Z7449 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z244,(R Z5298 u48 48),Z244,Z244⟩,⟨Z1378,Z6288,Z1378,Z1378⟩,⟨(R u109 Z2319 109),(R Z6920 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3593,Z7615,Z3593,Z3593⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5633 u42 42) u48 48),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1531 93),Z6434,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2589 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z4006,Z7818,Z4006,Z4006⟩⟩,⟨⟨(R u84 Z921 84),Z5960,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1789,Z6584,Z1789,Z1789⟩,⟨(R u49 Z2902 49),Z7311,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4874 u38 38) u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1194,Z6150,Z1194,Z1194⟩,⟨Z2176,(R Z6805 u64 64),Z2176,Z2176⟩,⟨Z3359,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z300,(R Z5464 u38 38),Z300,Z300⟩,⟨Z1411,(R (R Z6322 u16 16) u80 80),Z1411,Z1411⟩,⟨(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z2485 u80 80) u104 104) u110 110),(R (R (R Z2485 u80 80) u104 104) u110 110)⟩,⟨Z3642,(R Z7667 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z556,(R (R Z5688 u42 42) u48 48),Z556,Z556⟩,⟨(R u93 Z1582 93),(R Z6472 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z4314⟩,⟨⟨(R u84 Z971 84),(R Z5998 u104 104),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1825,(R Z6618 u104 104),Z1825,Z1825⟩,⟨(R Z2994 u124 124),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R (R Z4614 u38 38) u62 62)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5227 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),(R Z6188 u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2214 u47 47),Z6849,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3460,(R (R Z7483 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z349 u103 103),(R Z5516 u48 48),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u84 Z1450 84),Z6360,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u113 Z2517 113),Z7004,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3756,(R (R Z7747 u64 64) u104 104),Z3756,Z3756⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5745 u48 48) u62 62),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6512,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),(R Z7229 u88 88),(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩,(R Z4388 u38 38)⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z6036,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1847,Z6662,Z1847,Z1847⟩,⟨(R Z3049 u124 124),(R (R Z7416 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R (R Z4704 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5269 u103 103),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1337,Z6242,Z1337,Z1337⟩,⟨Z2237,(R Z6873 u64 64),Z2237,Z2237⟩,⟨Z3531,Z7525,Z3531,Z3531⟩⟩,⟨⟨Z380,(R (R Z5579 u48 48) u62 62),Z380,Z380⟩,⟨(R u93 Z1494 93),(R Z6398 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2551 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3858,Z7782,Z3858,Z3858⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5802 u38 38) u48 48),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1750,Z6552,Z1750,Z1750⟩,⟨(R u63 Z2802 63),(R (R Z7293 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z4490⟩,⟨⟨Z1099,(R Z6072 u104 104),Z1099,Z1099⟩,⟨(R Z1920 u103 103),(R Z6723 u104 104),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4808 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4820,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,Z6082,Z1114,Z1114⟩,⟨(R (R Z1971 u104 104) u110 110),Z6743,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R Z3205 u110 110),(R (R Z7438 u16 16) u80 80),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z5278 u38 38) u42 42),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1352,Z6256,Z1352,Z1352⟩,⟨(R u12 Z2251 12),(R Z6882 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3546,Z7534,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5600 u103 103),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1499 93),Z6412,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3875,(R Z7796 u64 64),Z3875,Z3875⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5821 u42 42) u62 62) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z6562,Z1755,Z1755⟩,⟨(R u120 Z2820 120),(R (R Z7298 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4854 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,Z6118,Z1154,Z1154⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R Z6783 u16 16) u80 80),(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨Z3320,(R (R Z7454 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z277,(R Z5426 u48 48),Z277,Z277⟩,⟨Z1385,(R (R Z6300 u16 16) u80 80),Z1385,Z1385⟩,⟨(R u109 Z2324 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3615,(R Z7637 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z512,Z5657,Z512,Z512⟩,⟨(R u29 Z1555 29),(R Z6446 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2604 113),(R Z7144 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z4198,(R Z7842 u64 64),Z4198,Z4198⟩⟩,⟨⟨Z927,Z5976,Z927,Z927⟩,⟨(R Z1813 u103 103),Z6594,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2934 113),(R Z7352 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4583 u62 62)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4887 u42 42) u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1199 u88 88),Z6162,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2184 u110 110),(R Z6822 u88 88),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3384,(R (R Z7470 u16 16) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z321,(R Z5471 u62 62),Z321,Z321⟩,⟨(R u60 Z1417 60),(R (R Z6334 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2497 49),Z6956,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3652,(R Z7704 u64 64),Z3652,Z3652⟩⟩,⟨⟨(R Z561 u76 76),(R Z5712 u48 48),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1627 u16 16),(R Z6482 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u84 Z2670 84),(R (R Z7195 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩,(R Z4334 u38 38)⟩,⟨⟨(R u84 Z1017 84),Z6010,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1830,Z6630,Z1830,Z1830⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7404 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩,(R Z4651 u42 42)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5242 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,Z6200,Z1307,Z1307⟩,⟨Z2222,(R Z6856 u104 104),Z2222,Z2222⟩,⟨Z3489,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z354,(R Z5537 u48 48),Z354,Z354⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6376,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2524 49),(R Z7026 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3794,Z7754,Z3794,Z3794⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5762 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6528,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2770,Z7248,Z2770,Z2770⟩,Z4422⟩,⟨⟨(R u29 Z1044 29),Z6048,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,Z6676,Z1858,Z1858⟩,⟨(R u60 Z3056 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4829 u38 38),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,Z6090,Z1128,Z1128⟩,⟨(R (R Z1976 u104 104) u110 110),Z6755,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R Z3209 u110 110),(R (R Z7442 u16 16) u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z5285 u42 42) u103 103),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1356,Z6266,Z1356,Z1356⟩,⟨Z2270,Z6890,Z2270,Z2270⟩,⟨Z3566,Z7581,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z446 65),(R Z5608 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6420 u104 104),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2575,Z7082,Z2575,Z2575⟩,⟨Z3883,(R (R Z7802 u64 64) u104 104),Z3883,Z3883⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5838 u42 42) u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1761,(R Z6570 u104 104),Z1761,Z1761⟩,⟨(R u120 Z2871 120),(R (R Z7302 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩,(R Z4536 u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1169,Z6134,Z1169,Z1169⟩,⟨(R u109 Z2121 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3337,(R (R Z7458 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z292,(R Z5438 u48 48),Z292,Z292⟩,⟨Z1396,(R (R Z6308 u16 16) u80 80),Z1396,Z1396⟩,⟨(R u109 Z2409 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3619,(R Z7649 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u12 Z522 12),Z5666,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1565 29),(R Z6458 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2614 113),Z7156,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4211⟩,⟨⟨(R Z958 u20 20),(R Z5984 u88 88),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1818,(R Z6604 u104 104),Z1818,Z1818⟩,⟨Z2978,(R Z7370 u104 104),Z2978,Z2978⟩,(R (R Z4595 u38 38) u42 42)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5208,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1215,Z6172,Z1215,Z1215⟩,⟨Z2197,(R Z6840 u104 104),Z2197,Z2197⟩,⟨Z3434,(R (R Z7476 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z331,(R (R Z5476 u38 38) u48 48),Z331,Z331⟩,⟨(R u12 Z1425 12),(R (R Z6344 u16 16) u80 80),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u113 Z2508 113),(R Z6975 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3690,Z7734,Z3690,Z3690⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z5727 u48 48) u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6494,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2713 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4362 u62 62)⟩,⟨⟨(R u84 Z1024 84),Z6018,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1834,Z6644,Z1834,Z1834⟩,⟨(R u60 Z3009 60),(R (R Z7408 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R (R Z4667 u42 42) u62 62)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5253 u48 48),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1322,Z6212,Z1322,Z1322⟩,⟨Z2229,(R (R Z6862 u64 64) u104 104),Z2229,Z2229⟩,⟨Z3498,(R Z7503 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z360,(R Z5546 u48 48),Z360,Z360⟩,⟨(R u93 Z1487 93),Z6384,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2528 49),(R Z7060 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3813,(R Z7771 u104 104),Z3813,Z3813⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z5774 u48 48),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1712,Z6536,Z1712,Z1712⟩,⟨(R u120 Z2774 120),(R Z7257 u104 104),(R u120 Z2774 120),(R u120 Z2774 120)⟩,(R Z4450 u48 48)⟩,⟨⟨(R u93 Z1077 93),Z6058,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1865 u104 104),Z6694,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u60 Z3067 60),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩,Z4799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4840 u38 38),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,(R Z6098 u64 64),Z1141,Z1141⟩,⟨Z1996,Z6766,Z1996,Z1996⟩,⟨(R u120 Z3304 120),(R (R Z7446 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z5292 u42 42),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,Z6276,Z1360,Z1360⟩,⟨(R (R Z2293 u76 76) u124 124),Z6904,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3575,(R Z7605 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z5620 u38 38) u48 48),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1527 93),Z6428,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2579 49),Z7091,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3990,(R (R Z7811 u64 64) u104 104),Z3990,Z3990⟩⟩,⟨⟨(R Z906 u20 20),Z5954,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1770,Z6578,Z1770,Z1770⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,(R Z4555 u38 38)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4869 u38 38) u42 42),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1190,Z6142,Z1190,Z1190⟩,⟨Z2164,(R (R Z6791 u16 16) u80 80),Z2164,Z2164⟩,⟨Z3352,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z297 u78 78),(R Z5455 u38 38),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1408,(R (R Z6316 u16 16) u80 80),Z1408,Z1408⟩,⟨(R (R Z2482 u104 104) u110 110),(R (R Z6941 u16 16) u80 80),(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3635,(R (R Z7660 u88 88) u104 104),Z3635,Z3635⟩⟩,⟨⟨Z551,(R (R Z5675 u38 38) u48 48),Z551,Z551⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6466 u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2626,(R Z7187 u64 64),Z2626,Z2626⟩,(R Z4235 u48 48)⟩,⟨⟨(R u84 Z968 84),Z5992,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1822,(R Z6612 u104 104),Z1822,Z1822⟩,⟨Z2990,(R Z7387 u64 64),Z2990,Z2990⟩,(R (R Z4602 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5216,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),Z6180,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2210 u41 41) u47 47),Z6844,(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,⟨Z3454,(R (R Z7480 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z343,(R Z5494 u48 48),Z343,Z343⟩,⟨Z1440,Z6352,Z1440,Z1440⟩,⟨(R u113 Z2513 113),Z6987,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3719,(R Z7742 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5736 u42 42) u62 62),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6502 u104 104),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2734,Z7210,Z2734,Z2734⟩,Z4382⟩,⟨⟨(R u84 Z1031 84),(R Z6026 u64 64),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1838,Z6656,Z1838,Z1838⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7412 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩,(R Z4687 u62 62)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5263 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1330,Z6228,Z1330,Z1330⟩,⟨Z2234,(R Z6868 u64 64),Z2234,Z2234⟩,⟨Z3506,Z7517,Z3506,Z3506⟩⟩,⟨⟨Z369,(R (R Z5567 u42 42) u48 48),Z369,Z369⟩,⟨(R u93 Z1491 93),Z6392,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2532 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3830,Z7778,Z3830,Z3830⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5794 u38 38) u62 62) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1736 u42 42),Z6544,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2780,(R Z7282 u64 64),Z2780,Z2780⟩,Z4475⟩,⟨⟨Z1095,Z6066,Z1095,Z1095⟩,⟨(R Z1870 u104 104),(R Z6710 u64 64),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩,(R Z4804 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4849,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1145 u88 88),(R (R Z6110 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R (R Z2051 u38 38) u48 48) u56 56),(R (R Z6779 u16 16) u80 80),(R (R (R Z2051 u38 38) u48 48) u56 56),(R (R (R Z2051 u38 38) u48 48) u56 56)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7450 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z247,(R Z5301 u62 62),Z247,Z247⟩,⟨Z1380,(R Z6290 u64 64),Z1380,Z1380⟩,⟨(R u109 Z2320 109),Z6922,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3595,Z7616,Z3595,Z3595⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z5638 u48 48),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1533 93),Z6438,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2590 49),(R Z7120 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R Z4016 u38 38),(R Z7822 u64 64),(R Z4016 u38 38),(R Z4016 u38 38)⟩⟩,⟨⟨(R u84 Z922 84),Z5964,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1791,Z6586,Z1791,Z1791⟩,⟨(R u113 Z2921 113),Z7314,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4563 u42 42)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4876 u42 42) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1195 u88 88),Z6152,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2177,Z6809,Z2177,Z2177⟩,⟨Z3370,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3370,Z3370⟩⟩,⟨⟨Z308,(R Z5465 u103 103),Z308,Z308⟩,⟨Z1412,(R (R Z6324 u16 16) u80 80),Z1412,Z1412⟩,⟨(R (R (R Z2487 u80 80) u104 104) u110 110),(R Z6947 u88 88),(R (R (R Z2487 u80 80) u104 104) u110 110),(R (R (R Z2487 u80 80) u104 104) u110 110)⟩,⟨Z3644,(R Z7670 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z557,(R Z5693 u48 48),Z557,Z557⟩,⟨(R u93 Z1590 93),(R Z6474 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u120 Z2660 120),(R (R Z7191 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z4318⟩,⟨⟨(R u84 Z972 84),(R Z6000 u104 104),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1826,(R Z6620 u104 104),Z1826,Z1826⟩,⟨(R Z2995 u124 124),(R (R Z7400 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R (R Z4615 u38 38) u62 62)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5228 u42 42),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),Z6192,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2217,Z6850,Z2217,Z2217⟩,⟨Z3462,(R (R Z7484 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R Z350 u103 103),Z5521,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6362,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2519 113),(R Z7009 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3763,Z7748,Z3763,Z3763⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z5754 u38 38) u42 42),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6518,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R Z7230 u88 88) u104 104),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩,(R Z4390 u103 103)⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z6038,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1848,Z6664,Z1848,Z1848⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7417 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩,Z4769⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5270 u42 42),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1345,(R Z6246 u88 88),Z1345,Z1345⟩,⟨Z2238,Z6874,Z2238,Z2238⟩,⟨Z3536,Z7528,Z3536,Z3536⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5587,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1495 93),(R Z6402 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2552 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3860,Z7784,Z3860,Z3860⟩⟩,⟨⟨Z776,(R (R Z5805 u38 38) u62 62),Z776,Z776⟩,⟨Z1751,Z6554,Z1751,Z1751⟩,⟨(R u63 Z2805 63),(R (R Z7294 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z4492⟩,⟨⟨Z1101,Z6074,Z1101,Z1101⟩,⟨Z1956,Z6724,Z1956,Z1956⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7434 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4811 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4821 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1116,Z6084,Z1116,Z1116⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6747 u64 64),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3206,(R (R Z7439 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z180,(R Z5279 u38 38),Z180,Z180⟩,⟨Z1353,Z6258,Z1353,Z1353⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6883 u64 64),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3547,(R Z7538 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z406,Z5602,Z406,Z406⟩,⟨Z1500,Z6414,Z1500,Z1500⟩,⟨(R u113 Z2557 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3880,(R Z7797 u104 104),Z3880,Z3880⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5823 u48 48) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z6564,Z1756,Z1756⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,Z4531⟩⟩,⟨⟨⟨Z35,(R Z4857 u62 62),Z35,Z35⟩,⟨Z1155,Z6120,Z1155,Z1155⟩,⟨(R u109 Z2110 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3328,(R (R Z7455 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z285,(R Z5429 u62 62),Z285,Z285⟩,⟨Z1393,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1393,Z1393⟩,⟨(R u109 Z2325 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3616,(R Z7638 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u12 Z513 12),(R Z5658 u48 48),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1556 29),(R Z6452 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2605 113),(R Z7145 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z4202,(R Z7852 u64 64),Z4202,Z4202⟩⟩,⟨⟨Z934,Z5978,Z934,Z934⟩,⟨(R Z1814 u103 103),Z6596,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2942,Z7357,Z2942,Z2942⟩,(R Z4584 u62 62)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4889 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1203,Z6164,Z1203,Z1203⟩,⟨(R Z2185 u110 110),(R (R Z6828 u64 64) u88 88),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3385,(R (R Z7472 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z323,(R (R Z5473 u38 38) u103 103),Z323,Z323⟩,⟨(R u12 Z1419 12),(R (R Z6336 u16 16) u80 80),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u49 Z2505 49),(R Z6971 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3684,(R (R Z7711 u64 64) u104 104),Z3684,Z3684⟩⟩,⟨⟨(R Z562 u76 76),(R Z5715 u62 62),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1628 u64 64),(R Z6484 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u120 (R u84 Z2673 84) 120),(R (R Z7196 u16 16) u80 80),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩,(R Z4336 u38 38)⟩,⟨⟨(R u84 Z1018 84),Z6012,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1831,Z6636,Z1831,Z1831⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7405 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩,(R (R Z4654 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5248,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1315,(R Z6202 u104 104),Z1315,Z1315⟩,⟨Z2223,(R Z6857 u104 104),Z2223,Z2223⟩,⟨Z3491,Z7492,Z3491,Z3491⟩⟩,⟨⟨Z356,(R Z5540 u62 62),Z356,Z356⟩,⟨(R u93 Z1484 93),Z6378,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2525 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3799,(R Z7758 u64 64),Z3799,Z3799⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5763 u48 48) u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6530 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2771 120),(R Z7249 u104 104),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z4426⟩,⟨⟨(R u29 Z1056 29),Z6050,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1859,Z6680,Z1859,Z1859⟩,⟨(R u60 Z3060 60),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩,(R Z4775 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4832,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1138,Z6092,Z1138,Z1138⟩,⟨Z1983,(R Z6756 u104 104),Z1983,Z1983⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),(R Z5286 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1357,Z6268,Z1357,Z1357⟩,⟨Z2273,Z6892,Z2273,Z2273⟩,⟨Z3569,Z7586,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z447 65),(R Z5610 u42 42),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1505 29),Z6422,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2576 49),Z7085,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3884,(R Z7803 u104 104),Z3884,Z3884⟩⟩,⟨⟨Z883,(R (R Z5841 u42 42) u62 62),Z883,Z883⟩,⟨Z1762,(R Z6572 u104 104),Z1762,Z1762⟩,⟨(R u120 Z2877 120),(R (R Z7303 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩,(R Z4546 u62 62)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4863 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1172,Z6136,Z1172,Z1172⟩,⟨(R u109 Z2122 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3339,(R (R Z7459 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z294 u78 78),Z5444,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1402,(R (R Z6310 u16 16) u80 80),Z1402,Z1402⟩,⟨(R u109 Z2412 109),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3620,(R (R Z7652 u88 88) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z524,(R Z5667 u48 48),Z524,Z524⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6460 u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2615 113),(R Z7157 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4215⟩,⟨⟨(R Z959 u20 20),Z5986,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1819,(R Z6606 u104 104),Z1819,Z1819⟩,⟨Z2979,(R Z7375 u104 104),Z2979,Z2979⟩,(R (R Z4596 u38 38) u42 42)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5212,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z6174 u16 16) u80 80),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2198,Z6841,Z2198,Z2198⟩,⟨Z3437,(R (R Z7477 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z332,(R (R Z5479 u38 38) u62 62),Z332,Z332⟩,⟨(R u60 Z1426 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2510 113),(R Z6979 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3691,Z7735,Z3691,Z3691⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z5730 u62 62) u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6496,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2719 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4370⟩,⟨⟨(R u84 Z1025 84),Z6020,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1835,Z6648,Z1835,Z1835⟩,⟨(R u63 Z3018 63),(R (R Z7409 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩,(R (R Z4668 u42 42) u62 62)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5258,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1323,Z6218,Z1323,Z1323⟩,⟨Z2230,Z6863,Z2230,Z2230⟩,⟨Z3500,(R Z7509 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z363,(R Z5549 u62 62),Z363,Z363⟩,⟨(R u93 Z1488 93),Z6386,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2529 49),Z7061,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3818,(R Z7774 u104 104),Z3818,Z3818⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z5777 u62 62),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z6538 u104 104),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u120 Z2775 120),(R Z7264 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩,(R Z4451 u48 48)⟩,⟨⟨(R u93 Z1082 93),Z6060,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1866 u104 104),Z6696,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u60 Z3068 60),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩,Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1142 u88 88),Z6102,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2001 u37 37) u47 47),Z6770,(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨(R u120 Z3305 120),(R (R Z7447 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5293 u42 42) u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1368,Z6280,Z1368,Z1368⟩,⟨(R (R Z2294 u76 76) u124 124),Z6907,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3589,(R Z7610 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z495,(R (R Z5623 u38 38) u62 62),Z495,Z495⟩,⟨(R u93 Z1528 93),Z6430,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2587 49),(R Z7109 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3991,(R (R Z7816 u64 64) u104 104),Z3991,Z3991⟩⟩,⟨⟨(R Z907 u20 20),Z5956,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1787,Z6580,Z1787,Z1787⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z7308 u88 88),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩,(R Z4556 u38 38)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4870 u38 38),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1191,Z6146,Z1191,Z1191⟩,⟨Z2170,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2170,Z2170⟩,⟨Z3353,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z298 u78 78),Z5458,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1409,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1409,Z1409⟩,⟨(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R Z6943 u16 16) u80 80),(R (R (R Z2483 u80 80) u104 104) u110 110),(R (R (R Z2483 u80 80) u104 104) u110 110)⟩,⟨Z3639,(R (R Z7662 u88 88) u104 104),Z3639,Z3639⟩⟩,⟨⟨Z554,(R Z5681 u103 103),Z554,Z554⟩,⟨(R u93 Z1580 93),(R Z6468 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2628,(R (R Z7188 u16 16) u80 80),Z2628,Z2628⟩,(R Z4236 u48 48)⟩,⟨⟨(R u84 Z969 84),Z5994,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1823,(R Z6614 u104 104),Z1823,Z1823⟩,⟨Z2991,(R Z7397 u64 64),Z2991,Z2991⟩,(R (R Z4603 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5217 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),Z6182,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2211 u41 41) u47 47),(R Z6847 u64 64),(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨Z3455,(R (R Z7481 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z347,(R Z5497 u62 62),Z347,Z347⟩,⟨(R u84 Z1441 84),(R Z6354 u88 88),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u113 Z2514 113),(R Z7001 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3721,(R Z7743 u104 104),Z3721,Z3721⟩⟩,⟨⟨(R u12 Z581 12),(R Z5738 u48 48),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R Z1654 u88 88),(R Z6504 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2756 u56 56) u62 62),Z7220,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,Z4384⟩,⟨⟨(R u84 Z1035 84),Z6030,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1842,Z6658,Z1842,Z1842⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7413 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,(R (R Z4702 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5266 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1333,(R (R Z6234 u16 16) u80 80),Z1333,Z1333⟩,⟨Z2235,Z6869,Z2235,Z2235⟩,⟨Z3527,Z7522,Z3527,Z3527⟩⟩,⟨⟨Z372,(R Z5572 u48 48),Z372,Z372⟩,⟨(R u93 Z1492 93),Z6394,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3842,Z7780,Z3842,Z3842⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5796 u38 38) u42 42),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6546,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2785,Z7284,Z2785,Z2785⟩,Z4476⟩,⟨⟨Z1096,Z6068,Z1096,Z1096⟩,⟨(R u109 Z1905 109),(R (R Z6716 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7431 u16 16) u80 80) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩,(R Z4805 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4850 u38 38),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,(R (R Z6112 u16 16) u80 80),Z1146,Z1146⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z6780 u16 16) u80 80),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3317,(R (R Z7451 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z5305 u48 48) u62 62),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1381,(R (R Z6294 u16 16) u80 80),Z1381,Z1381⟩,⟨(R u109 Z2321 109),Z6923,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3596,Z7618,Z3596,Z3596⟩⟩,⟨⟨(R Z509 u76 76),(R Z5641 u62 62),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1535 93),Z6440,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2591 49),(R Z7137 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z4031 u48 48),(R Z7831 u64 64),(R Z4031 u48 48),(R Z4031 u48 48)⟩⟩,⟨⟨(R u84 Z923 84),Z5968,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1799,Z6588,Z1799,Z1799⟩,⟨(R u113 Z2927 113),Z7323,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4567⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4877 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1196 u88 88),Z6154,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2178,Z6811,Z2178,Z2178⟩,⟨Z3373,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z309,(R Z5466 u42 42),Z309,Z309⟩,⟨Z1413,(R (R Z6326 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u49 Z2490 49),Z6948,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3645,(R Z7675 u88 88),Z3645,Z3645⟩⟩,⟨⟨Z558,(R Z5696 u62 62),Z558,Z558⟩,⟨(R u93 Z1591 93),(R Z6476 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u120 (R u84 Z2661 84) 120),(R (R Z7192 u16 16) u80 80),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩,Z4322⟩,⟨⟨Z979,Z6004,Z979,Z979⟩,⟨Z1827,(R Z6622 u104 104),Z1827,Z1827⟩,⟨(R Z2996 u124 124),(R (R Z7401 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R (R Z4616 u38 38) u62 62)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5230 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),Z6194,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2218,Z6851,Z2218,Z2218⟩,⟨Z3463,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z351 u103 103),Z5526,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1468 29),Z6366,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2521 113),(R Z7011 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3765,Z7749,Z3765,Z3765⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5755 u38 38),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6520,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u120 Z2762 120),(R Z7232 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩,(R Z4392 u103 103)⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R Z6042 u16 16) u80 80),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1852,Z6666,Z1852,Z1852⟩,⟨(R Z3051 u127 127),(R (R Z7418 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩,Z4770⟩⟩,⟨⟨⟨(R u84 Z173 84),Z5271,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1347,(R Z6248 u88 88),Z1347,Z1347⟩,⟨Z2241,Z6875,Z2241,Z2241⟩,⟨Z3540,Z7529,Z3540,Z3540⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5588,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1496 93),(R Z6404 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3861,(R Z7786 u64 64),Z3861,Z3861⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5809 u38 38) u48 48) u62 62),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1752,Z6556,Z1752,Z1752⟩,⟨(R u63 Z2807 63),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩,(R Z4495 u48 48)⟩,⟨⟨Z1107,Z6076,Z1107,Z1107⟩,⟨Z1957,Z6726,Z1957,Z1957⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7435 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4824 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1117,Z6086,Z1117,Z1117⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z6749 u16 16) u80 80),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z3207 u110 110),(R (R Z7440 u16 16) u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z5280 u38 38) u48 48),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1354,Z6260,Z1354,Z1354⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6885,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3563,Z7552,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z408 1),(R Z5603 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),Z6416,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2558 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3881,(R Z7799 u104 104),Z3881,Z3881⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5826 u62 62) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1759,(R Z6566 u64 64),Z1759,Z1759⟩,⟨(R u120 Z2867 120),(R (R Z7300 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z4534 u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4859 u38 38),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1158,(R Z6122 u88 88),Z1158,Z1158⟩,⟨(R u109 Z2115 109),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3333,(R (R Z7456 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z286,(R Z5434 u38 38),Z286,Z286⟩,⟨Z1394,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1394,Z1394⟩,⟨(R u109 Z2326 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3617,(R Z7641 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u12 Z518 12),(R Z5661 u62 62),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6454 u88 88),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2612 113),(R (R Z7151 u64 64) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4206⟩,⟨⟨Z936,Z5980,Z936,Z936⟩,⟨Z1815,(R Z6598 u64 64),Z1815,Z1815⟩,⟨Z2946,(R Z7362 u104 104),Z2946,Z2946⟩,(R (R Z4590 u38 38) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4892 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1204,(R Z6166 u64 64),Z1204,Z1204⟩,⟨(R Z2187 u110 110),(R Z6838 u64 64),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3395,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z328,(R (R Z5474 u38 38) u42 42),Z328,Z328⟩,⟨(R u60 Z1420 60),(R (R Z6340 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2506 113),(R Z6973 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3688,Z7716,Z3688,Z3688⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5720 u38 38) u48 48),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6486 u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2682 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4338 u103 103)⟩,⟨⟨(R u84 Z1019 84),Z6014,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1832,Z6638,Z1832,Z1832⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7406 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩,(R (R Z4655 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5249 u38 38),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1316,Z6208,Z1316,Z1316⟩,⟨Z2224,(R Z6858 u104 104),Z2224,Z2224⟩,⟨Z3495,(R Z7501 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z357,(R Z5542 u38 38),Z357,Z357⟩,⟨(R u93 Z1485 93),Z6380,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2526 49),(R Z7056 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3800,(R Z7769 u104 104),Z3800,Z3800⟩⟩,⟨⟨Z724,(R (R Z5769 u42 42) u48 48),Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6532 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2772 120),Z7252,(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R Z4434 u38 38)⟩,⟨⟨(R u93 Z1070 93),(R Z6054 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,Z6690,Z1860,Z1860⟩,⟨(R u60 Z3061 60),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4833 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1139,Z6094,Z1139,Z1139⟩,⟨Z1984,(R Z6763 u64 64),Z1984,Z1984⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7444 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z218 u13 13) u37 37),(R (R Z5287 u48 48) u103 103),(R (R Z218 u13 13) u37 37),(R (R Z218 u13 13) u37 37)⟩,⟨Z1358,Z6270,Z1358,Z1358⟩,⟨Z2279,Z6894,Z2279,Z2279⟩,⟨Z3572,Z7590,Z3572,Z3572⟩⟩,⟨⟨Z455,(R Z5612 u48 48),Z455,Z455⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6424,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2577 49),Z7086,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3885,(R Z7805 u104 104),Z3885,Z3885⟩⟩,⟨⟨(R Z904 u20 20),(R (R (R Z5845 u42 42) u48 48) u62 62),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1763,Z6574,Z1763,Z1763⟩,⟨(R u120 (R Z2887 u104 104) 120),(R (R Z7304 u16 16) u80 80),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩,(R Z4547 u62 62)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4866 u62 62),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1174,(R Z6138 u104 104),Z1174,Z1174⟩,⟨(R u109 Z2128 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3341,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z295 u78 78),Z5448,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1406,(R (R Z6312 u16 16) u80 80),Z1406,Z1406⟩,⟨(R u109 Z2421 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3632,(R Z7655 u88 88),Z3632,Z3632⟩⟩,⟨⟨Z531,(R Z5670 u62 62),Z531,Z531⟩,⟨(R u29 Z1567 29),(R (R Z6462 u88 88) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2616 113),Z7159,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4219 u38 38)⟩,⟨⟨(R Z960 u20 20),Z5988,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1820,(R Z6608 u104 104),Z1820,Z1820⟩,⟨Z2982,(R (R Z7376 u64 64) u104 104),Z2982,Z2982⟩,(R Z4599 u38 38)⟩⟩,⟨⟨⟨Z88,(R Z5213 u38 38),Z88,Z88⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z6176 u16 16) u80 80),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2199,Z6842,Z2199,Z2199⟩,⟨Z3451,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z334,(R (R Z5483 u48 48) u103 103),Z334,Z334⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u113 Z2511 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3694,(R Z7740 u64 64),Z3694,Z3694⟩⟩,⟨⟨(R u12 Z574 12),(R Z5732 u42 42),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1639,Z6498,Z1639,Z1639⟩,⟨(R u113 Z2720 113),(R Z7203 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4374⟩,⟨⟨(R u84 Z1029 84),Z6022,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1836,(R Z6650 u64 64),Z1836,Z1836⟩,⟨Z3041,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3041,Z3041⟩,(R Z4675 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5260 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,Z6220,Z1327,Z1327⟩,⟨Z2232,Z6864,Z2232,Z2232⟩,⟨Z3501,(R Z7510 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z365,(R (R Z5554 u38 38) u48 48),Z365,Z365⟩,⟨(R u93 Z1489 93),Z6388,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2530 49),Z7066,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3821,(R (R Z7775 u64 64) u104 104),Z3821,Z3821⟩⟩,⟨⟨Z767,(R (R Z5781 u48 48) u62 62),Z767,Z767⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6540 u104 104),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u120 Z2776 120),(R (R Z7271 u64 64) u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩,(R Z4462 u62 62)⟩,⟨⟨(R u93 Z1083 93),Z6062,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1867 u104 104),(R Z6698 u64 64),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u60 Z3072 60),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩,Z4801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4844 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),Z6106,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2003 u37 37) u47 47),Z6774,(R (R Z2003 u37 37) u47 47),(R (R Z2003 u37 37) u47 47)⟩,⟨Z3306,(R (R Z7448 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5296 u42 42) u62 62),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,Z6284,Z1369,Z1369⟩,⟨(R u109 Z2318 109),Z6908,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3591,(R (R Z7611 u64 64) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5627 u48 48) u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1530 93),Z6432,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2588 49),(R Z7111 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3994,(R (R Z7817 u64 64) u104 104),Z3994,Z3994⟩⟩,⟨⟨(R u84 Z920 84),Z5958,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1788,Z6582,Z1788,Z1788⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z7310,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩,(R Z4558 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4871 u38 38) u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,Z6148,Z1193,Z1193⟩,⟨Z2171,Z6801,Z2171,Z2171⟩,⟨Z3357,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z299 u78 78),(R Z5459 u48 48),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1410,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1410,Z1410⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z6944 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3641,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3641,Z3641⟩⟩,⟨⟨Z555,(R (R Z5682 u48 48) u103 103),Z555,Z555⟩,⟨(R u93 Z1581 93),(R Z6470 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u60 Z2642 60),(R (R Z7189 u16 16) u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩,(R Z4247 u62 62)⟩,⟨⟨(R u84 Z970 84),Z5996,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1824,(R Z6616 u104 104),Z1824,Z1824⟩,⟨(R Z2993 u124 124),(R (R Z7398 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R (R Z4604 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5224,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),Z6184,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2212 u41 41) u47 47),(R Z6848 u104 104),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨Z3456,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z5501 u48 48) u62 62),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u84 Z1444 84),(R Z6356 u88 88),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2515 113),Z7002,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3722,(R Z7745 u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u12 Z585 12),(R Z5741 u62 62),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1655 u80 80),Z6508,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z7227 u88 88),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,(R Z4386 u38 38)⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z6034,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1846,Z6660,Z1846,Z1846⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩,(R (R Z4703 u48 48) u62 62)⟩⟩,⟨⟨⟨Z141,(R Z5268 u38 38),Z141,Z141⟩,⟨Z1336,(R (R Z6236 u16 16) u80 80),Z1336,Z1336⟩,⟨Z2236,Z6871,Z2236,Z2236⟩,⟨Z3528,Z7524,Z3528,Z3528⟩⟩,⟨⟨(R Z378 u16 16),(R Z5575 u62 62),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1493 93),Z6396,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3854,(R Z7781 u64 64),Z3854,Z3854⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5797 u38 38) u42 42) u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1749,Z6550,Z1749,Z1749⟩,⟨Z2787,(R Z7286 u64 64),Z2787,Z2787⟩,(R Z4482 u103 103)⟩,⟨⟨Z1098,(R Z6070 u104 104),Z1098,Z1098⟩,⟨(R u109 Z1906 109),Z6722,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩,(R Z4806 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4851 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1147 u88 88),Z6114,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨Z3318,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z270 u38 38),Z5421,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1383,(R (R Z6296 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R Z6924 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3613,(R Z7622 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z5645 u48 48) u62 62),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1553,Z6442,Z1553,Z1553⟩,⟨(R u113 Z2602 113),Z7138,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z4042 u62 62),(R Z7832 u64 64),(R Z4042 u62 62),(R Z4042 u62 62)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z5970 u16 16) u80 80),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1800,Z6590,Z1800,Z1800⟩,⟨(R u113 Z2928 113),(R (R Z7335 u88 88) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4878 u48 48) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1197 u88 88),Z6156,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2182,Z6813,Z2182,Z2182⟩,⟨Z3375,(R (R Z7468 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z310,Z5467,Z310,Z310⟩,⟨Z1414,(R (R Z6328 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u49 Z2491 49),Z6950,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3649,(R (R Z7677 u64 64) u88 88),Z3649,Z3649⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5700 u48 48) u62 62),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1593 93),(R Z6478 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u84 Z2664 84),(R (R Z7193 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z4326⟩,⟨⟨Z980,Z6006,Z980,Z980⟩,⟨Z1828,(R Z6624 u104 104),Z1828,Z1828⟩,⟨(R Z2998 u124 124),(R (R Z7402 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R (R Z4624 u42 42) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5237,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1299 93),Z6196,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2219,Z6854,Z2219,Z2219⟩,⟨Z3465,(R (R Z7486 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z352 u103 103),(R Z5527 u48 48),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1470 29),Z6368,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2522,(R (R Z7015 u64 64) u104 104),Z2522,Z2522⟩,⟨Z3767,Z7750,Z3767,Z3767⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5756 u38 38) u48 48),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6522,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 Z2763 120),Z7243,(R u120 Z2763 120),(R u120 Z2763 120)⟩,(R Z4403 u48 48)⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R Z6044 u16 16) u80 80),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1853,Z6668,Z1853,Z1853⟩,⟨(R u60 Z3054 60),(R (R Z7419 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩,Z4771⟩⟩,⟨⟨⟨Z174,(R Z5272 u48 48),Z174,Z174⟩,⟨Z1348,Z6252,Z1348,Z1348⟩,⟨Z2242,(R Z6877 u64 64),Z2242,Z2242⟩,⟨Z3542,Z7532,Z3542,Z3542⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5593 u48 48),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1497 93),Z6408,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3866,(R Z7790 u64 64),Z3866,Z3866⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5817 u42 42) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1753,Z6558,Z1753,Z1753⟩,⟨(R Z2810 u56 56),(R (R Z7296 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z4506 u62 62)⟩,⟨⟨Z1108,Z6078,Z1108,Z1108⟩,⟨Z1960,(R Z6730 u64 64),Z1960,Z1960⟩,⟨Z3195,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3195,Z3195⟩,(R Z4817 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25886 ok25886)
