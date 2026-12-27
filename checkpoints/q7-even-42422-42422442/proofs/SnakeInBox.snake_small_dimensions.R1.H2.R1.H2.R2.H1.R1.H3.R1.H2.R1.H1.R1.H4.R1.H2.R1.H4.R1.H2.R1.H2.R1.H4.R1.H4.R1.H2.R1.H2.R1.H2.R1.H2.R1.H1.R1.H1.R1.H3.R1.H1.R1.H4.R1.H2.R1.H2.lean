import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s24196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878296495806578716) (lf 57349) (lf 57349)) (node (lf 2617548809) (lf 783713202218582046) (lf 2617548809) (lf 2617548809)) (node (lf 128106595131529) (lf 7305739390291907379208) (lf 128106595131529) (lf 128106595131529)) (lf 140753663525096)) (node (node (lf 110510650499205) (lf 107214463991860) (lf 110510650499205) (lf 110510650499205)) (node (lf 35737416622125) (lf 8855401024664405458996) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804116066455) (lf 127554489745446) (lf 135804116066455) (lf 135804116066455)) (lf 3195139)) (node (node (lf 10134659219) (lf 963857191340261406) (lf 10134659219) (lf 10134659219)) (node (lf 4362543129) (lf 1107970730551590934) (lf 4362543129) (lf 4362543129)) (node (lf 6376054815) (lf 9002839860469435924516) (lf 6376054815) (lf 6376054815)) (lf 3227973)) (node (node (lf 119307280507029) (lf 7084360455804573614104) (lf 119307280507029) (lf 119307280507029)) (node (lf 1441187618913452080) (lf 138003205521456) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638257863) (lf 1071984262045827152) (lf 15638257863) (lf 15638257863)) (lf 3539325))) (node (node (node (lf 1335443) (lf 1008913529384468508) (lf 1335443) (lf 1335443)) (node (lf 7046832137) (lf 963857187447930910) (lf 7046832137) (lf 7046832137)) (node (lf 14966907023) (lf 9076842994153359736840) (lf 14966907023) (lf 14966907023)) (lf 7852564533)) (node (node (lf 86321394720907) (lf 109956800512067) (lf 86321394720907) (lf 86321394720907)) (node (lf 1990835) (lf 1008923970718318676) (lf 1990835) (lf 1990835)) (node (lf 5973401625) (lf 2097200) (lf 5973401625) (lf 5973401625)) (lf 3244301)) (node (node (lf 83418980840614172431630340) (lf 1008901983707070510) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548443) (lf 2056272) (lf 1548443) (lf 1548443)) (node (lf 123709958095064) (lf 1153055656032239652) (lf 123709958095064) (lf 123709958095064)) (lf 3375445)) (node (node (lf 1302683) (lf 8855446045267516456984) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 1044942876092203076) (lf 1613893) (lf 1613893)) (lf 131957033582792) (lf 94568939913260))) (node (node (node (lf 10000375941) (lf 86867056287774) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 7896071249239915102252) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 17181081620) (lf 14430134419) (lf 14430134419)) (lf 7986913369)) (node (node (lf 1171471) (lf 131954482479188) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 1130531058946473992) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311374549144) (lf 135253218738246) (lf 119311374549144) (lf 119311374549144)) (lf 3359007)) (node (node (lf 17044108140551) (lf 1080973871396290632) (lf 17044108140551) (lf 17044108140551)) (node (lf 4362575901) (lf 828752501791981604) (lf 4362575901) (lf 4362575901)) (node (lf 1925315) (lf 107757508788272) (lf 1925315) (lf 1925315)) (lf 3408225)) (node (node (lf 10551960982613777399822) (lf 8264916049926136627228) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 666607517010395144) (lf 15503794375) (lf 15503794375)) (lf 16175177901) (lf 123154966773795))) (node (node (node (lf 10134560903) (lf 963877534184423468) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 1008901980485746734) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426915254295) (lf 91270471270436) (lf 65426915254295) (lf 65426915254295)) (lf 208914994659388)) (node (node (lf 96217938911367) (lf 711654512695427100) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577405095) (lf 1130534357884059662) (lf 16577405095) (lf 16577405095)) (node (lf 1126021967398977690) (lf 135255903092846) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 3326259)) (node (node (lf 14429642899) (lf 6641539518842936737816) (lf 14429642899) (lf 14429642899)) (node (lf 4362592287) (lf 972868789379727398) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 140753863868464) (lf 16443613413) (lf 16443613413)) (lf 3457393)) (node (node (lf 3557138469) (lf 900805693018800156) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874309) (lf 17180983304) (lf 57729796874309) (lf 57729796874309)) (lf 62129856946225) (lf 864774695835664408)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864780749122306076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832167) (lf 810734799982854174) (lf 7046832167) (lf 7046832167)) (node (lf 1044945627757707400) (lf 9076680864566774104072) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577896691)) (node (node (lf 900799099506311300) (lf 1008905279020490804) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446959) (lf 8265042170506912530496) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076770979996205891734) (lf 135251071254566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293443)) (node (node (lf 1220629) (lf 810742500590780460) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 11141341222) (lf 12953526453) (lf 12953526453)) (node (lf 15101321375) (lf 7969876235535350530084) (lf 15101321375) (lf 15101321375)) (lf 3211591)) (node (node (lf 101715094446217) (lf 8264952076524132401176) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151800) (lf 134150821412912) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 140753863868496) (lf 16040911015) (lf 16040911015)) (lf 3441023))) (node (node (node (lf 872488965) (lf 774708756708950046) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 8855401012569777553438) (lf 11745468587) (lf 11745468587)) (node (lf 15973531790) (lf 91268860657676) (lf 15973531790) (lf 15973531790)) (lf 16443654324)) (node (node (lf 10537246859) (lf 963880284506996808) (lf 10537246859) (lf 10537246859)) (node (lf 31339638579221) (lf 738675560167014408) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385289) (lf 135252279214136) (lf 5973385289) (lf 5973385289)) (lf 3277077)) (node (node (lf 86321931657349) (lf 98965710864436) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564827) (lf 16846225512) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 140748628820006) (lf 843877) (lf 843877)) (lf 3539285)) (node (node (lf 10478164998020038606868) (lf 7084261378811794538524) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926681115941660810297348) (lf 1044943975603830854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941613) (lf 107214464483380))) (node (node (node (lf 13221666949) (lf 1008893184392585246) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 1080958476085788716) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933972254741) (lf 8560181044298291658772) (lf 48933972254741) (lf 48933972254741)) (lf 7986683961)) (node (node (lf 87420906365067) (lf 1080987063388209187) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322458773) (lf 1130538755527983112) (lf 134702322458773) (lf 134702322458773)) (node (lf 761939) (lf 15838576720) (lf 761939) (lf 761939)) (lf 3522847)) (node (node (lf 10256777027746147745798) (lf 1008923973939626070) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 499765) (lf 1130531060825522212) (lf 499765) (lf 499765)) (node (lf 8929278100447367282850) (lf 140750776483888) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539297)) (node (node (lf 999903581552459926) (lf 8264925057125391384604) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486466154191170060422) (lf 675614716265152520) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584210991) (lf 131951059927107))) (node (node (node (lf 11208351879) (lf 864786790463569966) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 7379562419573154644020) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103366625961301253300994070) (lf 108862657576996) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 210014640652382)) (node (node (lf 6420178585566483398790) (lf 864776900026302492) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1107989974287270054) (lf 1130494775867523092) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6510321693) (lf 6789149506826970382372) (lf 6510321693) (lf 6510321693)) (lf 3359035)) (node (node (lf 14429642887) (lf 7895918115857467949080) (lf 14429642887) (lf 14429642887)) (node (lf 516127) (lf 1071947981182058534) (lf 516127) (lf 516127)) (node (lf 16443547813) (lf 1153055657374416952) (lf 16443547813) (lf 16443547813)) (lf 3408249)) (node (node (lf 1026919682631049378) (lf 1008892084881096732) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57730333810761) (lf 9002749773083725561864) (lf 57730333810761) (lf 57730333810761)) (lf 62129722695761) (lf 89620398899224)))) (node (node (node (node (lf 1597573) (lf 89620667334684) (lf 1597573) (lf 1597573)) (node (lf 3825606693) (lf 7379562407478526738462) (lf 3825606693) (lf 3825606693)) (node (lf 14832672909) (lf 1044909887320621064) (lf 14832672909) (lf 14832672909)) (lf 2007157)) (node (node (lf 1006739467) (lf 105564055699520) (lf 1006739467) (lf 1006739467)) (node (lf 7583834161) (lf 8265105220901695832128) (lf 7583834161) (lf 7583834161)) (node (lf 53332287348821) (lf 13288128560) (lf 53332287348821) (lf 53332287348821)) (lf 3482023)) (node (node (lf 15944596496389) (lf 963864887921655852) (lf 15944596496389) (lf 15944596496389)) (node (lf 105565532881048) (lf 12349300792) (lf 105565532881048) (lf 105565532881048)) (node (lf 1843297) (lf 8560181053094384680996) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 828746454143238280) (lf 7896071238244798824472) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441906360) (lf 891813891691561016) (lf 140750441906360) (lf 140750441906360)) (node (lf 1908841) (lf 1153055660595642472) (lf 1908841) (lf 1908841)) (lf 89620399390744))) (node (node (node (lf 2483134469) (lf 810734798842003486) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 8264925065921484406828) (lf 15772016811) (lf 15772016811)) (node (lf 1513271053890756680) (lf 9529851918) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 974963)) (node (node (lf 95118293082253) (lf 117653516222499) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864357) (lf 85221278351368) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288921) (lf 118760409858116) (lf 6510288921) (lf 6510288921)) (lf 3408153)) (node (node (lf 6641530511650192507012) (lf 900825488254632000) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056371) (lf 16510050422) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 1153055656166457382) (lf 1990885) (lf 1990885)) (lf 3490135)) (node (node (lf 846763051944411276) (lf 8264852999531353325596) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15369543813) (lf 127553751547984) (lf 15369543813) (lf 15369543813)) (lf 7584194605) (lf 109960827043907))) (node (node (node (lf 2617319431) (lf 878297596391964716) (lf 2617319431) (lf 2617319431)) (node (lf 846771849111306380) (lf 810743596075876398) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762089264516544363790356) (lf 1153055654958497812) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7047159865)) (node (node (lf 96216999387271) (lf 783709907710230552) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002839869819446395028) (lf 747682759690207244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 127557845188696) (lf 1810643) (lf 1810643)) (lf 3375405)) (node (node (lf 87421443301511) (lf 6346382606463792283672) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559221) (lf 140748495478820) (lf 12953559221) (lf 12953559221)) (node (lf 7315693637) (lf 17180524592) (lf 7315693637) (lf 7315693637)) (lf 3309923)) (node (node (lf 319523) (lf 7896017197248293535772) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 9127198728) (lf 57729259987013) (lf 57729259987013)) (lf 16175194347) (lf 734173610880778264))) (node (node (node (lf 13356032135) (lf 864790088797028387) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 8855301945472603127860) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415315) (lf 129753378816036) (lf 135804250415315) (lf 135804250415315)) (lf 141303419248833)) (node (node (lf 79724123619464) (lf 1008892088102420508) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989973884518550) (lf 1098963531162615828) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1843421) (lf 828752495148138532) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 31337759301653) (lf 8264916047727113371672) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564847) (lf 1130538757541249062) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 1062957271447371844) (lf 7047274567) (lf 7047274567)) (lf 3187075)) (node (node (lf 1368103) (lf 8855446047466539712540) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 8560036922513145774088) (lf 119310502125765) (lf 119310502125765)) (lf 13577312605488510992432) (lf 1008889885857701912)))) (node (node (node (node (lf 1597575) (lf 963856087936163868) (lf 1597575) (lf 1597575)) (node (lf 7046897701) (lf 8855301933377975222302) (lf 7046897701) (lf 7046897701)) (node (lf 14765555852) (lf 8707836055084459556872) (lf 14765555852) (lf 14765555852)) (lf 958565)) (node (node (lf 1155085) (lf 963877535526600768) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 1008916274136907848) (lf 1482931) (lf 1482931)) (node (lf 53332287348809) (lf 15838576688) (lf 53332287348809) (lf 53332287348809)) (lf 3211529)) (node (node (lf 29139004465157) (lf 864786795630952494) (lf 29139004465157) (lf 29139004465157)) (node (lf 11584834534455200006170) (lf 13288128539) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1585320401457315920) (lf 8560262117887677497380) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178833)) (node (node (lf 972878684850651272) (lf 963853888913047576) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 680003) (lf 1130531062167699512) (lf 680003) (lf 680003)) (lf 1080992019110461640) (lf 85771571191836))) (node (node (node (lf 9463472261) (lf 878307491057238046) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 7896017206044386557996) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513271053890756680) (lf 101165002326036) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16577880279)) (node (node (lf 10537246853) (lf 123151745450051) (lf 10537246853) (lf 10537246853)) (node (lf 93091568025198314593337364) (lf 85221278613512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441666201) (lf 17181474884) (lf 119311441666201) (lf 119311441666201)) (lf 3391773)) (node (node (lf 810733704834072708) (lf 1080969473349779520) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150015983770) (lf 2097403) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 1062950674377408560) (lf 1990887) (lf 1990887)) (lf 3490139)) (node (node (lf 8117414155484147122316) (lf 7084324429206577840156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027664485213765386246) (lf 1130533264412213352) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 132507057873069) (lf 13087408212))) (node (node (node (lf 2617434119) (lf 878307491996762156) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763625100) (lf 864786791604420654) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 135249997512726) (lf 1761367) (lf 1761367)) (lf 2056435)) (node (node (lf 11745239183) (lf 83572548075544) (lf 11745239183) (lf 11745239183)) (node (lf 16577405107) (lf 738675560569667598) (lf 16577405107) (lf 16577405107)) (node (lf 2056415) (lf 134155988795496) (lf 2056415) (lf 2056415)) (lf 3408175)) (node (node (lf 118207768879239) (lf 702645110390882328) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685058205) (lf 891803996086911014) (lf 12685058205) (lf 12685058205)) (node (lf 15906709733) (lf 140753058463792) (lf 15906709733) (lf 15906709733)) (lf 3162479)) (node (node (lf 1368227) (lf 864776895999770652) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 9127460872) (lf 44535120453641) (lf 44535120453641)) (lf 1080995317913796782) (lf 810731499300347928))) (node (node (node (lf 84122371432583) (lf 900818886352986164) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071952929991475342) (lf 963869282075836468) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415303) (lf 17181212708) (lf 135804250415303) (lf 135804250415303)) (lf 141303352131776)) (node (node (lf 1204243) (lf 810734804009386014) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 747682760361295894) (lf 4362543157) (lf 4362543157)) (node (lf 6510338135) (lf 140748494602276) (lf 6510338135) (lf 6510338135)) (lf 3522881)) (node (node (lf 48929945329673) (lf 783709903683698712) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806208975238779568176) (lf 108862053597232) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912794663) (lf 1062958370958999622) (lf 6912794663) (lf 6912794663)) (lf 3416479)) (node (node (lf 15503581351) (lf 8264916051025648255006) (lf 15503581351) (lf 15503581351)) (node (lf 119310502125705) (lf 74772159791112) (lf 119310502125705) (lf 119310502125705)) (lf 141303419347177) (lf 734173611149213724))))) (node (node (node (node (node (lf 286725) (lf 783715955829489692) (lf 286725) (lf 286725)) (node (lf 7046750245) (lf 8264925058224903012382) (lf 7046750245) (lf 7046750245)) (node (lf 128107668906121) (lf 1153022668803866632) (lf 128107668906121) (lf 128107668906121)) (lf 7986913395)) (node (node (lf 110511187370117) (lf 963869282075574307) (lf 110511187370117) (lf 110511187370117)) (node (lf 62125695688749) (lf 8855446060660679245876) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571270) (lf 129753513033766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3219847)) (node (node (lf 14161191059) (lf 1008893187614048286) (lf 14161191059) (lf 14161191059)) (node (lf 532537) (lf 1130538756467507222) (lf 532537) (lf 532537)) (node (lf 778271) (lf 9076626836764408348708) (lf 778271) (lf 778271)) (lf 3260741)) (node (node (lf 101715094462601) (lf 7379508360984463310872) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197744825) (lf 127553751547952) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257831) (lf 1108013059601662032) (lf 15638257831) (lf 15638257831)) (lf 3359103))) (node (node (node (lf 1597587) (lf 1080953531236483100) (lf 1597587) (lf 1597587)) (node (lf 7046897673) (lf 1008893184392724510) (lf 7046897673) (lf 7046897673)) (node (lf 16040648847) (lf 1153049057083326472) (lf 16040648847) (lf 16040648847)) (lf 7852433461)) (node (node (lf 95117487743115) (lf 109964249694280) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308920467) (lf 1080981565829988436) (lf 16308920467) (lf 16308920467)) (node (lf 53332287332425) (lf 127555697705016) (lf 53332287332425) (lf 53332287332425)) (lf 3162383)) (node (node (lf 86321931657363) (lf 1080959577745129518) (lf 86321931657363) (lf 86321931657363)) (node (lf 2056381) (lf 14496235547) (lf 2056381) (lf 2056381)) (node (lf 140752589668572) (lf 828753594659766310) (lf 140752589668572) (lf 140752589668572)) (lf 3391829)) (node (node (lf 1269907) (lf 6346391615862070296604) (lf 1269907) (lf 1269907)) (node (lf 11953940565910847266882) (lf 1130531062973005892) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 131957033566408) (lf 107213927612460))) (node (node (node (lf 11074117765) (lf 107212987596830) (lf 11074117765) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 8265006130714777223212) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16309182611) (lf 738671705970737172) (lf 16309182611) (lf 16309182611)) (lf 7986913337)) (node (node (lf 25840603750411) (lf 1008923970718318659) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859493557) (lf 1130533257969762312) (lf 134702859493557) (lf 134702859493557)) (node (lf 1008925627905540248) (lf 17181491270) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3408159)) (node (node (lf 47830836387863) (lf 117657408553044) (lf 47830836387863) (lf 47830836387863)) (node (lf 532541) (lf 891802896575283236) (lf 532541) (lf 532541)) (node (lf 1925283) (lf 1098986069003108400) (lf 1925283) (lf 1925283)) (lf 3440993)) (node (node (lf 86441664369572064459407374) (lf 8855211860285916020764) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 118210990497927) (lf 8559955857719852957704) (lf 118210990497927) (lf 118210990497927)) (lf 15906676909) (lf 123154966773827))) (node (node (node (lf 11208302727) (lf 1008900885470511148) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810447) (lf 1080959575597416494) (lf 61026049810447) (lf 61026049810447)) (node (lf 65426781003799) (lf 11006246948) (lf 65426781003799) (lf 65426781003799)) (lf 208914457788476)) (node (node (lf 10671480967) (lf 774704907478728732) (lf 10671480967) (lf 10671480967)) (node (lf 16577405079) (lf 1098963530759962638) (lf 16577405079) (lf 16577405079)) (node (lf 1810525) (lf 135256305746036) (lf 1810525) (lf 1810525)) (lf 3391797)) (node (node (lf 10671546503) (lf 7084261376612771282968) (lf 10671546503) (lf 10671546503)) (node (lf 532543) (lf 1130522264866586662) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 140753998102576) (lf 15906676933) (lf 15906676933)) (lf 3482023)) (node (node (lf 99517413499013) (lf 7896107269240841109532) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 738665108900970504) (lf 44535120437257) (lf 44535120437257)) (lf 62129856913489) (lf 900803493189935128)))) (node (node (node (node (lf 1106053) (lf 864776894858919964) (lf 1106053) (lf 1106053)) (node (lf 3825524745) (lf 7896017198347805163550) (lf 3825524745) (lf 3825524745)) (node (lf 1044953874296258696) (lf 8707754990291166740488) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16443662547)) (node (node (lf 900803497552822404) (lf 900825483422728227) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362477613) (lf 963875879145603136) (lf 4362477613) (lf 4362477613)) (node (lf 9076798002144061472918) (lf 17181229094) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326211)) (node (node (lf 15944596496403) (lf 864785696119324716) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416622745) (lf 16845684774) (lf 12416622745) (lf 12416622745)) (node (lf 1827031) (lf 8560172045895129923620) (lf 1827031) (lf 1827031)) (lf 3227975)) (node (node (lf 119307280490633) (lf 8855247886883911794712) (lf 119307280490633) (lf 119307280490633)) (node (lf 1153027620231151800) (lf 138005084799024) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 8707908156658962727000) (lf 16577781959) (lf 16577781959)) (lf 3473791))) (node (node (node (lf 1409359877) (lf 878296495940796446) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 8855446048566051340318) (lf 11611234443) (lf 11611234443)) (node (lf 15973728398) (lf 135249326424076) (lf 15973728398) (lf 15973728398)) (lf 134706416615604)) (node (node (lf 86321394720901) (lf 1008916274136809507) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864371) (lf 1130493675550572552) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385241) (lf 17181376568) (lf 5973385241) (lf 5973385241)) (lf 3162391)) (node (node (lf 99516339658901) (lf 963869285968166964) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056383) (lf 15838961772) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 8560118003799113007142) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359063)) (node (node (lf 10478164998020038606860) (lf 7379409283991684235292) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11953940565910645915652) (lf 1130531063107223622) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7584194667) (lf 105564056191040))) (node (node (node (lf 13221798021) (lf 1080950779504255006) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 8265105209906579554348) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327403610133) (lf 1044916484390387732) (lf 64327403610133) (lf 64327403610133)) (lf 7852597337)) (node (node (lf 96216999387275) (lf 702645114417414168) (lf 96216999387275) (lf 96216999387275)) (node (lf 6936804533563976614036) (lf 140747891343368) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778323) (lf 16375513168) (lf 778323) (lf 778323)) (lf 3162407)) (node (node (lf 87421443301523) (lf 1080981567977685078) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094009373) (lf 1071946881670430756) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 127550328799280) (lf 1876069) (lf 1876069)) (lf 3195235)) (node (node (lf 999903581552459918) (lf 7084360458003596869660) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1646665) (lf 8559964864919107715080) (lf 1646665) (lf 1646665)) (lf 7449960495) (lf 131954482741360))) (node (node (node (lf 13355835527) (lf 878307492130979886) (lf 13355835527) (lf 13355835527)) (node (lf 96218744414351) (lf 864790090139303988) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 11006509092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 210014640652350)) (node (node (lf 79724190736521) (lf 900805697045331996) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287270038) (lf 85222083657748) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 761941) (lf 7969741127546529169444) (lf 761941) (lf 761941)) (lf 3391803)) (node (node (lf 7895918115861830975622) (lf 8855148807692109463576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1581247) (lf 1130534359494672422) (lf 1581247) (lf 1581247)) (node (lf 15369543845) (lf 8707755023276515573828) (lf 15369543845) (lf 15369543845)) (lf 3424633)) (node (node (lf 1026915284114751620) (lf 1080949679992766492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 1153011673687425032) (lf 48933703852041) (lf 48933703852041)) (lf 62129722695729) (lf 83568521404440)))) (node (node (node (node (lf 1138823) (lf 85767544659996) (lf 1138823) (lf 1138823)) (node (lf 3288637449) (lf 864777995511398430) (lf 3288637449) (lf 3288637449)) (node (lf 15906414733) (lf 1062924286098538504) (lf 15906414733) (lf 15906414733)) (lf 958579)) (node (node (lf 5033287691) (lf 105558753960000) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 8855401031261475225664) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 655408) (lf 48934106603593) (lf 48934106603593)) (lf 3514795)) (node (node (lf 29139004497941) (lf 1008900884195442732) (lf 29139004497941) (lf 29139004497941)) (node (lf 516157) (lf 13153894427) (lf 516157) (lf 516157)) (node (lf 12986944728738600517712) (lf 9002902910864219226148) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457353)) (node (node (lf 972861642219094152) (lf 8265006119719660945432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 565315) (lf 1130512370469748792) (lf 565315) (lf 565315)) (lf 7584161865) (lf 83572547936280))) (node (node (node (lf 4630618117) (lf 878300893987373086) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 7084360466799689891884) (lf 1417261) (lf 1417261)) (node (lf 184724396580936) (lf 135249460641806) (lf 184724396580936) (lf 184724396580936)) (lf 974951)) (node (node (lf 10537279629) (lf 117658683621460) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864341) (lf 137997836484616) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973286937) (lf 127556503011396) (lf 5973286937) (lf 5973286937)) (lf 3424537)) (node (node (lf 702645114753925252) (lf 105562780631104) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1400987) (lf 16846340214) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 882806686598234160) (lf 1876163) (lf 1876163)) (lf 3359067)) (node (node (lf 990878240020267148) (lf 8855148809891132719132) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026930679425286276) (lf 138004279394384) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7315693613) (lf 109964250185800))) (node (node (node (lf 4764803079) (lf 810742501865848876) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674276) (lf 7896017207143898185774) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400632852) (lf 90170020102166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1693418338862825560)) (node (node (lf 9731956871) (lf 810731505474502680) (lf 9731956871) (lf 9731956871)) (node (lf 9002857884217955877012) (lf 85221546786828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 134154915053656) (lf 2056413) (lf 2056413)) (lf 3391789)) (node (node (lf 10671562903) (lf 6420169582758764707864) (lf 10671562903) (lf 10671562903)) (node (lf 12953559213) (lf 91269867372582) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 140751984590896) (lf 7852564549) (lf 7852564549)) (lf 3342691)) (node (node (lf 352291) (lf 8264952078723155656732) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 101164197019656) (lf 40136939708425) (lf 40136939708425)) (lf 16175194343) (lf 711652308504789016))) (node (node (node (lf 1122313) (lf 864790095440904244) (lf 1122313) (lf 1122313)) (node (lf 131404458745999) (lf 900818887158333492) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311441748119) (lf 130852890460196) (lf 119311441748119) (lf 119311441748119)) (lf 17248944352)) (node (node (lf 9731948684) (lf 1080949682140479516) (lf 9731948684) (lf 9731948684)) (node (lf 1515577) (lf 1130537656821645332) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 972867685371478052) (lf 15101304989) (lf 15101304989)) (lf 3375425)) (node (node (lf 48929945346069) (lf 6641611576436974796824) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564831) (lf 101165472088112) (lf 1564831) (lf 1564831)) (node (lf 7986864231) (lf 1098986069003206724) (lf 7986864231) (lf 7986864231)) (lf 3219847)) (node (node (lf 6912598055) (lf 6641602572536254922782) (lf 6912598055) (lf 6912598055)) (node (lf 128106595147973) (lf 9002758780282980319240) (lf 128106595147973) (lf 128106595147973)) (lf 132507192107241) (lf 1008913529116033048)))) (node (node (node (node (lf 1204363) (lf 963877533110681628) (lf 1204363) (lf 1204363)) (node (lf 7046733833) (lf 900806792530427934) (lf 7046733833) (lf 7046733833)) (node (lf 15839297676) (lf 8707908112678497615880) (lf 15839297676) (lf 15839297676)) (lf 958549)) (node (node (lf 24740957888523) (lf 1008911876090257472) (lf 24740957888523) (lf 24740957888523)) (node (lf 12148170899) (lf 8265105225299742343240) (lf 12148170899) (lf 12148170899)) (node (lf 6510288983) (lf 15972810800) (lf 6510288983) (lf 6510288983)) (lf 3326217)) (node (node (lf 46731190509573) (lf 900815592649981998) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564861) (lf 13288824902) (lf 1564861) (lf 1564861)) (node (lf 1585320401323098192) (lf 9076770951952484466724) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211601)) (node (node (lf 237595) (lf 1008889885857841176) (lf 237595) (lf 237595)) (node (lf 1614019) (lf 1130537659237564472) (lf 1614019) (lf 1614019)) (lf 131957033582820) (lf 89620802043934))) (node (node (node (lf 10000343173) (lf 900806791725080606) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 8264952087519248678956) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 107762072190996) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 11610988677) (lf 123158389325908) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593222676) (lf 137997836746760) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709622395033) (lf 13288210502) (lf 123709622395033) (lf 123709622395033)) (lf 3440925)) (node (node (lf 810733705035423876) (lf 109960827142216) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1548349) (lf 747687708499165220) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 1071957873766367280) (lf 1892547) (lf 1892547)) (lf 3539291)) (node (node (lf 1302559) (lf 7379472334386467536924) (lf 1302559) (lf 1302559)) (node (lf 12027736542807803314182) (lf 1130537662458789992) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15906726061) (lf 117657408552995))) (node (node (node (lf 4764917767) (lf 900827139401121836) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 8265006131814288850990) (lf 1433647) (lf 1433647)) (node (lf 48934106587159) (lf 17181098006) (lf 48934106587159) (lf 48934106587159)) (lf 2056427)) (node (node (lf 96217938911371) (lf 963853892805378072) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819308711) (lf 747682759824424974) (lf 12819308711) (lf 12819308711)) (node (lf 1826971) (lf 135255500439656) (lf 1826971) (lf 1826971)) (lf 3457327)) (node (node (lf 14429659287) (lf 7895909108658213191704) (lf 14429659287) (lf 14429659287)) (node (lf 12684992669) (lf 1130512369261789222) (lf 12684992669) (lf 12684992669)) (node (lf 16443580645) (lf 140753326932016) (lf 16443580645) (lf 16443580645)) (lf 3211631)) (node (node (lf 1400995) (lf 7896071240443822080028) (lf 1400995) (lf 1400995)) (node (lf 57730333745223) (lf 127552476479496) (lf 57730333745223) (lf 57730333745223)) (lf 1974385) (lf 810737553325326360))) (node (node (node (lf 110510650499207) (lf 98961684070435) (lf 110510650499207) (lf 110510650499207)) (node (lf 1071961176664260750) (lf 1008905279020630068) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441649815) (lf 11140464678) (lf 119311441649815) (lf 119311441649815)) (lf 141303352131776)) (node (node (lf 1543675923) (lf 864777999537930270) (lf 1543675923) (lf 1543675923)) (node (lf 3825639449) (lf 85222217875478) (lf 3825639449) (lf 3825639449)) (node (lf 794719) (lf 7305739405685070168100) (lf 794719) (lf 794719)) (lf 3547567)) (node (node (lf 48932092846101) (lf 7895990173451506008088) (lf 48932092846101) (lf 48932092846101)) (node (lf 1441187619047702584) (lf 138001997414448) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108203214782563847118569510) (lf 1098987168514834502) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3441021)) (node (node (lf 1035923583015338118) (lf 6641611579735509680158) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 1044909887320358920) (lf 128106595147913) (lf 128106595147913)) (lf 132507124990184) (lf 711654507528044572))))) (node (node (node (node (node (lf 90119) (lf 878297595318222876) (lf 90119) (lf 90119)) (node (lf 3825606695) (lf 7084360459103108497438) (lf 3825606695) (lf 3825606695)) (node (lf 1044953874296258756) (lf 8707745983091911983112) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7852679219)) (node (node (lf 110511187435657) (lf 963869287243235380) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362477615) (lf 900825484228100160) (lf 4362477615) (lf 4362477615)) (node (lf 8191327264458147414166) (lf 130853024677926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227907)) (node (node (lf 14161207443) (lf 1080950781652107294) (lf 14161207443) (lf 14161207443)) (node (lf 4362543129) (lf 11007123492) (lf 4362543129) (lf 4362543129)) (node (lf 15101321431) (lf 1153022670682914852) (lf 15101321431) (lf 15101321431)) (lf 3293509)) (node (node (lf 119307280507017) (lf 810731501447970840) (lf 119307280507017) (lf 119307280507017)) (node (lf 141300197728441) (lf 138004279394352) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577847527) (lf 140753058463824) (lf 16577847527) (lf 16577847527)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 1080949679992627228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940896786848202788) (lf 1080950779504394270) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 15973728454) (lf 1153055654153191432) (lf 15973728454) (lf 15973728454)) (lf 16443654372)) (node (node (lf 9731940491) (lf 963880277192015907) (lf 9731940491) (lf 9731940491)) (node (lf 1482805) (lf 1080987063388209236) (lf 1482805) (lf 1482805)) (node (lf 6510288981) (lf 129754720993336) (lf 6510288981) (lf 6510288981)) (lf 3244303)) (node (node (lf 99516071190675) (lf 864790094165835828) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564851) (lf 14496784472) (lf 1564851) (lf 1564851)) (node (lf 140752589668568) (lf 1044926379994775590) (lf 140752589668568) (lf 140752589668568)) (lf 3424597)) (node (node (lf 1269899) (lf 6420178592157042720796) (lf 1269899) (lf 1269899)) (node (lf 11953868501719538221060) (lf 1130533261996294212) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 7449976939) (lf 95668451541038))) (node (node (node (lf 13221601413) (lf 963857187447791646) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 900814489111822380) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1089988771729391762) (lf 7969732111551181389844) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7986815065)) (node (node (lf 25840603750407) (lf 1008923977362178134) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716973625493) (lf 1130534357481406472) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866572952) (lf 14496235600) (lf 123159866572952) (lf 123159866572952)) (lf 3440927)) (node (node (lf 47830836371475) (lf 123154966773844) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074925) (lf 1130512369127571492) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 140750642249776) (lf 1990851) (lf 1990851)) (lf 3490145)) (node (node (lf 855771350710796430) (lf 7084333436405832597532) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15503909063) (lf 7231799291609604079624) (lf 15503909063) (lf 15503909063)) (lf 1080994218402152620) (lf 123158389719136))) (node (node (node (lf 13355786375) (lf 810743601377476654) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 8265105211006091182126) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 101166076067876) (lf 65426780905495) (lf 65426780905495)) (lf 1711431637323710524)) (node (node (lf 11745222791) (lf 783712106733486108) (lf 11745222791) (lf 11745222791)) (node (lf 12013854871) (lf 738675560972320788) (lf 12013854871) (lf 12013854871)) (node (lf 6510321749) (lf 17181868148) (lf 6510321749) (lf 6510321749)) (lf 3424565)) (node (node (lf 118208171532423) (lf 7379409281792660979736) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228243487) (lf 1044926383417786406) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 9002893914660080746552) (lf 15906676901) (lf 15906676901)) (lf 3252619)) (node (node (lf 125906229502117) (lf 8265042150715703230492) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 6789140484234552836104) (lf 57730333745221) (lf 57730333745221)) (lf 62129856913457) (lf 900803493190197272)))) (node (node (node (node (lf 1204357) (lf 900805692213452828) (lf 1204357) (lf 1204357)) (node (lf 7046897703) (lf 8264952079822667284510) (lf 7046897703) (lf 7046897703)) (node (lf 1486246156182241290) (lf 9002902895471056437256) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 16577880275)) (node (node (lf 900803498022609030) (lf 900825483422752832) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7583703085) (lf 1008911876090396736) (lf 7583703085) (lf 7583703085)) (node (lf 9076798001593970114710) (lf 12348489776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3416479)) (node (node (lf 29139004465171) (lf 900814493138354220) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526425) (lf 1269808) (lf 12953526425) (lf 12953526425)) (node (lf 14967038111) (lf 9002893903664964468772) (lf 14967038111) (lf 14967038111)) (lf 3260743)) (node (node (lf 119309428007061) (lf 7379562404179991855128) (lf 119309428007061) (lf 119309428007061)) (node (lf 140750441922748) (lf 17181138992) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781927) (lf 1153055659521900632) (lf 16577781927) (lf 16577781927)) (lf 3506559))) (node (node (node (lf 4630585349) (lf 878297595452440606) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 6641611587432091074604) (lf 15772000427) (lf 15772000427)) (node (lf 130856783495310) (lf 1153055654421626892) (lf 130856783495310) (lf 130856783495310)) (lf 16443539636)) (node (node (lf 95117487743109) (lf 1008916274136809539) (lf 95117487743109) (lf 95117487743109)) (node (lf 29140480991253) (lf 747682759421771784) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288969) (lf 108864805060676) (lf 6510288969) (lf 6510288969)) (lf 3211543)) (node (node (lf 99516071190661) (lf 1008905282241953844) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466539) (lf 16375832692) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 9003056034351061729318) (lf 1892581) (lf 1892581)) (lf 3408215)) (node (node (lf 85837127663780156267462668) (lf 711654508668895260) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369576645) (lf 1071965573368102982) (lf 15369576645) (lf 15369576645)) (lf 7315742765) (lf 105562780491840))) (node (node (node (lf 1105927) (lf 1080971123556745246) (lf 1105927) (lf 1105927)) (node (lf 130304812884133) (lf 8855446056262632734764) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135043605) (lf 9002983966861419020308) (lf 64327135043605) (lf 64327135043605)) (lf 7852597305)) (node (node (lf 9731956875) (lf 711652313672171544) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424759972) (lf 698136016963354636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765570287955020955674) (lf 16509747280) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3326247)) (node (node (lf 10268893331) (lf 1080987065535823968) (lf 10268893331) (lf 10268893331)) (node (lf 499757) (lf 1130537657895387172) (lf 499757) (lf 499757)) (node (lf 7047258181) (lf 129749620490288) (lf 7047258181) (lf 7047258181)) (lf 3228003)) (node (node (lf 8191210140077751713934) (lf 7379508363183486566428) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453701) (lf 90169080578056) (lf 44535120453701) (lf 44535120453701)) (lf 7449927727) (lf 734172511369134104))) (node (node (node (lf 11208417415) (lf 963877534318641198) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 7896071253637961613364) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038389123694614) (lf 118758262374436) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 210014640521278)) (node (node (lf 79724123619464) (lf 85771571331100) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107986675349635222) (lf 137998641790996) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6241820701) (lf 9002758795676143108132) (lf 6241820701) (lf 6241820701)) (lf 3440955)) (node (node (lf 1253401) (lf 6641602569237720039448) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 1098969578946330662) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 9002902928456405270596) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 1026919682161262724) (lf 8265105201110486532124) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874249) (lf 747672308155727880) (lf 57729796874249) (lf 57729796874249)) (lf 62129722499121) (lf 107212584943640)))) (node (node (node (node (lf 1204359) (lf 107212853379100) (lf 1204359) (lf 1204359)) (node (lf 7046832165) (lf 7896071241543333707806) (lf 7046832165) (lf 7046832165)) (node (lf 15906611341) (lf 1098953083654373384) (lf 15906611341) (lf 15906611341)) (lf 7852679253)) (node (node (lf 9597722763) (lf 107215269298240) (lf 9597722763) (lf 9597722763)) (node (lf 7717953587) (lf 8855446067257749012544) (lf 7717953587) (lf 7717953587)) (node (lf 5973401685) (lf 14496235568) (lf 5973401685) (lf 5973401685)) (lf 3547567)) (node (node (lf 46731190542357) (lf 1080958478233501740) (lf 46731190542357) (lf 46731190542357)) (node (lf 516123) (lf 13154607172) (lf 516123) (lf 516123)) (node (lf 1585320401457348696) (lf 9076689887159191650340) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244363)) (node (node (lf 972878684850667668) (lf 900803493995544600) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 581699) (lf 138001057972280) (lf 581699) (lf 581699)) (lf 925801) (lf 107212585435160))) (node (node (node (lf 4630683653) (lf 864780749256523806) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 7379508371979579588652) (lf 26941055131661) (lf 26941055131661)) (node (lf 184725470322760) (lf 90169885884436) (lf 184725470322760) (lf 184725470322760)) (lf 974935)) (node (node (lf 11611021453) (lf 117653516222531) (lf 11611021453) (lf 11611021453)) (node (lf 64324987297813) (lf 1130504670667014152) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509769) (lf 134153572876356) (lf 123709622509769) (lf 123709622509769)) (lf 3490073)) (node (node (lf 810733705035423890) (lf 963875883037933632) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 2056363) (lf 2097179) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 101160438923312) (lf 1876131) (lf 1876131)) (lf 3391835)) (node (node (lf 990895282651873428) (lf 6420241642551826022428) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630279) (lf 138005084799056) (lf 1630279) (lf 1630279)) (lf 13429734148749317144620) (lf 9664364579))) (node (node (node (lf 1543626759) (lf 878300894926897196) (lf 1543626759) (lf 1543626759)) (node (lf 1062944631225090188) (lf 8264952088618760306734) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726246480931749908) (lf 10066722838) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1693418338862694456)) (node (node (lf 96217938927759) (lf 864774701003046936) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 882790748511567884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810587) (lf 135254426697816) (lf 1810587) (lf 1810587)) (lf 3457325)) (node (node (lf 118208171548823) (lf 6641530511643681980440) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559197) (lf 137999849750566) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 1071984262045827120) (lf 7852564517) (lf 7852564517)) (lf 3424615)) (node (node (lf 417827) (lf 8855247889082935050268) (lf 417827) (lf 417827)) (node (lf 48933703852103) (lf 107761266884616) (lf 48933703852103) (lf 48933703852103)) (lf 16175194287) (lf 878296495538143256))) (node (node (node (lf 4899151881) (lf 864790088998453300) (lf 4899151881) (lf 4899151881)) (node (lf 855780147877691534) (lf 8265042163909842763828) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122610110881991) (lf 134151425392676) (lf 122610110881991) (lf 122610110881991)) (lf 17248944320)) (node (node (lf 9731948680) (lf 774706006990356510) (lf 9731948680) (lf 9731948680)) (node (lf 4362543157) (lf 10403102742) (lf 4362543157) (lf 4362543157)) (node (lf 1810589) (lf 1044925280483147812) (lf 1810589) (lf 1810589)) (lf 3408193)) (node (node (lf 48932092846103) (lf 7084333434206809341976) (lf 48932092846103) (lf 48932092846103)) (node (lf 12819226783) (lf 138001057775664) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 1107993268392165444) (lf 7449927751) (lf 7449927751)) (lf 3375485)) (node (node (lf 10847144907794593103878) (lf 7084324430306089467934) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 1153012773199069192) (lf 110514274869385) (lf 110514274869385)) (lf 141303419363565) (lf 1080947480969371672)))) (node (node (node (node (lf 1335435) (lf 1008895937198424092) (lf 1335435) (lf 1335435)) (node (lf 3825606665) (lf 7896107270340352737310) (lf 3825606665) (lf 3825606665)) (node (lf 15839494284) (lf 8781695088973470040072) (lf 15839494284) (lf 15839494284)) (lf 958517)) (node (node (lf 24740957888517) (lf 1080969474624847936) (lf 24740957888517) (lf 24740957888517)) (node (lf 16308936883) (lf 8855401035659521736776) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348761) (lf 16375513136) (lf 53332287348761) (lf 53332287348761)) (lf 3178765)) (node (node (lf 46732801187861) (lf 95667175981102) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 16845946950) (lf 1548467) (lf 1548467)) (node (lf 141302345490649) (lf 9003056033251550101540) (lf 141302345490649) (lf 141302345490649)) (lf 3244369)) (node (node (lf 253979) (lf 1080947480969510936) (lf 253979) (lf 253979)) (node (lf 1630403) (lf 891820488761327684) (lf 1630403) (lf 1630403)) (lf 1080992019110461640) (lf 86871082819614))) (node (node (node (lf 11074084997) (lf 900827138461597726) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 7379562415175108132908) (lf 59926672416805) (lf 59926672416805)) (node (lf 102158438002440724053245970) (lf 134150351650836) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 135805928259798)) (node (node (lf 11611119757) (lf 131948912214051) (lf 11611119757) (lf 11611119757)) (node (lf 101716973740197) (lf 1130522262853320712) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866687688) (lf 118760544075846) (lf 123159866687688) (lf 123159866687688)) (lf 3490077)) (node (node (lf 1237015) (lf 963880281084444744) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 90170355744804) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 1098979471933243440) (lf 1892515) (lf 1892515)) (lf 3318163)) (node (node (lf 10551960965571011592206) (lf 774704903452196892) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 98531217821732469624815622) (lf 1130537662727225452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175177957) (lf 117657408553027))) (node (node (node (lf 4765048839) (lf 94563637493795) (lf 4765048839) (lf 4765048839)) (node (lf 26941189316623) (lf 7896107279136445759534) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426915254343) (lf 140747555078166) (lf 65426915254343) (lf 65426915254343)) (lf 208914994790492)) (node (node (lf 10671480971) (lf 1008889889079164952) (lf 10671480971) (lf 10671480971)) (node (lf 16577454265) (lf 1044920335231418382) (lf 16577454265) (lf 16577454265)) (node (lf 2056403) (lf 17181769832) (lf 2056403) (lf 2056403)) (lf 3162419)) (node (node (lf 10671546515) (lf 8264843990133075312664) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 91269867634726) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 1099009158747635760) (lf 15638241477) (lf 15638241477)) (lf 3244399)) (node (node (lf 1466531) (lf 8265006121918684200988) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 129751499767816) (lf 57729259986953) (lf 57729259986953)) (lf 62129856946281) (lf 810731500307120152))) (node (node (node (lf 110511187370119) (lf 98966985932852) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176664227982) (lf 1080962874132299828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 101166210285606) (lf 118211661586583) (lf 118211661586583)) (lf 141303352131776)) (node (node (lf 3422724115) (lf 900806796556959774) (lf 3422724115) (lf 3422724115)) (node (lf 466997) (lf 891797948437413910) (lf 466997) (lf 466997)) (node (lf 6510338079) (lf 7969822192339821985828) (lf 6510338079) (lf 6510338079)) (lf 3178821)) (node (node (lf 10330573028832560971784) (lf 8264925054926368129048) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047702576) (lf 16844980272) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040927463) (lf 8707908146763358076998) (lf 16040927463) (lf 16040927463)) (lf 3473789)) (node (node (lf 3288653861) (lf 7084333437505344225310) (lf 3288653861) (lf 3288653861)) (node (lf 128107668906181) (lf 1098953083654111240) (lf 128107668906181) (lf 128107668906181)) (lf 140753663541484) (lf 878288799225069596))))) (node (node (node (node (node (lf 155659) (lf 810737553593761820) (lf 155659) (lf 155659)) (node (lf 3288653833) (lf 7379508364282998194206) (lf 3288653833) (lf 3288653833)) (node (lf 972888033719779464) (lf 9002893888271801679880) (lf 972888033719779464) (lf 972888033719779464)) (lf 7986896947)) (node (node (lf 684626317392527492) (lf 963877534721294388) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7583703087) (lf 7896107289032050409536) (lf 7583703087) (lf 7583703087)) (node (lf 9076798002144061571222) (lf 134151559610406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260675)) (node (node (lf 7748434236364146507923) (lf 783720902826508332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466969) (lf 16845668388) (lf 466969) (lf 466969)) (node (lf 1843423) (lf 7305793448880598712356) (lf 1843423) (lf 1843423)) (lf 3162439)) (node (node (lf 119309428007063) (lf 7896017195049270280216) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115624304824) (lf 138004682096688) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 1071986461069115472) (lf 16040911047) (lf 16040911047)) (lf 3408255))) (node (node (node (lf 1089541) (lf 1080971123422527516) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 8265105202209998159902) (lf 3154485291) (lf 3154485291)) (node (lf 14899789966) (lf 90169349013516) (lf 14899789966) (lf 14899789966)) (lf 134706416615604)) (node (node (lf 95118293049483) (lf 963880277192015939) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638579237) (lf 10402988040) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287332377) (lf 134152767569976) (lf 53332287332377) (lf 53332287332377)) (lf 3178773)) (node (node (lf 99516339626131) (lf 900818891184865332) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564843) (lf 15570526312) (lf 1564843) (lf 1564843)) (node (lf 140752589652184) (lf 1098969576328527910) (lf 140752589652184) (lf 140752589652184)) (lf 3473749)) (node (node (lf 1286173) (lf 6641539521041959993372) (lf 1286173) (lf 1286173)) (node (lf 11953940559313576148996) (lf 108862053679174) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040960235) (lf 98965710725172))) (node (node (node (lf 11074183301) (lf 963877533244899358) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 963864884029325356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 64327403610181) (lf 891794095449096212) (lf 64327403610181) (lf 64327403610181)) (lf 7986815033)) (node (node (lf 1215997189164187654) (lf 1080981571400237142) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702591025317) (lf 1130537656016338952) (lf 134702591025317) (lf 134702591025317)) (node (lf 778333) (lf 15570108496) (lf 778333) (lf 778333)) (lf 3490079)) (node (node (lf 47830836371463) (lf 131951059927124) (lf 47830836371463) (lf 47830836371463)) (node (lf 4094074909) (lf 1044925283906158628) (lf 4094074909) (lf 4094074909)) (node (lf 1990819) (lf 1044943972181000240) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 999886538786652302) (lf 783712102706954268) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14430036103) (lf 7305586267904576503816) (lf 14430036103) (lf 14430036103)) (lf 1957999) (lf 131952335257712))) (node (node (node (lf 10134610055) (lf 864786796906020910) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169894) (lf 8855446057362144362542) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215151174) (lf 107763145932836) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986864191)) (node (node (lf 11745353871) (lf 810733704497758236) (lf 11745353871) (lf 11745353871)) (node (lf 855785096216887446) (lf 747682760227078164) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 794717) (lf 747687701318516772) (lf 794717) (lf 794717)) (lf 3522869)) (node (node (lf 14429708439) (lf 711652309645639704) (lf 14429708439) (lf 14429708439)) (node (lf 516143) (lf 1130531060959739942) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 1153049060304551992) (lf 16443547845) (lf 16443547845)) (lf 3375481)) (node (node (lf 810742502000967812) (lf 963856087936303132) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259970569) (lf 7305649318299359805448) (lf 57729259970569) (lf 57729259970569)) (lf 62129856716849) (lf 83568521142296)))) (node (node (node (node (lf 1335429) (lf 900827138327379996) (lf 1335429) (lf 1335429)) (node (lf 7046750217) (lf 8855247890182446678046) (lf 7046750217) (lf 7046750217)) (node (lf 15906611397) (lf 9076689871766028861448) (lf 15906611397) (lf 15906611397)) (lf 9224480056519836713138)) (node (node (lf 900803498022609028) (lf 900827140743299136) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 62126769446957) (lf 1080969471202066496) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777753) (lf 13153894448) (lf 1777753) (lf 1777753)) (lf 3449251)) (node (node (lf 46731190509587) (lf 94567664353324) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288703129) (lf 2056240) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826975) (lf 7969885242734605287460) (lf 1826975) (lf 1826975)) (lf 3293511)) (node (node (lf 119309428007049) (lf 864774696976515096) (lf 119309428007049) (lf 119309428007049)) (node (lf 140750441922744) (lf 17181925424) (lf 140750441922744) (lf 140750441922744)) (node (lf 15503777959) (lf 8781713156148537688168) (lf 15503777959) (lf 15503777959)) (lf 3539327))) (node (node (node (lf 1409392645) (lf 810737553727979550) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 7084333445201925619756) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192777) (lf 90169483231246) (lf 62128917192777) (lf 62128917192777)) (lf 2023543)) (node (node (lf 9731940485) (lf 1008916280780783688) (lf 9731940485) (lf 9731940485)) (node (lf 64324987412501) (lf 1130494775062216712) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287234073) (lf 13153992772) (lf 53332287234073) (lf 53332287234073)) (lf 3277079)) (node (node (lf 99516339626117) (lf 1080962876280012852) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466523) (lf 16846323828) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 1153049059096592422) (lf 1925349) (lf 1925349)) (lf 3424599)) (node (node (lf 103914386137229) (lf 7895918118056491204636) (lf 103914386137229) (lf 103914386137229)) (node (lf 13490495621) (lf 138003205521488) (lf 13490495621) (lf 13490495621)) (lf 7584194661) (lf 109960827043875))) (node (node (node (lf 1543577607) (lf 783720904101576748) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 7084360467899201519662) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 9003056024455457079316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852466233)) (node (node (lf 87420906365063) (lf 774702708455473176) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424759956) (lf 738675560435449868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 2097232) (lf 1827037) (lf 1827037)) (lf 3408169)) (node (node (lf 118207768879251) (lf 5829873772398985314328) (lf 118207768879251) (lf 118207768879251)) (node (lf 499741) (lf 1107975678689460260) (lf 499741) (lf 499741)) (node (lf 7852630117) (lf 130849266335792) (lf 7852630117) (lf 7852630117)) (lf 3260771)) (node (node (lf 303139) (lf 810733700471226396) (lf 303139) (lf 303139)) (node (lf 48933166964805) (lf 91268592222216) (lf 48933166964805) (lf 48933166964805)) (lf 13503521126143666995246) (lf 878287699444989976))) (node (node (node (lf 13355901063) (lf 1080959579020197934) (lf 13355901063) (lf 13355901063)) (node (lf 131404458746023) (lf 8265006135112823734324) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311441748167) (lf 127554355527716) (lf 119311441748167) (lf 119311441748167)) (lf 210014103650366)) (node (node (lf 79724123619464) (lf 963856091828633628) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974287171734) (lf 891797948303196180) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 761885) (lf 1153012775078117412) (lf 761885) (lf 761885)) (lf 3522875)) (node (node (lf 13745439023113) (lf 774702704428941336) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 1130537658029604902) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 9076689904751377694788) (lf 7449944167) (lf 7449944167)) (lf 3539321)) (node (node (lf 8412526040113556504708) (lf 8855401011470265925660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877828) (lf 6789149491433807593480) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129454063665) (lf 963853888912908312)))) (node (node (node (node (lf 1335431) (lf 963859940924637212) (lf 1335431) (lf 1335431)) (node (lf 3825508361) (lf 8265006123018195828766) (lf 3825508361) (lf 3825508361)) (node (lf 15839494340) (lf 1107960283043332104) (lf 15839494340) (lf 15839494340)) (lf 7852679221)) (node (node (lf 765696608578928779) (lf 963875879145463872) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 11289920812058490978322) (lf 963880277192114248) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 48934106603545) (lf 15570108464) (lf 48934106603545) (lf 48934106603545)) (lf 3178761)) (node (node (lf 46732801155093) (lf 810743600102408238) (lf 46732801155093) (lf 46732801155093)) (node (lf 417835) (lf 16845930564) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 1153030367264423972) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260747)) (node (node (lf 972878684850667656) (lf 8265042148516679974936) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 614467) (lf 1044936279022436408) (lf 614467) (lf 614467)) (lf 860233) (lf 89620667826204))) (node (node (node (lf 4630814725) (lf 864777994370547742) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 810742496564248620) (lf 24741897609229) (lf 24741897609229)) (node (lf 184725470445649) (lf 9932505108) (lf 184725470445649) (lf 184725470445649)) (lf 7986896983)) (node (node (lf 95118293049477) (lf 117660831105108) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337380) (lf 1130512367248523272) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509721) (lf 135253084520516) (lf 123709622509721) (lf 123709622509721)) (lf 3375389)) (node (node (lf 810731505810817156) (lf 1008911879311720512) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2056347) (lf 2097307) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 1044936275599491120) (lf 1925351) (lf 1925351)) (lf 3440987)) (node (node (lf 990895282651873420) (lf 6641602571436743295004) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736550504451858498) (lf 138005219033168) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16175177963) (lf 9664364611))) (node (node (node (lf 4764852231) (lf 864785697394393132) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674252) (lf 7379562416274619760686) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400518164) (lf 108861718052886) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1693417238545760312)) (node (node (lf 10671497359) (lf 900803498022076440) (lf 10671497359) (lf 10671497359)) (node (lf 12416606375) (lf 891797947766325260) (lf 12416606375) (lf 12416606375)) (node (lf 1827027) (lf 17181638744) (lf 1827027) (lf 1827027)) (lf 3359023)) (node (node (lf 10268893319) (lf 7379400274593406222360) (lf 10268893319) (lf 10268893319)) (node (lf 12685058221) (lf 882796796832153638) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 1099005860212703280) (lf 6778560549) (lf 6778560549)) (lf 3309933)) (node (node (lf 1351843) (lf 7379562406379015110684) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 108860778528776) (lf 57729796874311) (lf 57729796874311)) (lf 16040911023) (lf 783709902542848024))) (node (node (node (lf 9740205143286557491204) (lf 900818886352863267) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176664260774) (lf 8855337974269622157364) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122610110881943) (lf 135250937036836) (lf 122610110881943) (lf 122610110881943)) (lf 17248813248)) (node (node (lf 9731932296) (lf 783713206245113886) (lf 9731932296) (lf 9731932296)) (node (lf 35737953542169) (lf 738675561106538518) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826911) (lf 1098968476816900132) (lf 1826911) (lf 1826911)) (lf 3506497)) (node (node (lf 31337759285257) (lf 7379481339386699038744) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 107762541953072) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 9076843027138708570180) (lf 7986798663) (lf 7986798663)) (lf 3391869)) (node (node (lf 11745419399) (lf 774706002963824670) (lf 11745419399) (lf 11745419399)) (node (lf 128107668906183) (lf 828737101985349640) (lf 128107668906183) (lf 128107668906183)) (lf 141303419363561) (lf 1080971123154092056)))) (node (node (node (node (lf 1597579) (lf 1008892084880957468) (lf 1597579) (lf 1597579)) (node (lf 7046897713) (lf 8265042151815214858270) (lf 7046897713) (lf 7046897713)) (node (lf 129757137633420) (lf 9003056017858387312648) (lf 129757137633420) (lf 129757137633420)) (lf 7852433461)) (node (node (lf 1206988890263601156) (lf 109956800512035) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466515) (lf 8855446071655795523656) (lf 1466515) (lf 1466515)) (node (lf 5973401673) (lf 16509747248) (lf 5973401673) (lf 5973401673)) (lf 3195149)) (node (node (lf 46732801122309) (lf 963865987433283630) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548459) (lf 1269840) (lf 1548459) (lf 1548459)) (node (lf 141302345474265) (lf 1153049058962374692) (lf 141302345474265) (lf 141302345474265)) (lf 3342675)) (node (node (lf 1286299) (lf 8265105198911463276568) (lf 1286299) (lf 1286299)) (node (lf 1728707) (lf 107762542051396) (lf 1728707) (lf 1728707)) (lf 128108541542600) (lf 107212988088350))) (node (node (node (lf 13221568645) (lf 89620801552414) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 864785692092792876) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309215443) (lf 135249863294996) (lf 16309215443) (lf 16309215443)) (lf 7986913385)) (node (node (lf 6346382602072256233604) (lf 131948912214083) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103916265447589) (lf 1044920334828765192) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159866687640) (lf 127556637229126) (lf 123159866687640) (lf 123159866687640)) (lf 3522845)) (node (node (lf 17044108140563) (lf 1008916277358231624) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362575917) (lf 137999715532836) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 140749836845104) (lf 1990891) (lf 1990891)) (lf 3375457)) (node (node (lf 10551960982613777399830) (lf 7895981168451274506268) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14430052551) (lf 7305577260705321746440) (lf 14430052551) (lf 14430052551)) (lf 132507057823917) (lf 117660831580246))) (node (node (node (lf 9597689991) (lf 107213927120940) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060967) (lf 963865983540953134) (lf 61026184060967) (lf 61026184060967)) (node (lf 48934106488855) (lf 1153056754604359702) (lf 48934106488855) (lf 48934106488855)) (lf 208914994790460)) (node (node (lf 11745222795) (lf 1080947483117223960) (lf 11745222795) (lf 11745222795)) (node (lf 12416508055) (lf 1071941932995690510) (lf 12416508055) (lf 12416508055)) (node (lf 1728667) (lf 135255768875116) (lf 1728667) (lf 1728667)) (lf 3277107)) (node (node (lf 118208171532435) (lf 6420178589958019465240) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592303) (lf 137999850012710) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 140753461166128) (lf 15638241445) (lf 15638241445)) (lf 3285391)) (node (node (lf 1351717) (lf 8855301932278463594524) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 135249057988616) (lf 48933703852101) (lf 48933703852101)) (lf 62129856946257) (lf 864780748853870616))) (node (node (node (lf 84122371432581) (lf 98961684193332) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288719405) (lf 8265105214304626065460) (lf 3288719405) (lf 3288719405)) (node (lf 135804653068439) (lf 11140726822) (lf 135804653068439) (lf 135804653068439)) (lf 3162371)) (node (node (lf 3422740499) (lf 86871082958878) (lf 3422740499) (lf 3422740499)) (node (lf 3825639449) (lf 1044920335768289302) (lf 3825639449) (lf 3825639449)) (node (lf 778327) (lf 8560118002699601379364) (lf 778327) (lf 778327)) (lf 3195205)) (node (node (lf 84122774184073) (lf 8855220865286147522584) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047669808) (lf 118757658394672) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577798375) (lf 1062977062656868432) (lf 16577798375) (lf 16577798375)) (lf 3506557)) (node (node (lf 3825524773) (lf 7379481342685233922078) (lf 3825524773) (lf 3825524773)) (node (lf 119310502109321) (lf 140746615554056) (lf 119310502109321) (lf 119310502109321)) (lf 140753663541480) (lf 774708756574732316))))))
set_option maxRecDepth 524288 in
private def p24196 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x966064802484ab095418f82589dbb17542fd4edb82120652749c0351d253b6606c80f29daf0fe41ce847905dd3b5626784269da714242614db986e236e2137c1d91c8609b41378ed085830e1416046cd8de21b32768c2d706713b3e2c2863c9d9b00fc1ff8e8a9d1f03ec7474e0d89f63832765c37303893b2628784248e471de43914e93872615347494ec7820613821d4c39307513b1606f80249d87119c397c4cd0e5e1db439b4ebf81f605cc0a4475b83123afa210c42109c112061ce806f09020f223a5c5a50b9e14ac3ad87730e95001e00380c68d471dc4351475d8eca1d722dac23f0aa216d2760c18b1d7f00ec0454e978aba3a5a1d9c39b008a0eca75ec0d901191ba63c286e906313a7e2c08e9e9d77182431e4eb98566113409045298a520eea1dcc39507713ade0bf808a9d6b112449d4eb387360eca758c36b05ce0c741c34eaf8b063a862008ea09d5b00d422480fb0752052437e86ab8ee21aaa160c2c1062116d62d285b4839307246a74eab8a7614f401244118822138274fc55d1d3d3aa62d285e10aea173a753c57507753a963b9874b0a553a8e2c083f31d4315742cf4e9f87e6166274bc39b1d2d3a7606c80f49d37108c07a4e99835e04e274bc04907fa0eca74ac6ff0e1111de23b847388e6138271ac5c50a7e1892245c39d07ea38d2244c48909ae122a749c44907513a3e1c9805b07a211947468e8f02913a4626283bf097d159e1cd85669d1f1abc3864e8d8aee11941de4e8b830a3a26030808a85df162c03283c885db0bb419282ee9d0f156c2cf46a58eca1a92742c5450a7211ec1e44e83801605aa357c75f0d5d0b56201808c85a30b5418e82d09d03067427d83690cda367c0df4e7f8a160efc2414e7d8a0a148273dc5070a4539e61a1834d14652f4e5e98e7918de085c6514e798436088c6324bd397b62f4c10c8bcc9cef339463c82b5188139d60eb804303cd39ce1b084fd1c2118b608081308c5318b429886289ce31df436ac7630da939be2b581ee9cdb025405f4e6b81ba0092734c5c70849399e1b882e69ccb04040b546db8a5a14be29785d884d31b6c1344e63894a25626a7c09501d1353628584e08bbb35346a785dd1a95370e0d08dc309c139862788e189bfb0db46fe4e5f899e1092293c5070849072628781c88a4b149c26785249cbb13cc70c46ef86321bec37741cb86ea072a0dbc19f036d396e1b685d89cb314242904e5783b608ac0124e5586da0e1a729c0d301e939462bc83bb872a0eea727c29906711a0e0c286829c9b01240994e4b83b216242a44e49820a11cc2224e4788021662722c507084d390e2c4806303f5390630e861b125138fe71587188e0f1c1c3b886968f071e0c3c287209c7b2ed431f8bb69c77113c71cc77b0e4b1db43924e3787360ffc71ac03f076518362a486590c1a1382719c57d0b351dde1af83788d1b1ddc3468e318e821452717c34106f51dae3bd86550d1f1a3c3b54e2d89ce19721d3c393074d0ede1ca83b69c571dc43834e299c5238ac64081fd18dd38ae10a820918c138a66318c97040631ea713c4d50831389602f8065084d388e1a4865e9c4315f42cc460b8cb2182a70fcb31164a19145934e1d872615341f083a69c3708a419c4e198a0e1482305c60b09c1385e08081328f170dcc3c54e119c2214526ffc35f1bfd385631a86689c27145c708c37d1c1f1d143a386f6872306840e4413b8336145422581a8826b04d4006813a871f075c01e8569058e07b2047c39106360e3a046c08f00160232341c06101191a0600486830d01383628b8e0b8cde38266ce873e8d671db43594e0785420ce2702c29905d137fe1a1837c95c30e6c0eb804b00491d663b8875895bf2b8456f84e08e0b1cf43824097834a025a360cdff0d81380e2e3827a9c03039c13d4dff8f0a1cfa6fec22904f537ee2118cba9bf337b428b41cb8a1e068407381ca9bd3067c6f44df786aa0e326fac7010d431d943504de7833e379a6f9c7030d531d7c3544df18c121892373c4f108311a5634a86e68dff1dcc37f472b8f0a1caa6f7c6b90e811b4e3bc86d29bdb36943a047318e8e1cc26f5c68f0e5d37a627a8de786aa06da6f2c3531b991a4e27a869294af0d8c1b38a569bc718741a486609bc31b943b6877a9bbf08a413b45a38afe16622d0c5a10a5a168a6eec3810efd1d8604c85a91b991a4634887609b770d2c6dd4ddb9b3a1dd26ecc7871baf36946e54dd586a60e1a6e5c3471b95374e1878d989ba302e40db4dcf83b6077419c4dcd8452095a6e5c4ef0c3a19826e4cdb106f5371e37a86b98ef21ae26e2cdb106f1370e08281c88dc71de43714dc1873e13826dfc4950876114a6dec5b1048d36ee27785b10cc536e614c8db784520d5c19c4db5833613bc0d44db385f218741bc865f1b63369437a4daf860a0be44c14dad86b204ac0da4dab89de19823c5c1a102a607222b3c56707651b2e3b886ca8df31a5437c46db8cde1e2c3b186da8daf1e1436b4da9820200926d3c1a1039536963bc87769b471bcc6d0c7850d81367e3c686c78e8e1b1a6cec7850f05366e04c82569b330d441c34d9786ae094a6cac37d0d7b1e0c3c286f28d27067c05e835b036d0e0634986bc836b067c0da437f87020c4c1bf4d93833613a41a081a88a37067427e8361037d146628d84c70a31) (q (ReplayFast.packedGroup 6 0x31a46818d0f074216447468b43168a101467d818f05c2345431f8d131a2e10a413782c3070a0c4267dccfb0c8e193468a8d131a23163475d4c699d1e3b2c6344d0f9a3234442018d0e9a330fe41fd8d189d1b3a3404646458c8a31ba3a8c3e50ea13b2e04683fb18dd3a3e62185910c8b3bbc32282e118ed38fe1b7838c988730bc6308e3f011a0f2c6214df58aa20244019823f013e37d41d34e3f811a38fc7144e8d87f231b2743c57d0ab217cc2cd4e43894a250a71fc3fb18d1342628884be87cb0f9421a4d039a120fe46814d099a1e0fd468446098c1210a270ace511c7e10ca1d2c449074936f62ac859a9a371ae46c94d07863e06da304cc770c1231d21c5c36d0715340e1ff8d0685df12c424d88da83a313c420b408d85de018c0e8808d19fb022c01c80f28ea300cc70e46098c123b3a177cc2f18c21d441778c439ca21c44366857900ae310a1d4c5530751310e0fa825d18c51d467148ead18d11a1634280c685df074426082ee8d4b15fc2cf42ef98d636f403287471a0507466178751031e0bbc35281d10072346c70a807919fa310a70ac18f0ebe310a68dcc6900ae31ac6378c630ae217bc1dd8d0b8e16311638e8434927b0d540da477186de07123a8c77105de1a943a8893d00f2311467ec58303f61d3c2144c458ea21a941778771188606246348c5318da117c214857d152e3a1c61a844b18e9310e6308c65040a318a3b8cc2f1c521d4435282ef00c624f40e88cfd05c206240ec803902da10a46e88e430baa0b5c1868c53020e01543b88c691886311468c8d1b1d1e342267ecc6518de087c63142ef80ca0bbc3a38cfd031e3a346324cff8536041a67ec0650e8e0bbc765474f8baa1682352cc6b0e9e1a92613c5f70b311d7e03180888e9f1d3c3af84270a0e12f23a7c75f03a200e46358e930e9d1d7e0e880391da5074677981d10ea2063c3af8ed508311d7e03282ef0e9a0bb2352c6a518d20f3463346a580ca1d1c63383e118dd1a16352868483a330bc63581d11de61d7c77c41d19de60744635875f01e638521f2c71d0e010746779875100ca0bbc3a681d1031233f20e8cc5318da01546378c3518ce309c63083e501f600bc1c9809103a233fa3afc75f00ca1d1c6858d0907c2346277ccead0ea203cc49e4c4388be0ee45438a9d0e1a0a443578ebf18851a060488680927b24f477bcc6918da117c6294ef39dd63bca77acc6118ca08346374ef3807e3b547598ef18ac61072777cc6f0ca23192775c03f1da701947754ead80ca1d1a749c55d1d651d565a18b4509c114a629483a68ea31d4476980610eaa1d1c7568e929da701843aa87471d2600fc0068c6b0ebe06140b583731da6369a67fc67f0df91d563aa875180c23a4c00687508eab33fc6358e93001a00fc3aa8ead830a01fc70ac93d1c8a24fc49d849118d933fe749800d00c21d442408183030a33f670a8cfe8eab01846858ead0e9a1d440c1818519fa1d5468c4ead9d5a34441f08d069a170fa41ef8d0a9dd31bcc1bd4e939d2601847744eed8b0e0f22775c3c90a5a3aca21cc5710bde0eec71f84389dd3022c0c18c649d9731bc636864518ed340e63783e918d933fe67e8d030c8a33fa756c3d7079a342a749c06118d6022c745817f1c2a1d1c2148dbd0afa3a4c2ce85f718f13a4e61a8c6d05e615742ad8c6705a231d422482b314e53a36637864718ed3856636865118dd374626b84269b7b31b41ea8c68814302840124ceb8ce2023a3c2c3730ef314246d3477389e606ca3a7c74f1a1e0f5c68c477187360294012476d8bee16823b2c50708551d8e2c481fa8ebf1d7c68783cd1a111d7e1ef83d51a0d1d561068cea8ea71aa4004475182d60dcc2878da68e9f0fa41ea8d108e9b163c1e447478b020f223a2c1731d5904ee274813a8e7b0684765473b869a36f22dac5e10b691ce61ca8e8c8e6f13fc70a41a9833606a20e0c19d03811bee27a8dd08357066c0d541ad833606b21d1c39307450e961c983a487570e4c1d541c3833a070a0dfc19d037d06f60ce81bc83eb07440fa43bd872a0ef21f2c3e51d251b2637d86c88d7f1bec35f46ed8e8e1bb2378c7470e891ad63a386b48dbf1bc436f468b8de21a2a34dc6f10d351a2639e86888e1f1cf438747138ec61c4a2bdc76d0af51b963b686e48dd71de437546dd8ef21b7238ac7850e291a1e3af86868dc31d94370471d8eca1c7234fc7730d3d0a5e3b882968cff1dc433f457b8eaa15ea295c7530a551cd63a8852a8e671d3c295471f8e9a14aa266c73b09991c5e39b84cc8e2b1ccc26646ed8e721332375c735099910f638f843c881b1c5c20646e18e2a103218cc6ed06311b763758318852f1b7414b46df8dc20a5a343c6df052d002634380088d0b1a14004467f8cfe0022344c68900111a2e34580089c6b158471a4ee78a7e1712753c0571d4d3b962798e589d0b01bc74242d5831e0b52177c39d05dd39be0eb8e6e9c8707647214e49873e3922728c05d1ca137561b68dd4820f068c083460f8cb2183a0fdc1d903f506c60cf81b08367067c0d941b9833e06e20f7c1d703dd07b60eb81ec83d3075c0f441eb83ae07aa1e4c39d079111161cf844483cf075c0f341c78342071a0e6c1a1039907160d081c49b570d3c6d544818b161202771c32d064e0ba2770c0250a7607ea76fc14b0049) (ReplayFast.packedGroup 6 0x10925bbc20316791fa60d181a516ee406c575844902e61fb43f48024a037068c0cf81328d3b1a7439c501983c6094280bc051009e2d4c16f8afaa02b088c10d8b731dfa2cf2755c1a3034a3aaa806d00d0b35404e26d90118afa1604212500f83460ca419781a102d6061c174500d8bf22e323abc091013d1c163ab8705074d402e0bb816f16820b7c57b4ae580922b925b4c4fd1fc52b7e2c181fa95b72b6c130825d16d12b6e26d84d509be2b6c12f8adea0130e742135007834606940f581d70a660092802c36106f5400e7ff8401200340040fe82131559400659d820715513ffe7ff821504122cea7ffcb4703fa2d927fec4d5083921460d181a510a2213c0124ffb828606f2689c58f00e2344a2dbc5b70b7a15227fcc1db03b209d27fbc4e91e8d3fd60af816500493fce27d819b09d21baa7f8c22f04f53fbe1cd84169fdb0dcc286816707213fae1b981530389071e2868155038d3fa6286815507213f9e1b9816303893f9605c81b89fc70704360c6c10a293f866ce8da106d23ee40e085c7018210b27efc50b08593f7606983c708513f6e23a84269fb310ec24b84529faf133c7d34de1863e3f5213ecde1057509e613e832704f13ed61ac8fb49fab03642ea827a9ec718bc1744f398cda3ce417c8f629fa71be42664fd18c6a1dba7e7c72d1f9b369479f4fcb89e636b27e4cf2d15091a4630e834d0b62197c3bd877d0dca1b543484fc7816606ca7e2c4e71bc50ae631182b89f8711040834fc1878e109a7dfc4810e9a0ba27decfa50ef53eee2e48fb986d2140c33742b78dca0ada7dbc34503c20bf415d4fb5825606c27d9c56503d517c627785b10be2198a7b0c1091ec13ec61b68dd29e27089c7894faf894a26527d6c6350ed636aa701c0c11c051b5e37486d1048907a62b281e88d230a340f08245062f0c5c15b45f1844e1dd43be86d70daa1a441338245040617c27d5c4e5094a144a7d4c0b31bd1091e1138283048d3e9e2ea80d908551dbe21d849508d51a5634a876e9f4b1c9422945bf8c5236322dcc5bf0b7215227d1c07f01ed3dce27f8f729f4318d47cfc3630cd9191e1b586469f3b1e0479f4f9b86b602c40d88123025201e472b8f6a8f0710ec24a863508a61e0c3364f2d8a020da431a8f2d1e7d3e6627885209f2302b47c84f9785ea0a441bc4f958e1a0bb27c9c5c90cdd3e4605180249f1f033404b4f8d85320b3a7c5c6750a493de63178f789f1310647c3c5631d653e166e286609f07188c7b44f8186f23dfe6d886629efb02d407b4f6986923da27b8c35b1ee13dee6ce866e9ef3056c2434f77840234927bac1f701a209d2394c6bf0e513dce31a866c9ee313cc7944f6f894a27827b5c0b11ed53db63ba8de29ed706c412b8251025215940f64f6985721b943bd86609ecf0d3c27785a90cc53d961a98f329ec7187c32a4f618c220b3a7afc4d11c313d7625b8e189eb701a40124f598c3618745394f579b56186c4ca4f5389e63d4a7aac4eb1bc53d4e3388e7a9ea314243c549ff86ce0da44ff4f4f86d219b47a6cd9f03813d2e6ce866c9e9304746284f47822606a27a2cda51bc53d0e19682529e8313ac30d86609e7f186c6d54f3d9bb6198279dc6551e731a3c3c44f378dda1e3279ac725089d3cce1b6838c9e630db413d4f2f89e624f20d6c11d03593cb66ed866c8e631cc43c64f2b8ef61a3c32b4f29816206da793c36b1e4b0c246cc41c386d2070c3368f23827a3c8631782ea9e3f157c0f44f1d89e6379a78dc1e903ce14b400581fa9e3313cc0db4f17807a07aa756c3fb1d5936a60338da89e2b1c543908454875311341d4470d80d21c3274cc0411d3204e46e780a09e271ba436882469e23010c0f54eff808e3bfa787c50d1b4d3c362af8e329d33010474c4d138ad6012c6894f0b9b7207ea164c0470ad20b240f64f0986d6374a783c47b07e21d32782c56b00963aca23ac47508de1382781c04b1a293c0602485669dff157c77ec2c503d93bee2ab83a69df30a641754ef78aba0ff42cf4ef38b020fde1fb859e8e0f163c0fd469d8e0e01da125c2bf049519fe33f869d013d3bbe201803d1d153b4e2b481ec9d9f0a641b882ea9d97133c2434ebb86ae3732754c55f07f63a9e2c0859e9d2b02d420d4e8f829e041a746c0610306022a732c03d00c6345268cc55f03d5345e2ae848a8497092c0f34c278afa309a68ac5830abe344e0fd81ed1b7207aa688c56b03d9343e2b581ea9a1301840c180869a0700f40f34cfb8a1610aa639c50b090531b603283fb0111314e2878390988700fc2008088986b0bcc1764c2f82560d643b1c4f503690e9601a83a48ebb397c20c425982020964732470d84e21d8a323c30d070d02360468c2e87130dac1c44645806614a2304c5150dd61d02294c4350e361c6437f8e2b0a5110e614c82ca858716340fd423184621522160c27b065a08bc012810709ae10aa046cc4300c602341e58c6b05860ed402b860905c22c145838c770aee0eec385870d0eba1abc21c84030b060b7c63681fb1dee314c320825b1d7e31d463c8c350ab60624160859b04de318c2fc8c731d5231c221cc057079631bc3228c6d031e318c68484388c130b0c1da8c43011a3194323840318da193c32486088c8f319463786470c9a31dc6888c7498d33a547534b45876a10a2161cc43011a))) (q (ReplayFast.packedGroup 6 0x16c39c4b7f86de1de25bcc3431b651bee0cf86fa839b143c0e641ef8aca07ba5a5c39d16952dde0258d0e8e9b01c43a64b73809639ba5b0c3691b4236745b04b6586de3fa25b0c50316ae06fc317813d090d0c5e18b824296bb13a41a384b10a2a37bc7fb4b598a061dd43c08da11b3a1be40e08fb904c237fa5abc3690cd92d4e1a784ef0d7236940d48f611b552d462758115069e06a20e6c37501ce07325a7c4fb0a292d1e7788418968302c47da4b3d89f213a428a4b3b82ce1cf2588c3270636094a3a9c091005e1d4a584c501028606fa57fc50915fb19c42914afb8a1e2be606b8da695ef1454704866c95eb054c1b982e695d709dc13d80951eb52b9e1ab8f4305992b661a18f4095ab13bc0d5424f849e10aa569c0491f0d2b4627a81b695973c1420d4abf894a2a12127cd4f00d610920f7c043049e07ba207c40f09c12ae61b983909563159412681ea89b7068c0d284da955b01bc240847b201d1a6e58a8b25079e2c6a2d3cab9174e0f445cf432f865e0ca417345718bf238d226fc4df11a6045447344df823a045c46544db83ae010c012442d9bf2198a04fcb2b0053027c5688ad5155a08140288071013e2b44556820500a22b540348ad109b610b42d3809f065e137c56a8ab105be00a41108213168e159410280510032002c72581ed058e0b843074029813e2ac456c8afb16f22e0c80b821b0ae22cf41dd8565040a1c440288ad30d36002c0148077202a05bc5754ab19562088c1108b7295632e5c5c1409f89b6404404f820500a2002c68c85590b82166a102c0430409027e04f8aa90b062ac434f8aca9563027c5548ab10b062d4434fc5590d3d2ac62c1855904264032554d00116a62cf41008ab0800f001c0a447e995521fa455f4ad7808203ba568c09f154d2ab6582821b164d2aa65548b6504022d1a554c20f04362cea3f4caad04062aa20efc1df17611d560ad81948c8b05fc04342058aca093c0f5409f840a2c24031809f161a01443aa8644840b027c58882051619027e04f818f0fd20b8470f818f09b6060c26f82e1090e3ab457e47e9813e060c0c784db09be1fa456b855907f640cc75647e996822b5a04fc4db013e1fa402f806300ca018457c8afb04122b423f4c09f03460684028803901161d545738af502d60b8c3f44ae796ae0b7c57b8afb042a2bfa3aac24f0ea92b4657f8e870859077e0ef8ba88fd3136c26f83fb0806120a04fc09f001600e402847a583460694568409f96ba1e945a7813d09b6137c045808700a203ac04f8b5707f6100c242901b15ce02340fe87e916fd027e0d184db034a076404f47a5969e2d7404587a503b22d625aec4db1c492d5e7ff8b5696b310048018b5797062ddc5a94b4f89b615940f5824f1c4a0142573c4df09b604f42428b6116b22d5c573845f089205cc4cc4b4b834606940ec807100492d0e1f98c2695df067c26a81a5017e011420b4ae58a06070256ec4ef069e198a56dcda306f52b665c183dd16f11c1e038870695af2c34593820916112b5656a8b5304422d9256ac207041e2e0a3a9c75302412b46299853500492ae61eb83e11739027e804802480a3014404f84d503b22ae2566c39d08491d5601e90068d3f17e42cd4645960a0844588409f80a22c347fe9023013e40747ff855920260fec2cf409f8d3e2c348118645013e136c26a84df08461d5410a8ba88d3f408c5868ffd0d3e2b6c5668ad1042a2b7412e8b6495a32cec12e8ad8959b136c2f98e271d3e109a34fcb0d0d3e0ca419982750c8a0c8481182511ffa136c566884f04762d0c713842b20623ffa566c05109aa2ae620c87a5834606941cd803f00491a7e3228051034613540d28ad7073a1a7c012803f08311a7e194833304ea2c345688acd04ba03cc3d24645876a408c586901d013e3ffa0efc3cd1741027e7fe80510ab2404c2f98e471c4d01460288ab9206a2c3426d8425084e081c3868b5c80a3068c26a81a500a2077c8108aa8800b0f3401984350c8a1c6c002869f013d077e81a84db084a0c8419981df04a22c347fe9025206e2b3e2ac85a70be61712028cffd161a409481a90370ab201441e583d9159e2eb42f98e20959f136c7344051961a3ff48129035206e15640d181a500a22b5c029820704262b445678ae1205a40bc56a85db0a5101460288213161901460288029161a40d419981a30642136c26a84df034a408c128875500a60874800902715de076416f82e10e222bdc2468b4f0d36119403b8861201600945728e269683136c57ece870849014658690350476014434b8e2b15fa408c577c4db09aa137c3aa8b4100a62bbc16f82e115ee1ce45a74afd843a2c32577ce5116750146586903515de014c028804f16b22bf416f821d17212bbe586823b0052409481a903700ee081c10e8b4b16b22d0c5c882df1dfe2bf40b78aee96972c34146823b204a40dc7fe81a3034a10d438c8e2b077615d47138ae11d0e2d2a81bcabf034613540d2821320422d1a81ad025164e135475184189e9f140c7a74c458bce3112819c6a5090d40c62f98e9e972f08745cb502f805200b456a502d8b06166a815c32106520e1a814d0292056242c1418938a0570a041448914a053241c491828f1231409e109821d168140965868221154d408e0d184d5034a40865708418a03f0b1c314501d89b6) (q (ReplayFast.packedGroup 6 0x1a4448950d9929a24842e482870b2a357c6ac852f9c6615f42974f29869e1ae46d28ad51e52026486c4af98a1e0dbc57c50eb9bb6198a874c3031a7d439e3148d6121ab187486a50e5816e04a40d841ad868e13b40d650b3833606744d841b389ea04a40d94e218a1a38827a1c35b1e8534a61078d28988304d48598c40a1c70dbc62950b3a18a42cc4ae50c58226431232fc30d19550ac61498f22846f0d1411b82b1054e197a870c1e118c506ce05c81b2a1bf10fc2704ce781c6339c012460d8b16183286ec61d0c5233927ecc1171fb1436e0608428a0bb0da482e8f729c7f0d5471f50af868e42ba86cc5a904a9435e5a88a7aa1ab186c53d50a586da0d4c85250d3899e10aa868c3711bbd41e61b19078a19f343c33750cd9b4236747014f698c4613ac08b8f68a19719cc7b250c9867a4302863c3bf081542c61a090b0a18b045c4f44ddda13637747aa4d0f869e1e1c3c782b31a1d430e14f82ea9b6b1dd435b83471b6a0abc6d5509389de424a854d0a90de543061b190aca17f1bcc85ecd9d1ee50c6611c86e8856f0adc18c50bb88be06fa85cc5810a9142de18e82eaa16b36745a150b3822604744cd50a786e2429a858c363215f375c37a90ad85f20dea159c34f05651bbe0a98eb08d17043408c868a8cd3171c31786688cbf1bbc3c0865ea15707dc13a50a99b422b92853cda11b3a3c8c1968e02a14b08a43b087870d86380a851c6bf0f02378a850cdcb1bb63dca84fc5df0cc542762d4841aa127424c6e542b38d7236946da82b31b550ae608e82b8a1370d1c276811d03513e0e277811d1f051d861a784ef0d7236943b04e0386d2380a3b0cad50ec2198a84cc6b90351425e0258d10a12b156c31350938efe0e045cf4ed380863b4a848c04300820b2a82dd05b0de5423e19f8244a11b007c00880bea117140c1b481be95cb0da45724f1186b23c422b4c569007a0b2a788c12b1e223ed2844d089096612ac54c5089933612a44cb44c98b2a13247a050878cee32aa842c3511ca9420e2ea842a899312ac30d8f2a88d713242355081845e02a404b507f8abe156c168507d877e405e2859016a0f7171c0608278a0f33ff43375077845e025a83ac1db03b209da7f8cec51fe139c6738865e9e9b3ee41b485031e9915a6165856903d514de29b85c4a0e7171c7dc416382c605740124ff184f23fc40fb8024853b196414e4bcd97b62f3c1018bcc954312ac5504efb89ea0d6477d50719326128454847318e62119a837c44109c141b619f837c9e2315a478882caa0d73c9c33b50698eea198a833c0c10b8e33ea791c50306d236846ce8f228ad30b2c2b482cea0cb18bc24650638dbe14aa830c2390db9417e1a68f40a0bb1e343638b08a0b736745ab505986c60df282bc0451cd941566d8837ca0a736c46d5505186de369a827c1151f394136287842a9b330dbc6cc504b8a1e1e2a823c3810f193dde1b78dd29a4b08646924dc79b8e0dea67ac4ed208d339e0a8873c97c72f8c67a8f7717f52f8e5f1820f0436339a824c4ed0682411e08a81a8a08b0c0c183899297db2ffc694820119f12f8e5f1820317d9410e0538096a083038c39e503f8c6a3d3a81ec34f1b693f961b485031fca3ee2611cc23042a2faa81dc5d50ce5408e1b4902297eb2fd45ff820918453d6e1a78f5aa0730a641734c3186ae04bc05b81b084cb31ec6188265193540de01c8086956b088c55a821f1581088e5598b7504462e1281ac3bf2067142c2124f9d869e36d435f8f9ca063112c3a9502f86ce3dca813c153204e2bd2806c50f072240346d3502785d616340fd80690389408e11482751bbe03042e3902315c92b9e0f28ae6a04b018c16150239b3e3ee2810c44b0cc138061ba8e00a03b02f480dc4f50839405e6e88484a02b0d0c33050138cee2ce2700c5d51c01400e2e39002a02319ec655500f8a161d323aac30b0ea940360a580e2a017170412a5009877e101a803c595192d400e060842aa00319dc6504fff80be019c0c94ffd9a1e1e3a7fdc3bf08510f0e0ac83c309113f966cf81be9e472d5c79181be9f27143c2ea8f929f371bd41be4f9381ce10aa577c1dd15dd380e7dc8e0315c93d866ee8ad49eb7369435c84ef15aa198c04c85a91d753d1e33c8ca0845b196c11683389dbf054476f4df9868637e41be4f43817a06c2735c32d059d038e0718e6a9e5313bc3314f079b4a198a762c0e51d8936de0d1829b1b6d3bc6277834f1de206a2070c4b9032d036e07080da9df704bc7f24ef19bba36aa74fc625059939be03681fa9cd3049c09780249c8f18941684e359b8e0df2713c153039938962b486249c433fd41c840db81b6009270fc61b19c91ad635a86f695df0a6c01244d589aa2bbc20e42319b9e08c419c4df98dea369456c429d853a0ce26d9c39b073a10126a7c62519c9346659b8db8857b0af419c4d0f8df20dea613c36103812ec61ad80bd04ad2eb61148d968c2b185475245d18ba2174c2a44ba986b206d25d3cb411f352d0e1b38f928b4f15745a141df8b4e077a5d0c5011ff51a4617e8690973f0d1c7a3403180623bea21ec39908790a5e0ea82968dbf075436f468783aa1a1a370c3970dc110361cb840c96af140c5ab4ad5869e2b525cec4f108392e5e01b8efa875300d41d44b9186b63ca2125c04304952e0e0378f068e73) (ReplayFast.packedGroup 6 0x10045944053a306014c11182bd2302460c8bc8bab0b062dec1038b5a857b088c02982bd04422dea15ed183212e088c0eb856b227a164415e4223a306425c11182c700a62adc563917d157a2b02111c053230615ac1cd865b066e136419584d30662075c1118ab7227a1832111c0532306088c8c08b7b043a2e4a111c5910445014e1da865b23060e6c32c856b1c96460c8bc805307762acc55d85e7158215f456243bb80a61c2c2f785e70782460c1dd91788e17014c8c38b550bb62e3c70a85898a2219ca029d18700a62d546858e5080a7460c8bc8589155e014c1ddc57d2319014e029918322f215b48c3820716d60eec622870a955f0ed48c48ac08b1316245578ab28b1316448c182bd212d01ce8c191790ad613640eb807322f6443c5608ab322fe10942c48aaea2ff2acc560913d155f0824557510fa3062ddc2d483350646095c8bf910f230645e484b804b0736136419884dd03ae109c2eb805f01d60254074808715c2443476f8106a2ff460c5bb85a9066a0c8c12b9137221f460c5bb83f5016a443a8bdd18322f22e1e8be918887832e1c1038b6a80e745ec039918322f20f048c09189081646121e0d1850b2245ec039918322f20f04205517ba2fe460c8bc9097230a0ff48bd8589057945fe8c1917922f616248c283fd22fd46361038b66857b01cc19a83370656088c11082bca2f7460c8c283f1226d3a2e03283f91dae022c745818f05d52b260c7808a957b18fc3258ac922f62af2322c0610c89462e1048b0aa31315f489b4efd8bee44da725ce4b226d2e6e325865117352dc622e8b70808f011c77e518787964616782918389a61064102841697472e8c1e68bb2a30345f40eb856b227a45fe5b3820717091b3636681f4a2fb075c2af90b8a27b196c32c839d2279389632c8e24a2f719648bd4abb8bde2aea8bdc58b08f218f285cc65b0cb20e7485c464d8c9a2ed28bcc65b0cb2075c1cd856b0a91183630682e8a2ef0d540d84001879a15441dd8001074d31865e6821b041e318256bc03b15ad45ae1b184e722d545d62e48e0ca2e71ae46d286f11da704ec6d54eb78a120dbc1c84705858e3b4a2dac06100763ada019c0330e0a16d271ace351b2545c603181fa9c430dbc710516f8e82427635c8da515aa2b7404c909ca15342a41bf516d851e41b28b5c343169e447c3a087491b4a1be48b4d0150c860dea8b3c76b202945961a98646a2c70d0c14785b11efe41b28b0cfb91c1214628afc3691ee5457619e90aca2b713e424d85149f7b3d543118fbca2b30d9c88f46ef861a1bba8abc55b20593fde1a38ff69ff3037c83b4fe18666027c2d4832104ad0b067fc82c08387140c0e14aeba0ea2baa18bc345062d3f6e2858fda9f7f140c7f0478389fe1e0a7b5c35b1ed514a61e68528986b04f461a425980ce09623a2c3930e8910b6273842c80df01bc7df4f3986c63ce2577c3591cd22bbc1695155a2aa2a14253898ca2ab12bc251898ea2970d048a551538e822d3a888c34b22221b0a573c55b15cd2d661af8b589c1713ec70585149e030b3478082caa2a30d34330514f869606aa823d0471b25453618d82ea89331264454849111453c1e1a18f068933126425188b69dc30764770514b9b8e06aa14dc125053545262738514a28f186c40a514589fa145439f8d9d1f71450e331877f0de22d3a584c3611611366e5a98ad5065a366a717c3611c5d2bde27e836915ed130e1f884c2a283142c242513f80de0f2289ec58f0a9144ee27d8f9ea2730c9418d82cca26313ec1b18e1297c7075c89842bd97c60af45c28ab3041e2d5255ac3631c19088e55a8222a26f1364212513597a2325c1078c7a9733397c7f74ab5956a08741108b98a2670d040d5513183b6094a897c6b90dea44b61b1837aa0b30d0c82c429b88820a6a895c33f06c60a041be512982b640e2893c55b0abe0b32892d125131e12745455125894e12444c851239bda1982890c49b094a288288fc4fb15ed447627484e511d9446e2888676a23313d420b51178a2241aa88ac36916d13c5e1a190049d1f02bc01246c18aca3c5a14dc29b1d1d06f627e86c1037923d647a828b11f5444e49882851235444635c81aa9edf12b47b742bf89620afa887c065007a02224ccc4fd0d8206fa15fc49b13310af615f82bca21b04b409280e2a217126c2528a8aa2130f2429c8444a20f0a6c0928106a20b055425c8484a207019c0349038a20307fc63150d989ce405285ad0d921693216130825d190943fe3788516a1fb1294256893aa16b42d448c50fb83ae3a7e0ee8e9ea03b170480e50f9896212944b350558686415480a4ad181662b4274fc5470a6a3a7a87bcad90686372287ac4a511fd43c625890f0957f12b455f50f3894a243a878c4a5131d3f8e27e83611fc526662528998a1df1bc428c50d9850a0a2c48350d7869a28ba85ac27f1215380e6ce8da104520dc47014f0d81ae071a6afc015001604e2368c0d71fd5091e368824698830dcc57d446b88d6378a32fc65f06aa310232fd0d915f2197c50689d3216a2624541850321ae429452a85c9050e2d0c2ca8d5f0f0e35647868f28a1af2a0c51d8dbb0efe0e0486b45f18b920d2c2f8465f8cbe0bcc04750ed96ee07a473a841aa16b0c340474c4186d60e3232fc65f18811b4685a86d0a1b3253486c8f65125a)))) (q (q (ReplayFast.packedGroup 6 0x12ec3df87b90b321ecc31a843b03be164c2338ba31b812c0e28a84e50f711cde65e839d0736036476a84270832142c28380b30f8a123c39b836909ce382a3f9ccbd091e0e741cd87f301b23b5421384190a16141c05987c50e6e0da45818e0b09d21f3a39bc7fd108e1cdc7048b3c96070da482e8e0b09d2206a3f9c79f1f721e34363879f073a1fcc28584271603030457247f38f2a1e7c29d80230032151431e87bf02d618d40a18b0118be2c0c3f986728fef21343fb905d118d1c4604280f48d9b1b343884cd1869608fc0d5433580a60cd41918252998b0e6c27a80bd083132f61ce850f01ce109a27bc4f70a8214cc1cd86931947171488c48c189ca230227bc3bb080a13da64bc5410a660e6c84685c5083531ce1aa8386880b14ec299839d0736166c2024c5786863842622cb091b46401261dc3c10f9d20ce42388431066124421d8fbc8f971f2c21787b2976f0e6c2f99118976b0be430e862f22cd2ece707837a975f12f41dd4bab897e335a3f6c4b1094a1fb25cdc3c10ff92e567a28740972743bc3bf4b879a4235840fe8d309703067c27a8dc096f7056c2444b7589da187c6df4821a25e06a2229d09b0e52114a3e2c7c5078220845b8c39b09ea02cc20c4b6b9b6240125b1c4f5016606e2590c36316410e261848388958b0d445624b5b89ea3f1a5a5c207193d2cbe1e98bda965b186c5764b21867a42fc8604b1d8c6a2c6e6ec8b56962f33dc676820717d12c56187808e96170d543234aed86863e12574c3491b8a3d52566c50d22092b1e0428198956f186c55b4ac585320c241674abd85320c241b582e695770d9c7054ab78c3a2202169c2d3031a0b32557c363223d2a7e5f08201191522ee3178488911f1dd47aa470b8e821a6e6d28f5489ef0f0440744d986de3c3a1eac4cf03690f3e1ce839f18e50cc629985450c490af627883c107aa0af426c83cf0a66008c0088545073638643f984bb06620c8c8c186250cea2cbc8a381b5026e0c2416643cf879e203c27985410a760e741cd839f0a0e13848c18b07226e109c2ec8271161607f458744d996720f542998545073e1894672914709e619a215ec3c10a66151415e84d909e6451c6a744d99cf60af615e83c107aa19c426c869b09ed13661e083d5057a1fcc1ce839b080a17dc26c460d89e23fba27bc7f3079e0e741cf880f111e13cc772836309c220f427b85051f7222a4306878d0c6a1b1c66a90bb19811a6e2e384d98a0e2b3215ec39d073613648c18b39160e10942fb82bc8cd3141c27043d5833e14cc2a291470c4a2cb21e7c39d07360f5433483cf0d362c6c1e6870a8cd30e7458e83d1153e2ca21e7c3cf073e0eec28e851f09c10eee1ce8a9f07750f3e1ea839d198622ec1e7870b19ad0f56334839d07362c5c65c8cad162a0f543f98cb087830e6c4628caf0782231454f8aaf07a2331a557c8c5073a32ea54fc3cb0a7614cc2cf48c587820f2c29d85330b3e0e741cd88c5195a0f5c65948c5879a0f8465f48bb873a0e6c65c83cd198522be0e981d50db91c2e58f8b210fe6333a334c39b195d183629d85450c790f061e0860d0c7e19a41cd870b11762c5c65c8b150fe7147c28e8dc08d3b0e74287869c8e1714cc2a286250e151d6e35d872508a11c2e1cd861b19691a7606b84268c7f19a4277863f0e821a7231fc39b213918361e0866909de0e6c31f860d117645bc34ec48f169d18fe1e0863f0e821da43068669091e13bc827869d09722d3c3f9469d8c3619a424784ef073a0e6c5a7869d118a10242c886350ca519a6306839b073a19a420388bb0d3b413c3e280850fe51836278860c8cd30e6c27d916f0cd213bc28a84a5093622da334c4ef0a2a19a43dc839b073a101c04284b10fd919a6334834f0d72369476946698f0e0e7c73f8669206918fe35c8da5207a11346d543c18c7e14cc2a2839b1146189430d8f9d0782334a326c61102123bc231fc48f0c7e183427884fb115d18fe277839b0c1a13c4457916f0a2918361cd8fef083216a404c858d9ec22b721d5c44d07550b6e16d8ed089bb018c3ad448b809e1a7222ec3551e6511261a685b109ce198a1ddc3bb19a233141eb8cbc888f111c62b84611981111e22f845d18b10f6e1e08c3b088e30f21e0c44b089232d21ddc3bb198e0f6c65d43bb87d20f5465f42c7858e325c10c8c8c858f08541088ca2857b2ca410a8b0e844716542cb8a9e841b012c0298b4b1a25014e1068053175e460c8bc9097057a2e541638bb50c96190411142bd8c921944111cbb70afe2eca106c22300a608345d94223a3060ff4782420d841a014c5ca8e250c990836029918322f2425c163820d0b1a38f48c19179041a160c111420d80a6460c8bc820d170e2eca106c20d00a6460c5db9097058e18fc5da422380a62eca106d18322f215fc0298b7d16be08245d94073869e372456e405380a6460c2b5839b0cb619642458e4b230615ac029848b226e460c2b580531c6e088c0398b8104122d8a039d1830ad6088c03983c10c1a0b240238b9a80e713648c1856b00a6122c71b84dd22f21614241822300e62ddc1cd865903ae0eec1c7820d0ba20af21e0d1830ad6088c32c844b0c4a0f02106cb75041a2d52306caed04122ba21e0cb8b04122dba1ddc64b177a2e2c2e082bd8bde2a8c1048b7116b5088e0299183230a) (q (ReplayFast.packedGroup 6 0xe421ddc41d15a610621cfc01106e208a414c8db91b6e06947f09091004a440c855404b80962ddc75d8d10815700440528e8e8143004405580a0873b449483843318022136c02842bd801a3a0a0efd13503be2f6c1038c8083bf08841048bce82d70bd4145837e80230af43e281df0022123c1dd84a5114500460b583c1002105ae317873906620e741cf816a80231ce40088363057a1f143158331073a0e7c42184e5223e18bc0b5c15b02d51d761858ece8e73077c15e862b0e722ebc41e47398e720f061e08f4e8e7318d415e81df175e22a2377c2f3214d077e0ef839d085203043ae903f0eba077c81a801106c60af43e286ef0e721dc624d911e8ebb0e740ef8429018240d4008862b108e0c0c85482850f7e03644364739857a1f14272862b10851cde27d8fa08ddf18ac31a88468d3b0cf47cb46658c6a3ce2306c0d51fd5004600888950c5620e41b482bd0f8a139400881df073a12945b4911f018218d4306462ba0960cc2306cfdf1131166630d84eb0f050cc634e87ed066200448b585110cee387c44a455186c613ec2738c568a8b346c3a0453b867a0bdc1bd45339fc639cc1308e0a89330d04896426581820992139c36b04e510561848e04880b13ec5a143cf86ce45d2169c36d1bbd0046169916500210f0606081df073a10a2132cc8504c90e6e058825085a70af43e284e7057a1f14169839b0efe1bc43ca84fb0aa10e6e1698f271bc61ea2169c01103be0e7416980b11cbe379a169c2bd0f8a139c3f6860d057a1f140ef839d06d2436c5b44279869633d2139c3091df105ae285848c80472a7c63c401f9dea007c108821503fa34aa00fc73703fe349200cc0d904f10046299839d0046006400885450736007c1e7816b07823ea40428407091e18940f580f501820b4c20282731dc21bba169c3510b320b4a202c2bd0f8a139c011801102720c340c8813d08290f060b583cf0a7614cc1ce839b0782325c27a8355036a10140c5859b08110f060ef839b073a0f04846875c87830f3c0b582bd0f8a0f041cd84f506aa44646d681b50212077c1ce8ab70932220481a8ec909ce221c41983690f05126655b85a903be0d1424c84e70cca40d43bf88b70de2456a24ccab70a661514315839d073612946728cd30bf2062c20443c182d60f3c15e87c503be139c1e0880109ea0d546d6885f036a21547aa81090c461dec3928dbf206a21820b5c16b0f460af43e2816b1f52200427487d5079e077c1ce90351d9210a4430882b0182127488a427386de077c06a827b0ee209e418f82df070d05ae0ef839d07361d7413983cf03be0e7401180190022007c214849901d603640b58bd91926081c7708c7e8933077c1ce8e5f0736105c2d484291d920f3c13982bd0f8a0064008801f017e03a41aa836d09321fcc24784bd89ce0d348a1449983be0e7476483cf206a1fda0b5c39d03be10a4060903500460064764816b1cbe0e6c20b809907960af43e28fa901d610d420487191c56126425e88c7109a209c5d084e9222112f61e5839d0bf22e6c62d8cc30e723d3a24cc8c50f9d09ce1398c3b04e62dc43ca4273879e077c1ce827316e240d476487bf20ba1e7a139c5db04e60f3c64b809903be0e741cd84bd0932101a25ec2bd0f8a077c1ce848f206a3b2421480c1097a13a440d905d0ff912f623f914f222a1ff223fc6b922a509ce1cd827308350f3e0ef839d079e2e6220ac1bd17350f3e23f85a9057a0f3c04f83bb100a10546e0850b097920561b5880fa16e191a24cc0eb085111fe0ef839d07361d721e7c2bd0f8a20141cd885b09f6139c1a683c1101e44645c085a90cc61dfc37884e7073a0e7c28a848f09320f3c23f91408aa312c428a40338aa200ca402c1df073a44da3f9cdb30bf20e323e5c0b508311ee6275843b022e3ef23d9cce919e2081c5f247379a46080c69b41df83be1a7615e87c48c1b1a745cd4599864a374a1c4c3510711077e2cc81df073618345db84f5223210642fa8d511b0a08541028c6a8c1b0f0427d85990b8e139c706851706261cdc3a045998736166420b91190c191cde6d291470cc118fe0608f4c8c1b138c0ef85c70782205425285d5157620122ccc599118a077c2e085a90b8e18345b8863f0f0e36942738663069a1e8a31fc4fb03be171c7dc866f06ce1754416460d90021ff4273834d0bb343ac7dc459983be16a42e088c50b3217d471f860d09ce1764331460d83be16a42e088c50b3217d471f87751b3a077c2e384fb0cde0d8c1b385d510d517661a1834d10b116660ef85c7100213ec273834d0baa198c402877506ce3dea2a0c09901e513de1b0916c84e7150429985c483bf171c2a0853b073a176465e81df04e613dc662863f0f8a141c278860d084e16a41388599013e370231fc827109a0da42748e0c89ef09cc29d85410bb232f40ef884d09ee123c2e3839d0c7e109c28391610f8909ce2a0853b073a09cc31f84270a0e1f140ef85d9197a21341b484f7091e171c4608e0a8c7f14ec2a085d90a660e6c06c8ca3192d09ce29d85410bb232f40ef884d0c7e09cc13890228c7f3314413839d07363b5421384190a0e02d43e2863f0f9516660298b5f16fa07f463541df8a7615042ec84f70b8e32f4247853b0a660e741cd87f30e6e1e7c7dc85030f121e346f586f116061f1428384f1096e) (ReplayFast.packedGroup 6 0x75c0998e468ff30d5c87d47cd82a60d8c17988608c7b13b441042cd8c7a0b340a9830b05e621f41a087cd161a0d741b08fe9107d1f361a08b0d1bba0d741b08fe9105d0b36166864d82a60d8c326830309de0d040eb837b161a01cc8a586f5047e3ca461b464d86c613bc43e9054859b18f40ec90fb063644a20eec35703b90b2e43586f483bb07740eb82cd0c9a0b2a31ec15306c6151c29e863d03b207743e682f305f20bb4174813d06360dcc87d882f110a3dcc6cf908a8f9b0d8c3e690f711651f361b18ab68beb13c472c415386c6054c3e6830510a509763798da11b3a2c120a9c53503b2076c2a381d702a6205c0ad881d0ff20d8412e8627100e0be430e881115da0a2c142829110ca2c5c3ff88030f2e208c1b8827504ee03ac2fa825484bb0764185825d20712bd6273834305f22dac6f1481d82a63fb440b415383b2077459f87f915ea3d440a9837306162074178880709ce126c5da481189d6204259fcb3f05e60d844294b4d9bda456a59fc459187604f4280836106862cfc40382f915b52cfe29a854703ae204431284eb08762b6430d849505a21dec0848fa4961b414c1bd4b0595ca41ec7dc4ae389fa13a41bd914b0de602646d081c1018203c2554c4fd09624522429d0f7102121460ec81db06ea31ba3cac4fb0cdd171625388948a87139c82a401786d6005a12ec31b21f508f62739150802f14d42a3801706463c9c313825d071a21f42a181d7169a2e2c11e8bbd0b8a08545dd425d83ae3c9c29a8547002e189c61b8b4d171607640fe8b6e803b07640eb801d170a2cfc1018b54803b07640eb918b0f2a2d2200bc5350a8e005c1a8862710fa317a00bc0171852076c0ee833903ae2c1411e8b0c802f3c9c4298aa90a6a076400781db002e151c0ee8b870672014400e862701d609d44288c3717122db412e8ae2970f14d42a383850c4e30dc432c1d903ae2e1a429c53d0a6a0e1c4328beb10a6166a431c66f0bbe145a429c35110a60d543ff886317d707640eb801e90c707640ed81dd011e33ac2fb88631b9609dc3ba84fb109e36741b38bea90cb0e1c1a881d903b6151c0eb801f011e42545fe85f704ee316c432827f176d316e0f081d705fa18746804bfd83ae076400f8bed8a7a14d42cd4beb9ec619b2554cc2915522ff41a88beb0a6a07642a381d70c4e2c5a5f5c1d903ae30dc5f6823d17d6081c6774bfd871a2aa60ed81dd17fa0ce40eb81d915512ff61c2835103b2151c0eb801f212a075c0ec887d162f2c5c62d8d2704022ff2637c0d504e930a604f8c291b9d31860ec81d719ee34741048cec98530d446144bf797ee08046914c298a7a14d40ec81db03ae38a42cd8c6110a630a46388c630be609fc13b88649853214c0eb81d91c52003c0ed802118de07f411d827f190630a443285f3103531be0eb81d91c52150c64c85c51941318629a85470c4e187462fc1d903ae321c64e81fd18e900760078017003a067c05f80508053076c0ee835317c600a419c4c5b842607f45f94c5789e239ea62ac3530b822f8a5e6cc61179a32041008c6e90d71ae46d2886a98870d8c7aa8db10a7530ee29e81d90a8e18f4176487d8c3a21f261bc61d10a52f3e37a9058976f2edc5e7487d8c3621f25f2c1d918f6075c63181d91c52003c00b820117a2342416a8089010e31b46218c55192a0f2c0c48c91191e016422f8c370aae1d125e7c1d903ae319463e81fd19192ede0ec81d7220231ea56dcadb037d2ebe14c830b059d2e9e27586ea974709847dc4ba18b5210725cdc143093a26625ccc0d70e792e061ba80d503892dfe80b842916fb04f42e38fe48eef0a043bb4b7186c642f25b3c4a511292d7e44387749653131466b4b078a160efc2134b03893a1452555c35509e63c6455581b495df13e444a4aeb893a2cf2569c363060a2ade7b986bd8d7a1262555ceb700822dfa54fc3431efe0df2463c4fb09ca1a347aa48c5877e4502460c3630a75037e11480a701be025a45bc73f115336748af48218682208235ac17d0d6a0dea451cda10a35114e1a083051b8e33d2126c4ed023a114a041c249049a0ce203ec08300fa0092020c0950082004244ccda7063606da44ac4e50a291d4e81e875315a9221e281885e91031adc3ba886a90c313bc8a5886100e521b61d780b9083121ae56a8add10c302642d48b9c90bf0da46d08d9d15ca19bc06085c70ec9216e278852290b305340ab80aa802300446d4485580223882426c01115dd211e008910c9087004473441638022058a41ec01119cd20e60088ede90670044820482d80223fc22e8c0110ba120ae008900c904f004476240e38022038a06dc01101b508c600882309037004457545b9802216e2402c0111fe916de00885b69003004474c47fd80223e423fbc011174d0b0600882c084b3004412c47f38022395a2a4c0110a910096008802489170f8c5cb402d805a0f4c24547ed807a07b23eac4e709f6447c28a831322451f3e27391428f8b13ac7de42c385860baa3dfcddb16ad1ea61bb86748b8b15642e247a380c63b022e2c5f90b891ce602982150e7118ae3158b0e8f3f13bc8a54795842a07f45b3473984422aaa315c62b165208540298b068c572ce4315858109a63a8c34f84168c572ce477e85a089b714b431e44738206370c18d81b4878306842798ee508e6))) (q (q (ReplayFast.packedGroup 6 0x32dc0018cdb0a9a2cc4599870706e2022c044815b0eba036462c8487186601542208745004a30fc4008ff8808f000c66d803d042a31da01dc29f1f8500c601d85b5004a040c24340058006336c1048c9e8007000c64485cf000a00c45ef802b196e157c01e8ea91982011c66a8403009e30fc02d818f071e022c2cf8ce300be15f41d48c3318d2338202dc03117be011c66a8eef00060bb2027c03117be011c66a8eef00063bfc1764047809e30fc77f8046809f00c45ef8ea9198200140018c89005632dc72887090dfe0e92023cca90592192a002c3cb000a31dc2af80471d4e3302023c02b074500c60018770800b05e4001c00517be3334328800517be0b7c62c804f005632dc1f1800302fe30fc01a80770d321bfc1d48ce3006230ac382848b18ed00c60158cb70062407c63b4003800a2f7c0bf8c3f02ee05bc0018ca8800b00ac65b817f187e00d4598860f18ee011c0028c9f186630ac666802b196e08ec3ab80f30d4208443808ca900620b541ef8cd4800b011c6158b310c1e31dc0318adf02fe30fc3868c9f19c2333411d802b196e179c0028cc107f63af406c805b19aa063c1088ca880b70f7c75a4047805632dc598860f18ee155c0318adf06e205fc61f8039008e1c3413580eb103631b43af808719820f2c201814d19aa316402d81ae808f30cc01c806315be0dc40bf8ccd008e07c466083fb0e9e0b020f8cc5900aa00ac65b8b310c1e31dc2ab806302fe30fc1da83cd035e33542018ac903e106be2238744808f2cc43078c7705be011a0bfc1d916622ccc10e84590c2a2f7c326806300763ab466a8adf06e2111c080817f0c8a0b940128259045e0ce404b81af1c2d08760158cb7043a3bfc63b82df18b218545ef84dd07960fec660805b07721c2437f8b968c2b087477f861518ed0f965cb85df07c9087665481f1043a2f7a0f8cb310c1e31dc023cca90422327a015c69717be011c66d802b1d5e3222015cc9f0056011c66d869717be10042da8c5903fa31dc77f81f11951011e02383ff98ee085464f404780561d64023869717be0ffc10c469780560fcc66d861518ee3bfc328cca9043b087464f464b8c9e338a30ac213193d173e2e78c7687e7088464f42198c9633520bcc5cf1911011e01581791952011c63b821b04062f7c26e8c88808f15ac023417984323c1463b402b8056327a02bc21f0c2900ae1f98c770ad605e471b802b19b605e466a83f318ee015c1c7865080af015c66d46518c96338a0bcc17917bd178e3868ce087e700ac10a8cda82f300ac036c22119b5015e3288cd48057327c0158cc11a2e2f7c1f9821318ed00ae2f18c3300ae327c2ae8c3f105a15f42cf83b516620f2c20083fd17be3354015820702f2322403b86971c560ee4223806d05be1e5c654821118ed20b65a285e38bc6017c0348bdf0ee32d2c6444615959232a22f1c5e3193d0fce1f98f048bc7178c63b861517be2cc43cb8207191118562008f048bc7173c6448c9f1d5e084c5ef45cf83fa327a1d1ccb7079a3332001c2df18b100062d285e30ade0f842a683930b9e000470e8b9707461c24001803518ee185461f87598592338a2e7c5a50dfa1c0471587590e3a0edc2e7843106ce139c3b846518ca232a2414c4e70c3a1dac6f1481d83461ff47f0480986c613ec86747ffa12e106a3f6c3411c211f4617c813282e70d0437986f51b421ae428d817303510b361b382cc85730dc415c47cd96823daa041c05301051e8e27a886c8f4304745ba43ab806a0eaa3cbc0531e051e460298d148c8b00ec322441586d61052326c4030f45183e0298e648be3157c3f6458d83b244f21cdc053169108de1208236859b0a0c2f842b9a0ea20b20f8c1f1186909de1a782b884bb156457341dd8542183a0a9c50b210504ce5d98514804302d4805400f84ba003c1a981db03ae094405e81db03ae0d4c128809917c616a42c6881d0f2d003e12e81db03ae003c5f182551b2e0d6c04c864d0266008440441338c9a02640a9802189de428c56a400f801e097401085c1050a0a4443740218b52097401080990b1a202405887aa804309740ed81d704a209741ad880906ae21cc6ee8890801f0974007813300421eaa099c7cd04b904c61a9881c8043075c0ed839b10a2202441a81d903ae3ca43c386c31609003e12e81db03ae0b343d0800f05e607743ff400f9052003c18d835d17c616a4039400f9052069c3e8837703b2076c0eb82770baa13bc00785a915ba1dfc1c08ad5013209441ab864d173e1e42007c1db034e0ddc099800f0042075c12a8d97013204c43268ad50d7e1e046d586110cf239da414c1db03ae1e863d081528fa3076c0eb839b02a61f441a081d706c620a23e8c85104ea0c043e842cd859a0972414c37b0f8f3ca437a47a186b602f4128479b898e18fe78386f4859b076c14882cd0f8e09d4700879a859b075c0ed82cd07370d6c1cd427586e209d212ec01710ae0a143d0884f002e215c428834310520764181825d200909d60ec81db04ee09d42e3863e90472e8c572481d83b6075c40bc0b504a120460ec81d70f6607f41098bee805300a400b4807868238d2401c4b51c311ffe18282f90fb519363268872803b2f8c34f801c8f9b0d4c0ec82d306da2f8c0148e87003914ae31086170a5504ce16687cd0c9a14d400780210a8e) (ReplayFast.packedGroup 6 0x123c25b8f510b7221122e8c7f50b6e22fa2bec48f096e16e445a4455891e0f542db88a08817048c0f543d58ba211541bb840b0bb6178c1ea857c8bc712d47c5453d894216e2205c3d50ba2212c29e845507aa21041fd848f092a12ac29288450fa60efc04290350bee102a2e8cc410a79173e2db88408b730d8c2da424d8c3e09322dbc393073213b408a875b209116d61cc83950c6a3dcc27f87308afb2114420849507f514f63db83d50f3a14f422a83fb095612543c987bd1cb2055426888c48a7b115424783fb0f6d115629e84550b6a15f43db8547092a12ac3de8b650f2516d622a8af90a7911562be83d509de14f43ce83930732210430d8f3f0a8e1dec24784ab0e4a1f4c22a8085021204740cc830f106115f61ea853d0afa1e747d487fa8afb14f42a6c25906de2bec3cc4549891e151a1ffc61b07fe2d422a3c4ef07260e6479f861b1c7514f629e889709fe0f5441b8399072e151c405819b09de1c543ba8f3f1125151e31a84ff07320e54772848f0396119c4348deb0f1240ba29ec3bf10060f5441b84b51dca202c2688acd1126413c3f0446d87320e5431a846c899b06741cc8397099a1b240df453587e6137606081c10d8e1e348399034898f140458484a10d8a37ac1d4448b860a43da243c3051dd10f561ea8e6088e70e4c1cc839709d6186c78a4447868606741cc83970e2a1bcc3ba90050c9e4052200c19d0801100e0ce88b50803140c1dc43ff9e6a1aea1fdc3930732186c2758e3b15b10fce1df8b7e87cb0d0c1b0916887ab123c25a84bb07aa0f943f743b989d60ee21f2c50107320e5431a83f308cd0f5625a83d50e460f94247850107520fce6f5878922bd0f962478393073222d41edc61b09d6113a1eac4b5091e1cb41ea84c7075213ac45a43d5896a140c396848f033a0ea445a83b987260e641cb861b076b3cd438b43a987320e540a18468808708a418e829f04a63734021801e874b36846ce882287470d3c216439f894e3d543e2877f09961bc42e2438f80d61d1a1c1c0a11a0e025a195c03f08023a4a0b1c50902c60e4218bc2a50c3a18a465342e586c60d0c8b584e706f619243278f3d2275004628784f501c60b541958323072200440da42d5833e11cc27042c98b823792160c35b036d09d637b86f10de636741b184fb09ce218c023405d80ba1b34728426f84de09d44ab811d132909d6089811713c109be4e68983022a29ca018c0eb206d003e007803084d7003c40e4041801e010203ec00f00f909a6007885884b3003c5554249801e0e7a050c00f014102ae00780aa8023003c008423b801e215210fc00f21710876007884c8433003c42341ff801e210a0b1c00f02c507ae007883c83b7003c41c41d9801e20ca0ebc00f0ba105fe007882a8263003c41340e3801e038a06dc00f01b5020e00785b880db003c4024033801e16da014c00f0ff900960078548803f003c012401d810607aa007c26b043a003c29e869f03ae14d42cf83cb17da17dc63182491926326464d840107ca323a00bc5df0bd23552007c00f003a0862007c1d903ae007c10e853d0a6a166c2fb825903b2075c00f821d0a7a14d42cd85f90052076c007803306060bf418387db00da1f7a007c00f04d208cc00b4033806607640eb801f0a7a14d42cf8401079608742cd85f70bf233c469c8d351a760f94699406d9b2e005a014c029043e08ec5db402982fe00a40988016805307fc01481d704763a7a014c17f03b2075c11d801f0a7a14d42a3831b064600a42cf80850c4a01b458b41ff90e605fc0ec81d70476007c29e85350b3e021417e803282ff08ec13781d903ae007c29e853502fe31542cd417f847609bc3fc823b04de08cc00781d903ae007c2a38873212a05fc17e81ff1a0109be00b87aa84770c2c11d4269843e09a4433426b83b2075c714426984fe003a11dc01d0476087c007828d113a09fc433826910e6078429a85470c4e21cc630861f112109a610e85f704b30dc483a401d843a14f400b8353003a08741c18028847708ec124424b83c20c5a124c1d903ae318c63d820117a108ee5f2853d0a6a07640eb80850b3e38a210fc28b001d087610e80170466003c650421d99420866007828b04fe1eac433885104ea20d20ffc1d91a4e07fc69e42098a2240020f8c36704d106be7f684c082ff1874439417983c20aea0bbc35915a105be05984f50a1e035c44c40898166406a043c0fb005e000a03bc303165901b630d889080c72b645b8877480b713ac02bcf3d22bd013e3208550808f139c54f403383b2075c3d9881117ed00ae6508be1040e322a001c05501221a12000c00319b600ac65b800107c23332002c3d507210006002800117bd001600183f319b500060018cdb07fe000466f80051912000c66d8b31166600f43608c9f1562092410f82db195100060018cdb005632dc64f82210412085410f8bdf191231dc6548001185637d401985e3186500061c78ce3008e000c66d8b311666092c1378ce1000233041fc8218800333340018cdb0056000465b4047993e011c5ef800300d9011e0018cdb07fe011c0028c8900c6000c66d802b007a327c10f8057195233541c78e8d09ba111c1ed8489152d011e0028c8900c6000c66d8c9f008e085402b803d18ed011e64f8cd5008e0014644874d08b2403c03181d90056)) (q (ReplayFast.packedGroup 6 0xe4c379849887270ea4064819b07320e5c38a84ed117103761d488b907521f0c06483a901ba1fc408a84ed07260e641f78721095611421f7c3a907de2be442443838c82198206ec61b01920d3c27783a907260e647788ddd1e820424444877b061e1c943e1844f091e12a456388ac81930ea406e83831092032445c84951fda230a1c1c0dd0752032428184730fe2100c44d8383088d11ce06e83a9019212ac45c440381ba0ea440f80c9091e0e641cb88b9092a230c5b28849033a140c2398ba702121e1c49e8b5709a2133c7bc43fb89ea067c2858b070f46138406680d30882007a1f7c19d07f50f6e1b7850d07b613621eac63f0a7502e605480b9003d0ee6252884081bb032406e83b589360ed21cac399072e067479b8394876b129445a439586d2175a06ec0c9094a03720c9c09503263ffc01c801e814304ac14d8fb50142056403c819281bb037427d84e707520e641cb8395112619dc1728b351fa50e561cc839716ca21040ce8369099a1c54375813d0eea1e1c6f1866d10fe18bc13940dd819212c406e43158f0e08ee33781578b8e40d206ec0c9094a1faa008c0dd002103260648157072a0fbc27384fb062a0f547d484e70a2a1d0439183b904760ed21dcc10907721eda200c12f01c50f5620084e709f60f52200d16b11250ffe5ca851487df13ec20088b487ab0fbc28a43b987260e641ea439581920ea446183a91fda2124281819d07520ee445c423b8a1a0e4c1ca84d906de45dc04a839104760114658847b19590f6e0208390876b0f6c42043b182ce056c3e9438389d622e218ac399072e067427e8608837711040af812719fd055e1d4881f02ae0ea440f84fb07320e5c20180c910323fb43fd40c9819206ec3fd904b062906ee064838303760ec21c1c0c90752207c0abc4e51025033e0a681570141032618a83a909ea0ffc0598dad16b606cc09180c9019e212427f88b9111206741da40cf821211f424340c9836e0c6c06481c502a20e0c0ed40c9819e032400f4487873221043e2883087ff0c543db8c2f07fe1e9a23ec19d09f20e5c1cc84e70c1111b61ba80db03890ffe2758626876b0e4c1cc839709d6188c1da43d589ca0f54228431587fe0ea43f8831509ca1faa22ac0cf1fcd100e0ce860887ff100c0a183ff08aa16e409e883706e6314a234c4e7169a378a22ac143027a438c420440388060e541cc84f908d237ac3a1914888070ffc1d488b887ff0ea41ff881f07521f0c56883590f7222221ffc3ff08b2100a1ffc4e507fd100e1d48393072a2c8c58c84c31625100644a83ef898e1d021eac7231c610ea620084eb075210041f783d508fa229c2548455080611b223ec401092a0c561ff83150b690ec63fd819d07fd0ea61d883a90fc211f47a8883688fb0ec41b4847c87530ec41f788970752202c0cd840109da04541c983d5111a124c1cc84510e420e641cb84ff0e290ea620083ef0762225c1ea888d09260e4c1cc848707521cb4391854687530fbc1d8889709fe10041ea888d09260e641ca83a908d220dc09e85091571121e27984010762042408b8ba910e910061f788b508020f54450884106d21912200c4010a9a0ec4449447d87de225c1ea8645111911b640c8259108910061d8889307aa100423684ff03360e641cb84ef07fe1bac24f878708f911b6200819b1d6e04f4277846c88fb457c41d446d87320e5c27f872f08d910061f788b487ff0e641ca839709fe18d476143fb87320e5c30743ef87de398425b848f07260e641fd87b70f2613b41ff43fb87de066c1cc839709de0fec200847d1081100657c848687f70fbc2a48e6087df121c28283ef0afa1c843928d9d0ef610042e7881310b619c441284eb0c3619742ef8fb907f5173e2438fa90803121c730848f0f321edc12c84010f390fbe2be87270e26173c24384f31cc2123c28283d507260e547d487b107de164c57e87c88b9f15f43938713090e3984247850507aa0e4c1ca880d07de216c2c98671104915f6730848f0afa0f6c409457d890e15f47d487b68afb121c279893d0212398424783930732151e27584508a7b221c44044c78e460f6e1c9839907b5121e73083b11126123c7f68401106d1156254854687f72be43fd43b187f611541d883630c8a206473084870376178c3f784b3860a2182243c3b108aa0d8c322884507f60ec422a83630c8a192c40c43b187620d8c1fd8e61091e12dc2e788870c9a0d0c24343b187aa18ac28284f109660fec1c983950342398424784b709c23f6c23a85d1087e11040718527195a0ec40eb44b38bb60ddc33a8c5687f711541fd853d09660c1417c84c70fb914f622a83fb0afa3972259c45507f61fac22a84b307f60d0c279839306c614f445a85050a421edc5688b5b06b218a443f861d02121ad465a8ccb1d2e0fb466c43fb89520fea263cc2f0fd511561ea8455101a131c7cc848f0c29131e1ea85090a0a20ec45384c71642189222ac3d51cc2123c22a87e5096e16e4453464d87f61faa325c50309de192a2ebc4cd08c22d5a23ec5030e2a2202073c4f10342141c0e680e70eca109c2eb913f08fa18ac270464b872e0e640ce86ed0efe0d8c3c6866d0dee0f92322c49f0b69189e1c983991eaa188c71d46258fca3f2c43c45cf8ff6173c3e9461587f622822e8c5d11049183e28187148bc7) (ReplayFast.packedGroup 6 0x14ee2ca82fd0cad14ae2528aa289b30d3415844cd89f60ac2263c12b03290eb61d684168987196470340c9820e007a001c0c9000512ce0648752893f0324818400981920022249c0c90e3d121e064873488fb0324752447381921cca228c0c90d11111e3158420876313043d180110f090e8e2778b9e8733036c84043978b8e41e21c9c62919a50e2e88b838885b70ac45454247a14e1cfa11ec4e7172a2aa20b1c4e707fd04be2d88246812b0d6478c84f3175204bc1b98163012a1de2021c0830085013e16d84fb1292013c480838b11de08f41c9438b85b613ec4a4804f07162402178c363051236545a142db809e240416d894905e223bc1c5c259126a0d8c825839911b50bc6178893505b62524027890107160e4e7a888da87170b6c4a4836309650bc616d894909e2013c48081cb10d62bfc48f87871686252a054c0a903b50bbe182813285b70bbc16d893485df250c15883491e4e24aa16dc04f120245ac82582ee85633d046f68b6684f70d3c1d1913104c7178455a423da09e250a07fc0550186037635c80fe810f1bcc39f877506f6452432790d8809f1eec027823301ba252c043891f0b923f947dd87870d721e343638ae5018a030c07f869311dd03fe064834f09de40f40d580fb005e19fa06ec04f01ba021c48f850306d206743dd823d126a41645ac83430de61bd46d08d9d21162b94336866f018a15cc13185cb0dba03fc303827b019236ac56e84470a9e418a11ec04f04f6021c48f850306d20ac46d08d9d15ca19bc131823c8563013c1a986b70eea2b5481e84731b562b7404c8109125618442d483091cd6095a11ec34f06d206741b5813b1256372c849877511b61ba418682b082770c2416d404f81ba140c1b48911027624d483686f31b423674572866d0cde03042e3906d0dea36943b28949009e08f209dc911010e247c281834d0276252c2d88fbb048e1e1c04c8da515ba11244778f1d129104ee178892b122204ec4778f5307150bc6488813b11de3d4c4a484e7076104ee1a68087123e089c2818369033a04ec6d08d9d0dd2422c3368ae50cde0a4c09e862f0182171c1b584290e0e0bc209dc6b70e7e1dd44408dab129204ec4a142db86a20a645a981cc81bb03744958087123e0e943ba847281bb021c48f83a50a06037448882830502252c49a873f04ea23bc27a8f531b5a252446d85c512850376043891f01ba252c1448f271269037606e827ba03a23ba06ec357010e247c1d287750d6e2b5481e8add1b56026408485a90c22095c19682cf050a0c2449a4087810e0b6c48880dd051a252a06ec91101ba09ec228892b090e0e2e4a484e70725037606e894b051e0ea449a40dd88a20e2c4a484e701b90b6e043827b05b624ac1a48397017a11f478e84e712910e5e1cb893488e73d544a1439784520da41b890cd0de642b216dc27b06b6067c1d48935053a0a444a5429d84520dc46dc9023053a0cd40fc808284f723bc16d89350a060da4239891104520e5c4958d0f0cde171c13d876105660c6c24c90cd0de509ee3618ae501820dc413d447385b611461458934872f0d04281836906ae1d843c386c30dea19b4845837b0c5e04f41798ece85b723bc3dd90a512220ea4495827502933684845814915c909d627786b70eea334456e4087872e021c3dd825b125624d413a894906d20cf422842758192140c1b4833d06fa1bcc6ce866f0cda15cc2a1804704ea185c310874a810f021c1aa819f072e24ac2398949090e252c16d869112210b6e1b682292046375458782da890f19c422e4473872e11cc043447d86da08a45d890cd0b5241a2239c4e712560e4e6f18da516160e4c46d43b5a19a3db2043c39712560da44778347010e25241da893508a30df444386f2888f03241a3837d0dea1ae42779055153e2b5481e85a501221a2c29543b5810e25244778503214a24441da86711941021e1cb892b11de0d1c12d83690f7613a4223893506fa1bcc37a8da10d72422c57280872265111e1cb892b11de140c5ae88db06da0c3417e84471e460a4c7c18942888f1adc84d8942872f0da41d4893520b21bcc1b882991e460bcc1cb43b984ea416206ec36d1ba60bbc06e43b5929636ec42f877487170d44338830907150ec672180dd86d2266406e911e810f03240438d9287530c248424399860a0e5e87b8942872724ac84988ef0dea1d048648aa9126a2524797810912560bfc30e87690d62250c31484ab0cae05f41108c9c8293032430e80552126372c778877f01f604641c0814915aa1a0435641cd8d861e1c5ab908b01bb18bc09e8272819307341c980dd09f603242748399072e3fcc0cd86090d861e1c1da8b6507720e567dc8315a0ce2b920e6c395019203742748399072e3fcc3a0915b0fde0c541b483670fa60ec40e687d6862b0e5406480dd09d20e641cb819b09f6182425687e51fe61d048ad83150fdd0e5606e84fb019213a41cc8397033612c4304439387520e4c06e84fb019213a41cc83971fe6066c30486c30f0e20dc7dc839515ca171c44b80c119f50ea662087ad0727037427d80c909d20e641cb8ff30336182437a878706820d8c89d864906f5037606483a901ba226c1c987f1117212ac2db440381322e821f7c50f01ae10aa1c9c3a90726140c27f884911863c343e143938752037444d80c90606))))) (q (q (q (ReplayFast.packedGroup 6 0xda45cd45198c6a45621c1c365173509d6379827520d90b961a1836309f645ac17280870dea36746d28383227505ce217851882e30d0427484fd06c205cc28a813302e22662387c28d21c105266e581490ee91c2619f833d121105e617f834502f10bbe27d836305dd1c1608c810d000505d61b88e4e8087014c021417386821c140b990050d6e05d445147059b260d040b9817b20091bae19f89a28dbb03642ea80f501e61b747ee803901151b7606c8ffa885303642ea84288d9b3cac6f146c983ae17f2362c27f21c109ce0b38272890f1c3c24346c1896212944b742658e0e09922a2c4b10a891af61df86b489bf12b426f46bb8a222ca2116c4b104591ad62858fbe8acb12c42568fae8a8b12944bc417182e21512205c129081500762b2801c82e713a40b946b1806a3ae2244c5ed0911131e18784c68af31244577405d8af2017224bc4970f711abe034804e8d5b0fd4775403180be00c21d5c55307551a861b08ada878314141e0424986ae092234cc34105e108ee6ce823a8d2f0d0c09942ef89620bba345c4e9068204ca17bc2f7067a04ca344c7870d860e52342c9a90d03413c509420b8a16082a2a1c4b11c150b4e0eb8cfa85931aa400442a186ae150a098c33f0eed03966d38327012d02ee1a781aa814f0d2473c406980d2029c7b28069014e144405d8588808708a402140bb86a608a42e08253059202ec2ea82a102620b4c2fd80e503461e422a1cda50a85029e0349165014d199e1a782b0814f01a4793812709ce18a427d8e410a2a1f5439f87411b3a36947f686810cce029c5b4868504c23272342c8d1123a0e7c48b46819c163ee41b388f68cff13f41584651843633e22a1cf670a8519262e48aba840f08841038d2e8bd708841098d1e87cb0f9455944298bfe17f42148559077e0f142cf41ff8c7218ec0ff406d829e01b2021c1f700860cc419c42a1a07637f2021c2a103f2010a16cc61b141107fe16c81fe83bb10fc0ee403b82c200ea0eec63903b917963618da10d72369439f8ed28bbb17742448d7f0bca361a244c5e10bd636021f2c739158108b64bc84a312ed086681a862a83ff08b4012406d89722312034c06d1266129403488e91fda23ec27e88951f9a1d020ecd0131a31071e1a784cc837b0d3c3c391730f1905562e28def16a101b60aa848f00d244747f684fb0a2a1d043a48da50df201b41b083e5223d065658380c11fc50556244862f2236335c0de80690c9243f41df81d903fe0bcc0aa81c704320652244d11b19ae06f487e83bf091205540ff41d983b21af489d464f89962d9a326cf3f094a2e4a325c4ad1435191627484e513b118fe08e882083ff142c24790f503fe2df431f46419b423674286cae520063ee226fca1b094e2592200c8e9213624921e1c3c308020f445974401997e0f9c5eb43c3995a32cc1ee8bd486bb068c83742c189be23b446c8113125107fe0ff90fc817b02f47a1420b9ba2123205ec4f5017a0eea0ffc3bf084906e62528a5881b705a40b0801e816f187430d8a6a814f23fc7aa88f880d3029c03485110cee139c87e80b7038e13ec28a873f0e8236846ce8da500da2d5c7dc908b0c5e171c09e80db06161d7417687071fbd02de87e85110cee2ca2053c069014e12e40e380b702b60efc45d90f51d0204f431f40b780d2029c0e384fb0972144433b84e70a2a1cfc3a08da11b3a36940368b57211618bc09e83c3032606e431480b683730d6c095829b0371064e2688eca814f139c59d812709f614543a08da500da1cfc6ce83bf0c823ee2034c1930182144433b8069014e036a0c9c1270a2219dc5948069877e01a2053c4e721fa0d7427d85150e7e1d046d08da515ca01b647f8ad911f501a6060806d00d2029c0c9850d0f15064e0c990f51e9e18bc5bd41938c52144433b80b79c823632053c06d037901a603685110cee07fc05380b700d206f414d814f032507fe7da81bd8a2219dc66b8127894a12c446c406d8a2219dc03680db8c520b02036c0c1091e139c093806d016e029c288867706b601a40da80db09a2133c832406d827a01b40de916b11f5036e32280db080101a60ff805f00d22f84645820b19560b141008c78824f049c324c6290a2219dc160ce4119c9049e1ad81b109ce123c06082c109a2133c09384fb0a2a1d2437c84010c5e123409e81bd05ca23ea200c4fb0a2a1cfc7a58369155e23ea093c127080119165579159123116ee2e185bb004901b6053806c873f045c1cf406d816e01b20acc7490df245720a7c159029d06e60dc85d7814e175a320c5c71fbd18fe244862f1e9e030480b4627856226120afc2a50cee437206dc50d06ea369c1c8815f01b518962528a1286bb139c7f4835d038e0554286854d037636b40958fb509a2029c0c9801f091e01ac832911e83b31294476414f829e007a0b2c1bb18620764071816500da1fcc8214621857e2a844cf4615a0ae105a307c4a90c3e195a00ac0150791178e15f8baa8bbf383c5a745d7816e007a2e8c341067a27422e7c6af001116e61ba822906b61534002846d01b6410c0ed40058296048c00242b98baa0ae22dbc347035516d62988ee68afb187430d8a788a9b0d6c8724549817237a22a3cddb1ea907ae05384d103d6076c083445188a2121a2a1c6b91b3502a628781b309ea004439e80a91131) (q (ReplayFast.packedGroup 6 0x13f439984af09d205c41a0880706fa1bcc37a8da10d72070428d91330186031407d802f094a22c40ea47338d020a241b284fd0c5a279c34cc4e50c911a0634089da85b70d3c16d4681a21613a43248a928c4b132c13c81770dae1892326c343056227aa312c4fd0c4a277c1a782b1151d18963128407891e43c455f829b075f0efc0428b07080e034c06683ae8c4b0f6c2738648899706ec1ed827902ee132c4d78a290d322852265c1bb07b609e40bb84cb0c4a1e644d946258a2219f439944cb93521a043128a1909d20d3c50982b11e82186c32684cb0ef610bc3928a11089e12e404283a120111a064d4868112c51a6627d86988f4f142c7e042798a22013c03482788f3b02d43bb43db8f4e1e748b283da8f4f06e40dd89fb09fa1e9c527479d83721e7451647ab89d21e423d3c3430f4d1e760dd89fb09fa0d343d34791916e456a36fc5e70bda176231fc29906b204ac7da80cf819e18fa1fdc4e906c213f439f87411b421ae41fd43af875e007a1fdc51b0382364c1fd913286df0a6431f41b99e4e139c17281b903760f6c3c884fd09ce14543a08da50dbe0dbc5a089188f231b5c4fe44b380aa12cc0d44543916e2cf21edc3db12e606ec4fd854320ba294a2a1c3db12e606ec4fd831595521cfc6d084e706d20c542a147678b5202221edcf2707b51c868a28545a0ce2da21edc1bb0a8a0f6a36fc9c51e7e29622a2c6df0a8a45aa36fc97513fa2aa43a08da50dbe02d452c904f0c36271471684f517411b7e36b836f93fa13f41b74631867e0a3c2728e7287b70f6c03485110cee178a1edc5110cee42d4650436f94b2435c1584279a0523d1a0ddd04b0dae06ec13c836f15f2293a1b7caf912ea05dc4e2904f14b109e60dd891706de06ec46882790d261abc472911d15d61da43a083130c6109e61ed8907009e00444728aeb0e821ae413c891c8c631ae467a891c87b70d441ed88e5209e24721b7c1bb0dae0dbc4ba804f0c6a12c43ea861b14b10dbe0348a2f09f60d341588a5883770dbc368836f15f206ea2e5cf4114d506ee0dd86d709f626041b7816f14d605544e5436fa0960dba28cd04f14f90dbe1b7843d881a1aba1b7c1bb06de234c3ce88e686df1b5c0dd836f06aa0f6c027840d893610f21b7ce7909f60ac453540118a1e0d5437d801120a106ee82581ba84e701a43c841bb988209cc36b836f11aa0dbc20685110cee178c0dd836721e2139c77d8e0b0b8e038c826440d896210f47f689da86df10347f6836f009e146415f88d90c361d7c1798c728a33013c1b384fb1ee61e246f5850f072204f47e88958887b18d42739158881b1ce41b3876709ce1c821edc4f5127a0f6c0db4273988209cc027849b09d21462139c6d700d2103436084e909f64564317834f056209cc51f440d844e0d2c22c84e9033613ec1b381271c16456428a85cb0c621cfc3a086e90d7206ac0d4809b0f561a1c36f840d0c120ac421e4021816a170456580208f6f367413a47b38b521f3a3d8c4b11cc512be24d84a513cd0dce1b982990616409a0b9c4af02e51eb62e381f082f713a427d8e0b20f21e540bd90468f57066c07e86e88f4f0ac452847a389ca24723ced04f12511e6627482e48f2f126c0274793807239b23c8c04f0ed3456c3b3d0bd0e7d1b5e27382e48cab126c8b5462d89d21fb22b7c0b50b821ffc010447d95ae18b2235c0b301e50c6630e86550ece1da43958da508d50626277827500e60c648a540c980fe062406441e99cea07a220fc6730cbd09f67aa8623023a09f2112c22508f90eee0a690c2854f0d846ff86f30dea36840e080ff037d0916277916281df3e3c0a880ee846f089c2d88245054e08dc20f42ab89ea2e42133c4f50775091636b82ab041d08960f982670ade0892107ce710489080e2d48b78840308045f48d1d041e33b2083c31d020d0806100820304362fca100cd2d0402307a040c9f903c2283203dc08100f6007a3c5d0d51ad104060808e4c85870b0c17347798ef21e16148828514cd1de652d82871529100e0b684028d2b142c0a7848c8c1f1a543074777810a03da3b8c6f5225518fe2b4819089db1e1c36188228033175400c44a9a0b6126222ac4a915110716276863e82bb0dcc22a81c502ba03ca3b0ce751a0603b22bfc3090532449c2cd902d0afe105220fc2831e2505760ae80aa87770eec5b144038942188211ac2350dd107a65b981e9083d090e847840304850fee07d811b00050eee05983fb0775038604280e08ebf18d479d902e825b08a43e640d7861604b2014c02901ae02b403f80ec8e5302c41ad81b1024615343fb80ed0eae0546069801e80532bec5cc8327029605440ed80291f1d06b60d687290f411d6e39287a115191d6603c801e825b0a647884125824a04b400f475784563e3a164c43b092a09320eac2c90241074e0e981d50dd11d4e1b485988e9f18741a480568e9713fc31a8fcf0edd1d1e1a4834f12a91d1634380088e8717242ec442b871e10aa39ecddd12f10a761ab829c8e733fb402743a586c61adc35c83a51f351cd67fe8f9e8e670a24650473181ae03ca259c0fb09651cbe1798f168e5b13ec35b86b90d7e36743a087811f72427c28b472789620ffa390c4f916051c7e18484388bc714442f142cf865a0c7c16744738d0e11ca38bc33d05dd1c562e390d28e27) (ReplayFast.packedGroup 6 0xa2c1d446098ed2276a2f1c36109fa0cf43e845419346118c4d943998a2a1d0435c839889af0284507846313e511b605089d5139e26dc31889a68733150489943918dde0f6a1bac9a92136284a09cc13903463b1a0edcf930375052e4738b2111d1041e1af82810c5900160d9800502960e640ed400586ea11b41c88123000a135c083424da1361ae43a084a50c9e0932068c09701a1177e3b591508ae7186c02b440781563e8c00f414586ca26640a28b690186101c8ac40a1854a02840dd807709f215cc27384592242177c28a44d9935a13644d1457389ce15ca2efc73f1b3a40bc0dc44078c6e101a2b9c2a5014201dc0dc84b386ca1da2239c7750efe36841c081bf041336840ce81c103a612ca050c6d708e6082402e857301421e5c0dbc30b0c7d02862b9848f00ba082405081b68b131bbc39f457389fa017427385150e7e36841b4911f211618bc09e875c87f7128c51284fb051e10bc70940c786c20d2c27484fd033a14543a088af07f50276274836109fa0a3c8b688070de61bd46d086b90a3607048a7805501f6027404d8121018e1a8c3534551a2be013a295c4e5094a14aa104c1cb00ba139c10485511f620b944fa45518412139c02e85511f620b944dc45518412139c172834f09fa01747d885508ad31b7c1dc4551856228fa21fc34f0d72369481081a88413139c172805d1f6208240e584fb087d118e14783a989f6118a104c3a909ce01741048fb1069a13f429582b113b114ae1a6828b1ce508261d4805d1f620822203c4fd0a2a1d0439f819d13322da445786e900aa1d12104c4e7069613f428a87410d7236943318cd104110ea627383a9036e0b94203910a897b13f428a8741033a0d3c15888af04cd071e0e389a2893f422c0018ae4848f129425e41b7848e072c1d481b709fa23ea239c4fb00ba072c7d8843f942613644fa437f9b5645444d142478396091c87a836109fa123c1a190f321fa0a2c1be86f31b42146c0e0813d018241f43cb4247848e139c21f424780ba11cc095835906ee091c0e588f506fe0bcc14c856888e7091c02e84730a561e5c14d836109fa44741a1849f21e643f403e828b06fa1bcc37a8da10d72070489980c1013241da295c473039643d2239d11d08e610fe181843e88e70ddc0e588f50aa1118e1b1852a86ff139c2ef837e848f01741858246887f13f41b0869687533ec402e424780ba091c0cb85110752335c0ad87968753421433b4247a10a123c0e584e70a2219dc65088f509fa091c28a438b8b2e194a19ac3ab1be61ac20ecc2a50bca14441d4867707520762034c43f00d20a942f285110716404c6dc8511097e0afc592405d887e0d5c15285e50452144402e85c1066a0ea433b8b3702e9112e02981748127067428a873f1b421d041b48e0b223e2b9484588af0b4a15cc31b84630926182404986e0887f112c31290f9087e0afa225c44b06d2139c7058f270a2219dc28885c7165240d42f1444b9e4e139c27d85150e823694312916b13ea0d347a08a12887f0da421f422f9b4a0d3c56e8dab115e1ba42a785a508e5032e273834f0895017602e85650b121aec02ec58900ba0a942f2867b0bc5025e11780cb014a025a068c07b01ea03dc06880aa8d1b02ac20d467b81b22c1a02ec5110d1a19ec0938cd7098a0f2c15285e50bc6096c3608e91206a330c138805d19151b06288867b024e335c2628b070bc51a3615285e506da0d442c4838c82f70d8c0bd4685a1321d02328c4e70d1a38b22f5c6510bd6308a328cd590ca22ffa103cbf5040e34a46ac4681869613a40d4464b84520d5c80c4625854a072c2f2c077081a0f6a2e9c4e50ed10e0e273838289bb369434444cd81ea03cc03c80aa893f127c47644bd895a2912257c4b3037d127e26c88e2887f13f421f856488971cb40d444258a16109412783c50066107203bcf2700ed0b6e03f8758808301040cb4267869e13f45b489990a2a37bc25941b7921613644994087869e179203bc6d7010e01dc0ea84fd036e0b6c4ed41b7809e442c80e8089148216a425e419589ea02240598f88810f01dc0ea83db0376112c0db819502da0d0c1b284fd033a139c13380870382146c06080c5160e3dbc34483a5115e36940d481ab01f6127c80a426789ce0d0c25741958a2219dc27e84e7032a159426690350d5e170405a8e950ba6180475080f6832b14440ca8b28836f13f46178267203a06dc266c5650d822c1c81a8227050203043d6408786860d9427e8da1010d112e1ed807706ca142c27e84e7075a145455f843f89ba2c1a1d6c6410e7d01de0ea83db037601da0abc0b50eee008203bc157142a0a141af8a2109ca01da0abc4cd06be139c1d6815705361a04312843f0502415487a83af1ede201c225864a8d031abc01083af89720eba312d16b099910fe25289f682af139c266835f0a2243e433b8b2902ae382a1d6cc2f21f206dc133c2670112196410c85bd03ad06de28584f506b2067c2889013036e13841278677087e174c66b81d700660eb426244cd8c4a26a41a784cd1425189661789630d0a284c27d82b1069a40744fa452b9c2218b437544cb89d213944d6426786b2099a13cc5b1069a1d0a12ac0b504a9075613c83db02ee132c312868103aa27bc295834109d212be1b2853283ab0f6c13c817709961894340828906ca))) (q (q (ReplayFast.packedGroup 6 0x13f41a282b08297187c17e85970c1e3eda0a2c36916d211847a74119842a084c608410d856229e2083c4dd1ea9001e82580070dae13ec08388fb06d21cfc6d08d9d15ca3ee47b980c10b8e33ec027410796ce24ca077c4e70ad1031e45486f281771c2c2bc40a788d22822003c07d000d02763118f551c72115a03ecad1063e2d6c09181b301663e3c077807d0329001e08380c7000e027406080a1014e02ea04ec0c7013902ee274819b01420da45728b690d86368435c8da50176043484d8a3f1b6a4184331410d887e29aa083c0c7000e412c4d480a11396030457286c31b4a3d544ec40c7818e043427e800701820d840e08da10de6041c050915d1211031e08680c709fa001c06083610382368413a410d820e04340634107800e041c27e80c106c207046d086f301b204648ae8da10e7e13f40508b67146d04661b0912b22ba0f6a083c0c7020e412c05089f31bba27da083c119018e001c06081452096041c37a912b1bba28020a2c3630682066c1ed84fb0502089c895880703e21bcc37a85cd1b3a1ba489d860701fa08ba083c6b91b2636941a084e903360acc1b1810706fd04ce507840507b5046606c8006818f001c06080a1018e046427e8361038236843798133067e401417c88e68233412c47080c7800e031c27e80c106c207046d086f30142036408c8133a2ba26da08cd12b21920f6a063c00709f6412c05089a71346030406c89a50502089c4d6862503e2124425185c7135e40d44d54007a096001c063811911f602843d5804f0d1224cc35c84008233031c00388e8818f04cc08c80070142051448480c7121d05161a084e905160d84739837d0de636846ce86410a3644ec2858461009d04ce08c800702190466825800711c213f4050870911ce052c02782f9072e33ea086d04b014223e412688fe820f0abc0c440c586d2074c24f4007800e0314083849b151604345838a84821b0f2c55f4107894a0316003809d09fa19141ba80a10a2a1d0435c8da5018a29ac4ec8a3f068e43b40f0866319a233ca062c007013a13f432285150e821ae4062909b000e027427e86450a2a1d0435c873f20960512062c4fd0c8a145439f8d9d06d23ee42e38608813b412c050839880ab275c58389da800f0ab402a809d000e03141a084e906c213f417c813315c6021412340c789d2047417a8820818b0d042748361014228dc06283db094a14ca062c0a1146e1294274836109fa1a2c2c48514800f0274063810709d2176c1b084fd02da0314590915d095a001c37940c5868213a41b084fd033a44ac14083a50de6201c0d58da11b3a074c08c810d0136146c0e0866d08c203142e78ebe800f1bdc00390fe820f0d04274836109fa0674316868b0a2a1cfc3a086b9035206ac1548234818f027405080c7020e0d041b084ad14e602141818ae2820f0d8427e828b0c59031e25280c6800f368400340c789fa041c063409d86c202740ac84e50c6236741b084fd16420fec337415982b202741b084fd0a2a05ac318836109fa36846ce851b0cda1434230850b13cd05ae27e815916cd001e1b084fd0a36001c0e04159813a0d840ac409d89fa02844e7809d1b4236741c884910a1a142c4e8409d8e7e2d9a02ac2ad06ea0cf41d4809d00aa0934524836102d61bcc34e416b86c213f46d08d9d0a3644ec33784610b8e33ec523405582da0ab419e83750752027402a834106c213f40ce82f102d6090c531416b917a0d04274836109fa096c0b586f30dea368435c851b038206a438281aa85e30ab419e8375013a0d04274836109fa067427b828f0de61bd44038da10d720464086851b038206ac45782f100050156274836109fa426c08e849109461adc35c88071b421d04140828f0a36070428b800780aa10d438c86a30d56001a04ec3a90142027451b8491094628e45838a34813b0d0427e816d0142118c53e82f10139118e27e83a90682028424884a308da0bc4231446d894612440508a77160e2a02231c34109d20d8427e84f7051e1bcc37a88071b421ae4087811b0a3607040d5800310ee2c1c44143a9868213a41b084fd0d16266428a82f3027a1d0435c8edb03510cf6156833d075226f424884a3137e2c1c4dd43a9855a0cf41b084fd075227ac27b86f31b42367428d913b0cde11841fdc5c719f6279a1d4c52b05590cf682585e308d90ab682580a1067a0ea423f819b0682135c27d8363049a27dc1fd8a01048744ac14082270de61bd440386e91b3a1b4c156866f0e2a090a1fdd0830a1644821d4d04b0c4a0ea219ec4632096150419e84cb08fe09344fb836307f6286c583912088ff26b424884a308fd150605084d7941212442518a0b160e281a231d04b08c6135a23fc9ab160e26ba231d04b0996150423189f708fe426a231c4cb0a8209342318a2489af132c26b4399935228141268a1286eb123c82583990c8a13ec28a873f0e82367435c814506ea3ee41b485c70c120d1c2db809921a61ecc20e46098c8a33ec30441459b3a368432280a1140a29ac4e58a3310e23ee4572908b0d02453c1a585c701f6046c0018cfb044e05145364399891e0e6431285e389ce178a318c6f322b9189682584cb067a13ec1b187d08733123c82583a909fa0e44274839887230d8427e80a1139e26dc2728895067e14cc09983910e7d0ea605084cb13e6) (ReplayFast.packedGroup 6 0x23fa061c0c302e6052c0c4894706ca174a061c173014208cc0c4814b00ba13f45a185c90f0e1e347f286c70de204f40a38ae50af2030c3da84e70c9203bc06e848f1266131c47641a587b625d41cf8a5881d30694074417382e60704357800703e7234448e839f07b507063d1879082e713f41b281f3125e2d0c3c686c70de2070406082b3009e1abc5838007124e05cc46942b38f1a1bc42bc892884f744743b441f388d21abc00384e703e609ec46f41f389fa0d945a1878d0d8e0704324848f0182013c1f990fc828b139c1a4836509fa06745a185c9079e19243c387890f1a3f942ec846108be116c6d288af028a16bc2d585e90dda198406186e10c2e124c0f9857a825304a44694077894e273a023c4fd00aa0d7c3ec898b0512139c8b1804700ee16a40448954856312440cc42af9bba259a156c8d5073e24ca009c013000d0aa63498006854f1d9c1ea427d88d21aba13dc23d1209099e84988f284c711a44b041eb9196377446c417f85622362094c38311f101a603488d281cb160c17640138252048c20580e50026175a094c54d02fe0c941ad81b103d606d2072c50f0252048c20580e301c9054e06c8152845f0c748a641db8bce0ee20eac9a7014f0554504409383aa11a40ed80931f5206ac32a82628127075423481db093a13e427385150e8236940d5822f02aa0d3c6d58add014e18640494263a0ba2812124c4e5139d08be82e89a683b711a40ed41d580aa07547d4846900ba1d1c02a805d09f2189a0eac05500ba11a40abc6d7130104361b1805500ba0f6c044901d0b5225b41408046817702ec4ce406d80da0eba02ac15700a901b6006806c80ef0a241534055800e1444133810d219601dc086800700aa18340ea82290c5613a41b8902303f207dc1358f0b076a09f20eac4e904f504ce2f78cdc821b001c8b2807714ae0154274810d0ed206243cc888b029229a2086c07700aa13a4620827a80ef001c03b82670a22432c27d80770c1a099c02a84e902da12b4086842f0a261d046d281d5026613a41248006821b12b427d860d00aa13a40b685150e8236940ea810d02670da425e410d85ca286203bc26304ce0154274816d095a08bc08683db00ee0d9c25e407789f614543a486f90e7e367415490c90e6e01dc09942a9943219244fe427d85ca29a213dc2e51421099e010800684c74594003422f895a13a427d822e84930b947ad8a0483ab372c02a41578f3a001a02ac00702ae01520a8c30b04910156003916500a903c6051815080db1104036405580aa1ca4003405583aa098c36889a909fa277c003851106d219141a48679016a03c44e284050c920f3c3c68267085e1b1c580805481e30364078808513ae10bc706842d0bc23542133c49113b10756131864503a9098e131824718822bd44d9426384ce13f4326826701df0d0c27384fd077203bc131842c84cf04344d9824785220ee20eac0070d26277c05a8ed9138a272c0ea89d90922192204ec4eb0139090e24a8664846b0d1c13e41ff86a215fa0e3c4ff1fa1070e2b29088836f2d040db40ad815a192a069c0d30f4d06e6306837283670f6c52a41ab82da01720d4c2a50bc90626152807682970a940dc40a381461d5a08fc4e904f5003e760800e82370b740ff410d8c1a06ea003c10d2096046c4fb8007023e2c2c4de411f814228dc42e84690291046e086814b02362c2c003411b89fa02840c484fd0cce26da087c11f1ca9000e27e81bd010e0d3c27280cb16861cb4572908b021e046c0018ad483330d1c0d4414b800e2c2c82581c7021b001c58580a1209604340a588ff125244746f1846909ba013a0b5cda11b3a0e520a5c007161604340cc814b09fa2d9c39f8d9d02d615420ccc10d209602840cc416b8d7a1cfa0a5c00716161294086904b014205ac0d5834b0cfe23e408e814a8357001c82580a111c2239c7e287751b3a0da47b98b57061a0dac027862f02b6203a0b5c4e511d623f4493834b02d506a6272816b823a05aa0ccc8f9049a2382086c0071616001c086848f0332021438880f7061a06ca0ccc1a9014204348258f6f0356126c2568a1b113e0522020c041033106ce0428041158d06ae2568a72823f0c7c08f41a9894a04320b5c4fd0d0a1452086d04b000e0dac086815b061a0384323833b063a0bac317816b09ce2bda0cac9cf0f7e3d020b5c0a102d60bf4414416b9412281c7a0861b0ef61a3c1c541599abe064208fc0d91e6104360038b0b20960284273810d023e09340ac816b1441056630e82fd1f59047e050904b021a139c08f89ad0e9e279a08fc0a12096001c086811f135e3f143ba8da11b3a0c341b58647063a2d5c0ca81c2823f02848258159021a176c27381a9087613e430f836922be18d43c187870f121e3408f87231bd61bc42278fd108ce3eac0a38528835313e482584d8821b139c0b681a9069604340d58a0910f60da4133410d941613f408641ab89f20ac20d4c1ab134d056605084e7209606a40d984fd02b208be28a8dd70e81056682580a10352056434889ea82b3412c05081a902b206ce0d981f18d2228920d9c24d0d2226ca0d4c4e7035213f40d9834b0a2a1d046d28f411b7629f20d9c4e70357273c4e8834d0ae506a65078a0b141216c430d84f90ca10656060862f077613320c4c349056105ae27e83fe82b3)) (q (ReplayFast.packedGroup 6 0x18c494405ba0962c2c03480a106b204ac5d78611008e0d0c001805a8177000c4a240a780062a32050c0031259024e0018a7a80d3412c03440839eaa2512034cb210126020c7a980688127024c4fe83671ee61e1c6d28f551425024e49984eb0e9d020e585808280b7240c001805b1289020e0018a170692187402bc05709d62a32034c06911ee241447f84ff0a8e2d0a034c06901062464797891d010f04243a9408380d2020c78e8f2f013204242808693069201dc4a3812f121d020e034893309d624e42798de300ee1df408486d50ee606d404c835b2052242c113873a80ef10ec24a87c480d3000c30e894d128a3d5424a877b0d1e14ea02ac0030cbd011e00189368027036474e867b01a633f2001c00303b20282003c29d066e0542001c013008e000c0a98083000e13ec02a8155008e000c0498a7880ab011c001809300aa020c0098153130d000e0018c41008d000e003808309f6000c053800309f601a40038083002605548528a7d000e13ec0aa834f09d2066c041801304b6032c396811102162b540438775089228da001c4fb00d2001c274804700aa020c009898b0fb225841b4834f00064294239844912d901a6003808309f60d3c03b8069141e281408f81db02f501de041804700aa26044c580ef12c101a600384e9008e0154041801302e20da43898a6d0cf6455439040078106001c00980690176011a034c0070106011c4ea8247139601a457c89a680d3001c04184e7008e01544aa871313a201dc03440bb8126054c4e84069800e020c1b482490e41011e0418069008e24a2034c0bb09f6020c4948155018601a2023c083094e124402380688187020c05d80470026389c2a188f88177001c4738083818a020c05d80c30962093446c40c5810601540098511057e19ec0e140c3800e1ec2043cda10189020e27d8162800f030c00380831f52021c0d584e70d2639e417740c381063ea40438007035629ac25382ab1cf2041a041c08309ce021c00381ab11f224a41b48713094e382c2a2804e810f05cc00340838396004a02ec19f02560c2c225843880870d6c0cf80df0baa08a41b884c31bbe07e4021808304a5001e00380551f5201740ab8fa900aa139c17290f1118e263a003c00700d213ec1a4817e800f004c00380470b7202ec0438fb1029623e2043c013000e16e40cf85110cee011c27c80070936139c28a873f1672021a05dc469008d021e0098d9d1b72457c47c4047800e01543574013808e06ec04384fb16ba021c0238013017606ec1cf89c6810f004c05d80470376412c39e89528027011c0438011002602ec0dd84e70e2e069205dc0c306ce13ec02381bb01ba004457c911d0176013c0868ff70d6e1ae46ce87410cde14542e3903521f904361cf88ec81bb030c1b384fb008e06ec08680dd07de171c3ca87870f1a1e3c35c86f10df23fdc2e288c113b10376061836709f6011c0dd84b101b90436061816d06ce13ec02381bb02de049c06ec16d055a139c17b40c38186021c02381bb15f207ac04380c3008e2be488e80dc8187021c1b380470376030c08683ef0b8e1e543c38da51eaa263c4048958821b011c0dd808703d6030e1b380550382001a05dc04708d206ea043c0870022011a043c04709ce05bc00982e511a9011e0618055008e021c0f983da810f021c27d8047018606a405d817303a902ee7d480bb141228142538343020f1d9c3e740bb9f52139c1b3839f054e284a043c047018606a402a896106ce13ec4b382631eaa231c4b487750476137a023c0c3008e139c1b4808717360f6c1cf834914be1a2435c8da5173e198c3b389c6810f015404380551f5225d4077897f00aa024c4bd83db0d121a6c4bc408792a60f6c02a89790562066484d897b045a1af435b4047818606a4023808709fa0554273871301760c5453c40bb89ce1c4c7fb81130d723bc4344857c810f13f402a81a90176024c0838985130e06f40438394820f024c02a8ddd020d02ee02a81a90176262c4c287d9000502ee02a8ddd0176041e3f38148808f030c0d48047020e139c38984fd021a08f44e7818913a1043627383651f52022480e85a9021a39e43e78663094e2d64535410d89ce1c4c1a4839f07aa198c26e8a8a820f030c02381a9047a139c08389d5028e273a083c4e70e263ea4094834314e2051c53540478352011c049810700aa06a44aa8fa9021a2602083c0550692041c27380551f5202242d486631b4a2d643448990808f051402a8955008e3ea44c0414580aa0d2405d8129020f2564083895a8253139c02a8fa9011216a43318da516b21a2409440bb80aa051405d4147894e1922094c51115262a2c1ce86988187030c09483db028e07ce0b9895e828f030c1ed827d000d030e09480c3028e06a40f984fb0432055447f4219855e25820f9c94f02e6269a0e0c27b0d5d05ce27384fb0e4d030e0948147081a013c87c84e709ea030c1b3819f1c16171c0b94147887a001a094c14702520f6c48e8ddd11c904a60e080070251070627384b30d5d06262e2850b075905ce285821921be10920a5c4e70f21051e06182a903e64074094c129009e0da427381270e4104a600380a108d204a206ec36704e6001a061c4fb0186241447b8b430f1a1bc406e86af000e23342e288fe81bb030c27d890511ee2d0c3c686f10af2) (ReplayFast.packedGroup 6 0x3fb44de819303aa254408b89bf00ee064a0eac15313463d440ea4193937a064c4dc81531346018c7f689be832707540a989a3136e064c4df84ff1d6e04f431a83890ce2270c189815313462d0c18743138f1237ac3b789bc861f072c4da419382a63fb44d14153937a075418789c3069626e40a9895115b2018c3ba89bf02b6367425b8f5d16ae18bc0c9430f82a625441ac83130676140c1af89b9069226dc7d8830f136a2d0c3c48deb06ea26fc4de8599038e042409e836e86eb07540a9895106e7141425b8f9886bf0d0c1acc36903aa13c40a989511eba26fc7b987871b4a3d044de404181d601020a9c35906d2075482e89bf096a054a1acc35920ba26fa1acc1d5137a0d644dc834b138626ec1af85930c56186c27583730b522d7c32e4373937a05b40ea84f1173a105c1ae8e4d008a159c7598ac50aba26dc08b8c4e86bf141c0ea435986c2122c4de434b937a186c0ea867119ca0e2431443338a0a19c442d433182e61a440dd42a388ea111212cc4f10c2a2e72129c52d0a6d03a60d080e8845b0cc41998321013e16a412984d483db1254158412b897e100c19e8392819f0a647da812b16820d6406741838606011a0aac16d0649053e019868c822315742b18600814719f4051410d891217742f385ef1b1d03260868156814716841118cdc80ff18ac1ae400f814602d4116879d00423df403c807f05b605542988539054616740c180c9029e3f0c0078df104460cf43398d908193028c7be82db02aa110c32c80b51fc21e74010822d0306138403c82a3019214fc29c807d0792397c08883531cb60e1a0c1c53100fe133c0f641558f3a05547be807f0f3a02d4296818303db3acc20c41839efa01fc116852d03da01e405a807d0146134412c811106a609441968327070e03260c180c884b30f1434a8585206505562dd80b502aa106a116c0b501ee028c05a808500fe0b6c1168f87083213440a6910684ab0d0c7c0422d816a106c3bb81559e0a095208fc35f150208b40aa8a0f0696275412c811f14e10d7e0aa8fed141d0d2e1a5851913150d2e11681551ea2283a001c00321890d1e0018784867f000c3bc42238006088a19ec00321a90cde00190b2864b000c822431f800625c218ac0030f810bde001892085e3000c51842ef8006280a172c00312f90b76001843285b3000c46442d58006253215fc00315310ace0018a228563000c4cd42af80062982156c00314950aae0018a9a8553000c51342a7800627b214ec003152109f60018a1e84f7000c4d8427380062832131c003142d096e0018a2a849b000c481424b8006264a124c0031511091e0018a948487000c51d423d8006262211dc00314dd08b60018a828433000c4d04215800625720fcc003132d07ce001891283d7000c4fc41db8006290a0ecc0031499075600189c08383000c4ee41bd800627920ddc00313a506d600189e88357000c47841a9800610da0d2c0030861066600188dc832b000c4e44189800629920bfc00314cd05ee0018a5a82e7000c4f8417180062a920b7c0031155058e001893e82af000c53a415582aa2a040ab89d51e5a29f20aac15702aa27520abc92f02ae3ea4538415780062a0c27987a91cf505560018a830a0a29f48278f3f13161dd425b8b6109a23d720a9c5030a69052e0a5821504362aca0a5cac104262e120a3c3630f3d02a677280a90761038e16a8fdb06361bec07140258cb2196c01241458abe166a098c06507910446001802913ba2a440018a6f1b961d6c3bd4081810208d2086c00313ca377454c4029800600a4086811114fe27b417c8dcb0f021be47178131144e183453241119ea200a4086811121620d8c17c89e705162ba2088c363141627444438274821b04340148003028a044427f824313d10516001836313a61edc7b9410d9ea200a4590833f028a066c0b683630c6a13fc7b980630f0e1e3435c8da5115e1b1c6d5810d0215051619f89a70c6a0652097c0850b4104a687b89e0824f13c43e540298052176c33a8291194104361a784ef06c604a2014c10d024e174451c812f0052282a097ca791e821dd45ac8e0314a5049e31a8127025e269c1a18194825f05b41a083631ee61e1c0cd88af0f1a1b1c35c84ff0c6a13bc0318a09025312bc7a741278052018c51b411f80c629f2086c10d06c6047c85789be823f13fc1218111137904362b7810c82230d8c850410d85f22c844f781c51545042e30e82d8820f14147cc40ef8006115454640df800618a43c540818006020206ec0030dc61b4c496824b1225035e001830305fa29ba065c003083d030e58580868107000c041892c810f016c279805d800a3d74027405b800618a486a867719c9015e00190e6800b001406b800506b2016c114805c800b016c02b800506da3cbc730818d18e50016002808701850016349805b000a021c5028e7906d23dcc3c38da50b95021e5858b2100ae3d4404386350c3a1a4c50989f5092a13ac17e85de810f016c02b80870c3a457c3c38da51c4616a43c4868f0c6a13cc70c848f0ca6164476e40c580c62892043c67521b9015e001892d16162c84001834900b618740028057142d01a61b1873480b701a402d8fcb0196031412c8f2f13f6021c52840cb80b63f2c03480c504b23cbc08488f912520d942cc40c580b63f2c03489250187)))) (q (q (ReplayFast.packedGroup 6 0x6f408384b712ae26ac4f0861b091e04a44eb877b1b4a052435986e50d1e073417989cd04de195c1a4809302f9052609489d71fda06f408384b712ae26ac1b589e10eea369479181cd0526273417f8f68820f041c0de41439e4e2732099c4ff0c6a0c14034412986c60c0c094412d93ae413c5424115834e09bc81e411392ca2d4450d40ff822a06546e5877f070203fc1d182e481ff04b408a81951b961dd46ce836b0ef61c941868647063a044c1778b1d16ae03fc0c4411396ca044a096c115032a05ec1af90ae822b0bdc7d4815e822706243d082ae811b044c22c808d049a06ac18a811502920282089c133025a06ac02783890226028208ac115026702ec0c180470356126437a86b9025a32ac824831306160662096c67703560234126811501420c54095cb1d02910456046824d027606aa07fc15b1e4102360d580ff008e0d040c1808d00d218d439c4113859202ea07fc113014206ac2778de30eea367407f81ca82270c246cc40ffa05e1ce2076c3510e3d0366277827901fd03561a787c706f1033e1a1834d03b5032e32086f2811b13fc39c40818196023408f8081048e0be418b40cb811a047c040836b18e605cc6ee8170811b0254040808d02e6033c06c408d9e4e091c14c808101da096c1b0808d01aa032c10c850321162b945ab866f027a18bc3ae8ef902fe0c6c1308b53179d03b604a81b901b3023410c40cb8f0e367406540d58d863684065cb5304ea0d5c0ec4081838a020412382d904b6025433c808d04320c2c08f80cb005205cc22c81488197015c1a3828b025a0762040c30d01020862049c21b05750236040824702aa071412d836121ee05c2040c081023e19cc1c440818ce60dac6fb909302e5006629884da8027006400980d90a0e3a747308ed7084d00960128230808312ec3bb8085008203d200cc08100323c9c0dd80130c5e02341398b570f0e369479f80928103023400c80cb01aa3c9c2b780ed010209ea076c019002618bc5ab87871b4a3d540da80130c5e2c6a00cc0cb00260db463982e10031032e79380ca81ab0bcc6ea80130c5e3c9c06a860d05fa09cc1218b570f0e369482f809281ab3c9c17e83070479034666781331941031664581fd18f1023606a815c8047081c78f8022802703140d3808d061a3c9c09a862901a203b4009833d022a044c04941159e4e0cf431481a7061a04d408a8c508227044c62840ed81a23c9c04680c5061a315c31481a7026a0cf411e8f4905610346793808d0c5203140d3830d026a0bcc1b8838500260cf46d5877b0dca034411e82b1046a047413b81e115e22bcc1498e1b063d034604680c500263c9c19e8dab0ef61a3c31481a7061a04d417980ed01a200ec095408181020aca076c135098a070c32b8c4d0b2e09ba009c08d061a004a062c08d061a03b4009c0d9002639847228e9d018a1d9201ec1e71cea00f407b410f857a022a076c0ed021e0dc46f0838c821f03b422e8f2706623d940a940ed81da176c33940ed81da3ea40b940ed821e04f40468b81061a3ea410a827b028603b2087cfa9011a0c341798f27042a06ec0c980ed8dba0a9a046c10f011e09b41ba837118e63c9c72a831d06420c8c1a982e905d609c43b08097071603b423e808d07220d9c121811f0b620a341bf8c63159e0b1a1b3c2fb18ca30e40f08366872308f418f870f043102363b085f701ea03cc01c80db058e0232076c26907760b6c076438b81e602ac082838389e219a21bfcc7119320844652437586e23dd2136c26d1dc50dbe475893b08a624c21b3c11302a50d7e1b1836702f50d6633b833d0b7d0d2e08a80928397072c17b420b878e082a18cd0f701750c4e02380bb062606ac08e80a08627060c0d5863d0175037e33b80de85eb0cfc65042d585ea08f207fc5c91f763f947a680ff0f0d099e1fe85a0847f08fc63a855318cd08fe2ab8555196906fe23a9108818b01941fc8eec80ef01dc551407d896e277c4f7807780ee01f428083410c6a0c0c034407d837e01f47a880c480fb01f40e2896b15a626ca03ec1a700ef08fc03b806313d501de03e8177023e2d6c0848077133908fe0e2905d018907166208094837f018c0b84095812a047c30e81c5127206fc482894709d62b643bd8725047e237c7ec8738847f06fc4828f5105a9025616a81bf120a251c04a8f5111bd02560e2893915b21dfc1c081bf120a0b54824809511e50716793811f0c3a071446f82ff037e241400888f31fda013c2508fac838b06fc482801111e60b5475b813d16ca013c3a58946837f08fc46f81c5037e2c2c47941bf837e37744a341c5837e24e413388f305f207144a34267847e237c0df82a5010d08fe11f804f028606fc17f8192847f06fc189893905aa1874152826709e63cbc084823f091e12d43148941128e332c04e85a107c2336211fce7d05a904de2208136837f06fc49c836b1e4a047a0dfc361023e0b540df88f31f9608fc46f431386c208fe18290f7128d06fe1b0823f037e0c4a11fc361215d06fe277834f023e06fc35c8da515aa198c04c823f0b52245475d8285124506fe08f86c306c21bd471782f30a0606fc09e878709da19b4491862f1d9d0c4e6fc8946861f0a44147c28d03b50a2614781db05120bc2147c283051e05ea0eac2a10de9064e27f863509420c620a9c1531346) (q (ReplayFast.packedGroup 6 0x3fe606810f1829036e76b80da81e303fc0d940db8e9a0bb206ac7010e3a050a056c6cb03e9022633e8cf881071b0c6d082a10de61cba00ec29906ae3f8411480ad1d760dc400e825080a713ac2b9404196ee074410286e6800f23fc02989f7000e282402081f080a70acc7b889ad0082014c50980131402289414385c9000e042c31485951aae14bc6ae4007811226b40418a13000e27dc0208a25059a004c500408981063ea45094083810605dc4d640838082014a003c2b31ee226b4793800714250106159804119d60222020c08301aa01041c48a1281ab035415940838566020c06ac6710111020e04180898082284a041c2f30566004c5008525091e2824159861d0ebe0ccc51040418566020c50080d513ee0a041b18041135a05dc04482031411001e1b18007215e282206ac4f1016a170420e4053944a0a44020c34306c60acc165837c800f23fc1ab8007140208a41ba826b02ea014c40b400789de0d8c1ab804112ce001c179828501aa09540a381e303ca0b142d4809915a63f8412b8a210456036c01d811b003e03c4105404185660d5c14c830b0082041c09382b2800f0a1400341578b0e44fa0aac4b7005105160a2818f1cc1052600c86a480d313fc31a8068828b0c34185805a82870f2c16e414187960e9a09fc3cb077904ee1e583b6826f0f2c0d2400187ce0002099c3e3000104b61f0800082570fac000412987ba000208ec3d90001045e1eb8000822b0f4c000411387a20002087c3cd000104361f6800082030fa400040e987c21d42014c3770051039e075879281c7060408040dd8b06051206cc34d046d032e07481c881930f7c00040c385160a1417840bd84520d4c1b683388177010c21185fe815311d41e4406180c2043a03bc077151d005e08685dd002e3262050c0791ca5024e2b18e36811b003c0084087800640f2041c5071f4d01d60e184c50c5204d419e80031899018e03a800080bb024c16a824a808f41e40e0404388120f0c00040118022011c02180bb00c61ce2021c0110306011c1268361063100467938011011a011c04381990142310c05d401180860bdc04181f3014218741138345011a0044126836500ba067418a82fd03c209fc15b820f052a16a42d985ad09ea10740f48c6b013206a406e871b0d9e1b64112408380ba020480e808c80870174040808d0106010c0f94083814218741a4808d1616066404184e30cc202ec3bd81170dca05e2041c08d014218745858199127a04240bc86e50ef6020a02ec0a1017601740cc82ff0692132202ecb0b0119001e0ea8dfe800302a40038931000e02a4445824900ba00046208a11025629a405e8a87150a04b47ce898d021212dc3aa40bd800e02a46208a1100ba3f2400040a9818602f428480a9035e3e6205ec0c9017a02a402e811500010326064805d02760002064c0bd015201740898000817b02f406580c90d720174000904f1436073453940bd9fda310435b872b018602f475b813d038e24ea065c6bf0f0202a402e8f570001032606182a5015201740a081350c523d6461e40c380ba000405481f9209e0afa054c0a9162a02a43148f5919c902f6620804e815302a405e8fed04fa05bc02e8001027604ac0ab40bd81520aac05480bd04fa3ddc02e80c8817b0174000813b163a055a054c05d000213c43388f511eba02a400980bd14ba229450e80d9153902f64ff8f730f0e0174435800081533d4447e811d00bb13d40548fa9017a017405480bd0c563984260850506d60d5437d8f2f09ea067c1c1835d1fb604dc2a48309220502f60548fa902c502a60038249017a28f40548a11110e1dd482f8a8481230c1c2644007800e032c1b18155121a024447e88870de60256145906c8123032c003890d02aa024400080e710d61dc448d409181520552003c0cb000e024446b8c431275024600382a501960d8c06190af0001001e0aa80cb124e02447e5800106ae0d0c094809506c60ddc7a88299061623f45a9800722263e6a048c0cb124e1ebc46b8133027e23f407183050122000209fc0cb06c60ddc0b2836e8267032c1a18133009d04a614885db0b42401a054c62b0151032e31580cb027e04a41b1830521ee0554278862b0a0a3e640a18a1a8253032c0ae815502922592065c15d06c6032c094817713060be487b8994825305540ae87e3000204a404840cb82aa04fc282830501963c5a0aec15506e604fa0aac16302ba09f41b0830302a90576368836306ee0c940aad0f7057d038e1b180e321ee05dc49d40e3860a05dc46b40a99dca141c279819f02aa038c0544155878202a20a4c4f10bea050e0d08b990da211dc260414182123cbc137413f86060d8c0a190f7152d02461a1836306f61bcc6ce8fb90a06368461386a10dea369435c90f7207a13bc56e8dab215e2b542a78613005e12a41048141027e024431985a508a1050e31a84ff06060d0c03441299b5e05dc08ec53d0001024e18082fb0475000e0018215047a0474158400380060d2c0dd40018252275c0a1809313c600044ab849713c100060de80011ea226aa000c09313c60da48af905d0f0e36744ab8da513c2024c4f18635000200642cc888f1e8237c408489cd06762eba049c12913ae06f44f084eb0c3613c40498f410cba378c19d85a9139a0a641848417020f3c1478040939fda) (ReplayFast.packedGroup 6 0xc2c180231e122c2c18681fb1cde0562011c0070cfa000c06e802b02da160c3838e6f0b360cfc62e855d01122ffc6a48d45042e00b469f82e11ac500760018583000e0cfc2ce855d0285000e00e80030be23c9c00380030abe19f40118e3321a20bd2001c003000e19e40628ca08007008c34991651e4e000a011c0070ce6008c00380ee8057001c09780108047001c1c48054803b001c339802a8013028426680cd080d001e0038f270012007408a800706d60044009830d01420e1c18e8023019a101c0a682c2804703cc13482c2803b002400880d3004601d409a8b070076033403d400980b6001e003803d0496002433b80d904c60044650905d053a10a400e403d8012001c06c8263019e008c14e8053014d008e008806d004500260048f27011a001c088901d0079002604680090006016e7d48010801302340038325049619dc003823b212600f41ad8011016218742ed8b910362029c31484e3021212ac04e8c2d1b1203a4085400786ee19dc00385ff0c02171c2d48009064a0d0c1b1837b0f3641e2004c3770022016c034801101b200f4004802880d30044003802309720214863402f8c0203d405d80f6800f001c1a180d9005e0aa41818068805f0c0c017405b836e016a017c50306ee0d0c33b836300220dec83c86f30b8e36842fe8ae50b520304039846b0079001e1bb83430cee0d8c2ed8007171a2e3c6a8810701c20c941bc86f31b3a048c01781391a923a8c06184751aa504e6087811d1a8a0cac5ff412388b20efc09b8d490e3238ac09d85750aee19aa070c0110046056c18580e0820f0ddc33b8056800f0ddc00886770852007480e800681df044c650406d960e033403640df9d26032601f813880ff13c428380d3100601fc05540c39aa203246a2409186e6008e01180c3028a0244077809701bd03be01180c3020e0514048807902b60b0c19380ef01bf0b6c14d80de820f0514048832d053e0b6c077c0a51f1d030e011814502b60dac09180108123060c84340238022008c18680c30a16056c784902b0c8e18a419e8323045e11e423880f70822021a011c011001e19dc048830b0c52004419e8c251ac2044c011821308523c6c6904091818619dc315815b01de08bc02d8299005e3be4083832908ea0242077c05b018611c433b862b005e2cdc6a640c3829e056c0cb830b061a0044007835900ae03bc08984290185053e0ad814f032d037e0a280d701bd048e03c80130246191a0a7c30d0ced03962cf86a501c9051e74b81908273011407b4123863a0b0a088c0a7209e092a03dc07b0221045619e84bf022a051a05dc4130175045620181ed0c41044605580f6818f031c0884113861e0202088cd711af20454609410b8c3a1b3207fcbd5023a32b207ec13317b9031e063810f023a3012063cd6b0266302a04dc04701362f540968bda8137043404d40a39786045c5df409b996604cc0854095816e18a41004087810e35ec60a81151ae501be1b8874d00de399a048cbe119720454661401f80d60334092801f024604e2043c0871ada04746034087826603fa041c12917b1011e0858bd8805f13c40088091008e3c2433b802f078a020c2ff85fd0ab2167a041c091005e011c78486770106056c18580870e0e0bb2043c3c7078a0a6c31c808703ad02460238f090cee056c14d802f099e1344246863b0c7200cc36480d3010f04440a740839fae00ba023c02f099e3e9c0238707010e19dc0414087957a120420a4083805e0e240e184c5004200746a94047a0d6133c268804701060b8c26284848107133c26884c50905012e089804b1966043c65f404b825a045c656404787120c94843402f89a619cc1c4802f010216841118d671ab20c9419f8151008e0a3a017c30901450076061817b04fe076a004c3630bb60ddc15281a7000e0024017828b003900be1b1834303d60ab4063830306f5007601e8341033609d4277837d20aa2a7c37a86b9207a2b5411c86e901fa181414b87190352324a004c01106c60a9401e801d0682091413a808100121bd404a401d802200f427780d9000e0d0400e86b70de61dd481e8ad520b212646d586630212026417986110b520b3c1688f8d063600bc04082890096106a017cfd5018500760b581ea8013066c0e984ef0d72369481e8ad51b56198c084802f0136090411c861119a200ec63186e903ba03f430282970d0e1bf438c8009075606a40268d4115c215ac06682d2800f036400e80070022003c05a8ed901e200f41a083a5010d001e01e82731bba001a00ec0830022024405a801d05dd02461429000810700f400880b501e603040414047810219f414890e8807b02440a98011001e00f406c827b042a07041a183010a063c5c62280470de60a9c2e38da11c061ad45728265032903666208010812300f40e0828b200200f60ae80d9007a02041a48091036903660af803d010209ec19b821522ca0c340a9801100263c240ca81bb06ca0a0c06c8c8c82bf412c10a8fed054e3c9c0dd84970369057679381ba807b0044009819502ba054c793803c82bb0044793856e807b06ec119803d0d89000e001833d026a18a461e41478c52000c09a8c4c828735146a4811517fd044e65d8caf0226331a093c419168e38dc07b408381062b92002c005009d046e604810f181d042e6638001195d))) (q (q (ReplayFast.packedGroup 6 0x18ac02e80050016021458f8aa7021a2c9c2d3800e800b026c042876d001d000e0348003000a016c3158085007a008409880650d5a002420c80391d550086042803d030a01a4001800500b6007c0498f0500ea1074044809700be175458880ca803f016c00b804a8013019477686ad01aa106403d85c101cd000e001807900b601a4016400381ee02bc02d8021007603d431580690006108c1c7805d010a00242fd801f00ae068c20984e1020a064402080288007016c001802b1e0a037c011c02318d500ae02d8043002f02143b68088802b005c08e810d197d002e01d8015081e3e1c006800b037d008e08c8bf90436352a00cc1570045003e02e842b0111001e36d80888003022403a80010e1a0b9a000c00700023b34017847b0031001e0008ecd005e11ec0b48161001e00ac0b38069003a3c1409e8063119a140c1b480070582232c07688d506060302003c8d901023d0c46a80071bf1003e07180490172003a015c0a30056312408e8c4a805f13040008ecd030e3c145e9400f9f0e003a015c0a301860434623402397063a14556807b1c9200ec223401d80023b3407b80451d6614c472480f50c56019c3d2809c80030074021847b000213040018046803b00040c28e8900721cc40c2806108f6012a000c683008611ec02784810c6a000200ccbd9002f2f6c08b8bd68007000c01a801700d2016c00c802300d6016c017806d007a0072011c0c91d65007607a80f70c56010c0578269003e064200cc003002e00d403485310a5a007407b80f5005e00f400c80230066105a011c56304d23e542fd401d8a5a000c02d8069026200740254003806a005c03f802300d2016c06f802b03160614072855b20fe157c01b80030ec605241174037816e34346b282111a8500ae02d80690122037c01b401780b6168401a80170c8e0dac009831d0056016403c8185058500ae323806900b603247598019045e061413480f6802f00d402d80771e0a03242b38f87003a03dc07a8017013202cc05282690056064489c9103024901de01a806900b60164035c18501750166034805b01ee03d4021874d00d60f242c5826905d900de01180fe806b0c340c780f7015e02d402d80351e0a3ecc0504035831e03dc05a803b01ea016c31580350b52104c04f80370b42010c12980a8806f00d402d818f01ee104c0348029012217cc0444029831e06345ad805b00d2010c3a6830b0052025201ac18f01ee02bc0c68b5b013203d4034805b01423a4c00b830b005200ac2fd870d012900ae034802900ee01f408f81ad1525008e01183a10141008e02d812d02660e8431580690b52027c01d802301ee03d401580910e9a01ac77683c908422fec5f880ab183a15b412f81050bce02c40d48059015a1c62015c02301ee016c099810f074205b40158087006e2efc01a83ab089a1c0c35480a7030e2f1c07d8121054a0ad40f78be6814f2efc07a80f702da06446008067066a03e4055403780b6008c1d0802b010e04cc087818d18020e840218559010a029c32180c48057008c1d0804301ee02d42b880848047016c1d080690045005e01b85e90bda005c5fd811d1d36351a00ec02b003900de0668037019e031a066c037019a302c609811718350336066810d023a35f2066cd7f025235e201bc037019a03f460940cd806e04cc66440379656033406880d3001e028402280d51d2600da06ac0a1007611d400a40d397722e942ae821e806f00dc6bf40d1819a301460d80cf8aba0ecc00740cd819a30140678c190202304a067c0cf08de2b0c595809c819f2b0c5958014819b04346644015801e02740228eb30a6214b400a84448147028c5e040558b02015434f8ea30141031608d8133023a35ba061c129022e2f02060c3410d4102ee06d804a81632f245e2812d179502a603580a8814f17e42d140919d5a0e3c07a408d81220efc034815b011a4502001c15500050106020800281430744001409d8706000a04bc259000502367af800280fb01f400140898a4e000a042cc5700050206797800280ff33ac001407b8eca000a03ace45000501ce373800280db14740014069896e000a02ec5070005016e25d800280af19c400140558a4a000a029c523000501362908002807b147c001403b89e2000a01bc12b1b15008e0168065004500ae001807f005500b60018e61003a1b9c01180eb1dda1d92015c00309e2200c373841d01923e1a011c00309e210640758e44803b000c27886ad1c8a03ac09340119cc2000a000c0110002305c0968c20800300040998d82802335dc604810d1ae9003e5ce8002800f233c14588d48007000c00380810ce60342001c0070ce6001c00185830b3615742a585a101ba003c6318d45006e050406a8d50801f003c0038081050e07fc008801301e1003e0078007003a008c02e90108047007400780030b06001c192859b0cfa34fc12e8112803b00740118007000619dc2c180dd1b7a32845d68112803b000c2c182df000e455c33b808122e207ec383833f05c2013400e8d491ac231746b180dd0b3636f42bb860308ca318c2a58d5b027e073c2d5848680470c44007c0110046004c015830b001e001c33e811300ad00ae00380030b06008c2cd81f7002200ac83f8097024900ae00380110006008c009867d01ba00ac06b8d3f1a0a084c60140238056) (ReplayFast.packedGroup 4 0x11d43a683f90046110c305823f0b6a176c15c8137004e1c6c37f8141191e2f541108cb2801b02842e185610b7a14c42d4809f00761064002858f002a005c383807105ae00241b88001003a006c0068e8b00320274081801f017e004c33a85ea803f020410e8310803b000405085a9013e00ec20c80050b1e005c0048071015640dc00c82a3013900660a583e518c608841cd401780aa3bcc77b85590141005600280151d460054002858f014215641fb8010802b00245e9803b000a01c400784190072000400883f90115003e1fa803f001700040454009800a08340034005800a01d2003c0a1040a01ca001c74d00ea09c404440018002000c33a808480030c34047830d0022016c046806d0c5600540058001030a003a000c003011a004402d830d00da18ac00a800b000200240038e3680130234008805b061a01b431580150016051c004400b80321d34197800a802b004403680150002016c0468003002e0614871801d026201cc2c3824e803b007c00840178b42026a00ac30d002a004402d80030b42007475881910002409440a4015800200440c5818101ea3ac438380058e1a0222000c6470022016c0468005061a0db418e806f00010016008805b0b42000e008800300d2016c002800f802e002603a8089002a331c0418dfa800b)) (q (ReplayFast.packedGroup 3 0x1c032803900160fe402640078012000c0038bcc801300ec050800500ba16042ac83f7009900160448001001202847438004801302140448011001217dc1334009802201d400080090006077a004c03b0062024c20e400580ea00ec20c80310085000e00280710006068c02880ab0459000e01d805d009a0014038800d001e163c00b80090e0e00ec1f8801908ea000a006c0050b1e005416b870706e2017401d80a10b52027c026800d0b1a014c0098057017a0e142da8024802700ec02e8053000a163c0508013006619d2009c03b00ba001400a858f002e013400080a10b52027c006858d013a0c443838db90012) (ReplayFast.packedGroup 1 0x5d000a001c751803b00020fc40264001800218ac00280070006017401d804d0012130478287e908e90026032800e800f001402e803b0832))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24196 : (runProg 6 (evenMask 217) (s24196,get4 s24196 0) p24196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h62 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s24196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4132,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z992 20),(R Z5228 u106 106),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1860,Z6830,Z1860,Z1860⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z180,(R Z4444 u106 106),Z180,Z180⟩,⟨Z1203,Z5639,Z1203,Z1203⟩,⟨Z2235,(R (R Z7417 u16 16) u80 80),Z2235,Z2235⟩,Z3319⟩,⟨⟨(R u65 Z434 65),(R Z4778 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1430 20),Z6286,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2395 45),Z7519,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3635⟩,⟨⟨Z595,Z4980,Z595,Z595⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6468 u88 88),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),(R Z7804 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4172,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1008 20),(R Z5292 u106 106),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u103 Z2021 103),Z6872,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u62 Z2964 62)⟩,⟨⟨Z275,(R Z4563 u106 106),Z275,Z275⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5838 u106 106),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u60 Z2252 60),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3375⟩,⟨⟨Z483,(R Z4821 u8 8),Z483,Z483⟩,⟨(R u93 Z1487 93),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7565 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3707⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5047,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1712,Z6546,Z1712,Z1712⟩,(R (R Z2679 u84 84) u124 124),(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4227 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z5458,Z1114,Z1114⟩,⟨(R u109 Z2122 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3055 60)⟩,⟨⟨Z300,(R Z4660 u106 106),Z300,Z300⟩,⟨Z1345,Z6008,Z1345,Z1345⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7459 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3460⟩,⟨⟨Z517,(R Z4864 u8 8),Z517,Z517⟩,⟨(R u29 Z1503 29),Z6358,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2516 113),(R (R Z7644 u88 88) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3759⟩,⟨⟨(R Z748 u16 16),Z5097,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1797 103),(R Z6756 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u102 Z2776 102),(R Z4029 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4348,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,(R Z5567 u106 106),Z1158,Z1158⟩,⟨Z2199,(R (R Z7398 u16 16) u80 80),Z2199,Z2199⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z343,(R Z4751 u8 8),Z343,Z343⟩,⟨(R u91 Z1395 91),Z6156,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z7484 u16 16) u80 80),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,Z3561⟩,⟨⟨(R u91 Z554 91),Z4924,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1556 29),Z6422,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3829⟩,⟨⟨(R u20 Z894 20),(R Z5150 u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1830,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1830,Z1830⟩,Z2844,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4146,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z996 20),(R Z5240 u106 106),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1867 u104 104),Z6846,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z190 u84 84),Z4451,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1210,Z5712,Z1210,Z1210⟩,⟨Z2239,(R (R Z7421 u16 16) u80 80),Z2239,Z2239⟩,Z3325⟩,⟨⟨Z459,(R Z4800 u8 8),Z459,Z459⟩,⟨(R u91 Z1440 91),(R (R Z6298 u16 16) u80 80),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2412 109),Z7524,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3644⟩,⟨⟨Z605,Z4986,Z605,Z605⟩,⟨(R Z1654 u88 88),(R Z6482 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2614 113),(R (R Z7816 u64 64) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4194,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z5299,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R Z6933 u16 16) u80 80),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨(R u102 Z282 102),Z4568,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1310,Z5974,Z1310,Z1310⟩,⟨(R u60 Z2256 60),(R (R Z7442 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3417⟩,⟨⟨Z496,(R (R Z4831 u8 8) u106 106),Z496,Z496⟩,⟨(R u93 Z1491 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),(R (R Z7577 u64 64) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3715⟩,⟨⟨(R Z694 u16 16),Z5062,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1736,Z6578,Z1736,Z1736⟩,Z2734,(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4235,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R Z5490 u106 106),Z1128,Z1128⟩,⟨Z2151,Z7259,Z2151,Z2151⟩,(R u60 Z3062 60)⟩,⟨⟨Z328,Z4693,Z328,Z328⟩,⟨Z1353,Z6024,Z1353,Z1353⟩,⟨(R u45 Z2298 45),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3467⟩,⟨⟨(R Z536 u27 27),(R Z4889 u8 8),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6380,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2521 113),(R (R Z7659 u64 64) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3764⟩,⟨⟨(R Z773 u80 80),Z5110,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1815,(R Z6771 u104 104),Z1815,Z1815⟩,(R u63 Z2796 63),(R Z4035 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4379,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1172,Z5598,Z1172,Z1172⟩,⟨Z2211,(R (R Z7402 u16 16) u80 80),Z2211,Z2211⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z347,(R Z4757 u8 8),Z347,Z347⟩,⟨(R u91 Z1408 91),Z6184,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 Z2333 45),Z7490,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3589⟩,⟨⟨(R u91 Z558 91),Z4931,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6434,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2557 113),(R Z7731 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3859⟩,⟨⟨(R Z931 u84 84),(R Z5173 u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1835,Z6803,Z1835,Z1835⟩,Z2852,(R Z4094 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4162 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1000 20),Z5258,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u102 Z1968 102),(R Z6857 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2946⟩,⟨⟨(R u1 Z195 1),(R Z4526 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1219 20),Z5738,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2243,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2243,Z2243⟩,Z3335⟩,⟨⟨Z470,(R Z4807 u8 8),Z470,Z470⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z6306 u16 16) u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2435,Z7533,Z2435,Z2435⟩,Z3651⟩,⟨⟨(R Z612 u80 80),Z5006,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6498,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2628,(R Z7841 u64 64),Z2628,Z2628⟩,(R Z3974 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4203,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z5426,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2051 u38 38) u39 39),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z287,(R Z4649 u106 106),Z287,Z287⟩,⟨Z1322,(R Z5982 u88 88),Z1322,Z1322⟩,⟨(R u60 Z2261 60),(R (R Z7446 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3433⟩,⟨⟨Z506,(R Z4849 u8 8),Z506,Z506⟩,⟨(R u93 Z1495 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),(R Z7631 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3722⟩,⟨⟨(R Z718 u80 80),Z5068,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u102 Z1757 102),(R Z6606 u104 104),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u62 Z2749 62),(R Z4011 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4316,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1142 u88 88),(R Z5514 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2158,(R Z7291 u64 64),Z2158,Z2158⟩,(R u60 Z3072 60)⟩,⟨⟨Z332,(R Z4737 u8 8),Z332,Z332⟩,⟨Z1357,Z6050,Z1357,Z1357⟩,⟨(R u109 Z2314 109),(R (R Z7468 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3527⟩,⟨⟨Z543,Z4906,Z543,Z543⟩,⟨(R u93 Z1527 93),(R Z6398 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3773⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5121,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1821,Z1821⟩,(R u103 Z2816 103),Z4054⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4425,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,Z5604,Z1193,Z1193⟩,⟨Z2218,(R (R Z7406 u16 16) u80 80),Z2218,Z2218⟩,Z3310⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4763 u8 8),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u91 Z1412 91),Z6222,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z7501 u88 88),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3613⟩,⟨⟨Z568,Z4961,Z568,Z568⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6444,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2578 49),(R Z7743 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3866⟩,⟨⟨Z936,Z5183,Z936,Z936⟩,⟨Z1846,Z6812,Z1846,Z1846⟩,(R Z2862 u64 64),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4167,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1004 20),Z5264,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z6864,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z247,Z4532,Z247,Z247⟩,⟨(R u93 (R u91 Z1281 91) 93),(R Z5769 u106 106),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2247,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2247,Z2247⟩,Z3352⟩,⟨⟨Z476,(R Z4815 u8 8),Z476,Z476⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6313 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7546,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3689⟩,⟨⟨(R Z617 u80 80),(R Z5036 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6512,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2675 u124 124),(R Z3979 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4212,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z5437,Z1105,Z1105⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z7191 u16 16) u80 80),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R u91 Z3041 91)⟩,⟨⟨(R u102 Z291 102),(R Z4655 u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1330,(R Z5998 u104 104),Z1330,Z1330⟩,⟨Z2277,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2277,Z2277⟩,Z3452⟩,⟨⟨(R Z510 u106 106),(R Z4855 u8 8),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1499 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),(R Z7638 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3739⟩,⟨⟨Z722,Z5091,Z722,Z722⟩,⟨(R Z1787 u39 39),Z6656,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2764,(R (R Z4024 u8 8) u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4328,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1147 u88 88),(R Z5535 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2189,(R (R Z7305 u16 16) u80 80),Z2189,Z2189⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u103 Z336 103),(R (R Z4744 u8 8) u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u91 Z1390 91),Z6114,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u109 Z2320 109),(R (R Z7476 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3538⟩,⟨⟨Z547,(R Z4914 u106 106),Z547,Z547⟩,⟨(R u93 Z1532 93),Z6414,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2549 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3818⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1825,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1825,Z1825⟩,(R Z2835 u127 127),Z4069⟩⟩,⟨⟨⟨Z172,Z4431,Z172,Z172⟩,⟨(R Z1197 u88 88),(R Z5632 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2223,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2223,Z2223⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z406,(R Z4771 u8 8),Z406,Z406⟩,⟨(R u60 Z1426 60),Z6242,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2383 45),(R (R Z7511 u64 64) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3619⟩,⟨⟨Z580,(R Z4972 u106 106),Z580,Z580⟩,⟨(R Z1628 u64 64),(R Z6458 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2591 49),(R Z7771 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3875⟩,⟨⟨(R u91 Z980 91),Z5217,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1853,(R (R Z6821 u88 88) u104 104),Z1853,Z1853⟩,Z2877,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4134,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z993 20),Z5230,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1864,(R Z6838 u64 64),Z1864,Z1864⟩,(R u49 Z2895 49)⟩,⟨⟨Z182,Z4445,Z182,Z182⟩,⟨Z1205,Z5643,Z1205,Z1205⟩,⟨Z2236,(R (R Z7418 u16 16) u80 80),Z2236,Z2236⟩,Z3320⟩,⟨⟨(R u65 Z441 65),(R Z4779 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6288,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7520,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3637⟩,⟨⟨Z599,Z4981,Z599,Z599⟩,⟨Z1639,(R Z6470 u88 88),Z1639,Z1639⟩,⟨(R u113 Z2605 113),(R Z7806 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4174,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1009 20),(R Z5293 u106 106),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u103 Z2022 103),(R Z6873 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u62 Z2965 62)⟩,⟨⟨Z276,(R Z4564 u106 106),Z276,Z276⟩,⟨(R u93 Z1299 93),(R Z5839 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2253,(R (R Z7438 u16 16) u80 80),Z2253,Z2253⟩,Z3382⟩,⟨⟨Z486,(R Z4822 u8 8),Z486,Z486⟩,⟨(R u93 Z1488 93),(R (R Z6321 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7567 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3708⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5058,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1733 u38 38),Z6548,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R (R Z2680 u84 84) u124 124),(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4228 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1116,Z5459,Z1116,Z1116⟩,⟨(R u109 Z2128 109),(R Z7203 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3056 60)⟩,⟨⟨Z314,Z4675,Z314,Z314⟩,⟨Z1346,Z6012,Z1346,Z1346⟩,⟨(R Z2293 u124 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3462⟩,⟨⟨Z519,(R (R Z4883 u8 8) u106 106),Z519,Z519⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6366,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2517 113),(R Z7649 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3760⟩,⟨⟨Z750,Z5098,Z750,Z750⟩,⟨Z1800,Z6758,Z1800,Z1800⟩,(R u102 Z2779 102),(R Z4031 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4350,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1164,(R Z5568 u106 106),Z1164,Z1164⟩,⟨Z2205,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2205,Z2205⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u103 Z344 103),(R Z4753 u8 8),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u91 Z1396 91),Z6158,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2329,(R (R Z7486 u16 16) u80 80),Z2329,Z2329⟩,Z3564⟩,⟨⟨(R u91 Z555 91),Z4926,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6424,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2554 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3830⟩,⟨⟨Z926,Z5151,Z926,Z926⟩,⟨Z1831,(R Z6794 u88 88),Z1831,Z1831⟩,Z2846,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4147,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z997 20),Z5241,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1869 u104 104),Z6851,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z191 u84 84),Z4513,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z1212 20),(R Z5732 u106 106),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2240,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2240,Z2240⟩,Z3327⟩,⟨⟨Z460,(R Z4802 u8 8),Z460,Z460⟩,⟨(R u91 Z1442 91),(R (R Z6300 u16 16) u80 80),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7525,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3645⟩,⟨⟨Z606,Z4987,Z606,Z606⟩,⟨(R Z1655 u80 80),(R Z6484 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2615 113),Z7818,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4196,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),Z5303,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R Z6944 u16 16) u80 80),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨Z284,Z4569,Z284,Z284⟩,⟨Z1311,Z5976,Z1311,Z1311⟩,⟨(R u60 Z2258 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3422⟩,⟨⟨Z497,(R Z4832 u8 8),Z497,Z497⟩,⟨(R u93 Z1492 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z7582,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3716⟩,⟨⟨(R Z695 u16 16),Z5063,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1737 u38 38),Z6580,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u62 Z2736 62),(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4239,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,Z5494,Z1138,Z1138⟩,⟨Z2152,(R Z7266 u104 104),Z2152,Z2152⟩,(R u60 Z3066 60)⟩,⟨⟨Z329,(R Z4733 u8 8),Z329,Z329⟩,⟨Z1354,(R Z6026 u64 64),Z1354,Z1354⟩,⟨(R u45 Z2302 45),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3498⟩,⟨⟨Z539,(R Z4890 u8 8),Z539,Z539⟩,⟨(R u29 Z1508 29),Z6386,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,(R (R Z7661 u88 88) u104 104),Z2522,Z2522⟩,Z3767⟩,⟨⟨(R Z774 u80 80),Z5116,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1818,Z6773,Z1818,Z1818⟩,(R u63 Z2802 63),(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4380,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1186,(R Z5601 u106 106),Z1186,Z1186⟩,⟨Z2212,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2212,Z2212⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z380,(R Z4758 u8 8),Z380,Z380⟩,⟨(R u91 Z1409 91),(R Z6186 u88 88),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7494,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3591⟩,⟨⟨Z560,Z4933,Z560,Z560⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6436,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2558 113),Z7736,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3860⟩,⟨⟨(R Z932 u84 84),(R Z5174 u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1836,(R Z6805 u64 64),Z1836,Z1836⟩,Z2853,(R Z4095 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4163 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1001 20),(R Z5261 u106 106),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u102 Z1969 102),(R Z6858 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R u1 Z207 1),(R Z4527 u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1254,Z5739,Z1254,Z1254⟩,⟨Z2244,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z2244,Z2244⟩,Z3337⟩,⟨⟨Z471,(R Z4808 u8 8),Z471,Z471⟩,⟨(R u29 Z1468 29),(R (R Z6309 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2456 u64 64),Z7536,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3656⟩,⟨⟨(R Z613 u80 80),Z5007,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6500,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u60 Z2645 60),(R Z3975 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4204,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z5432,Z1095,Z1095⟩,⟨(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R Z7080 u16 16) u80 80),(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R (R Z2052 u8 8) u38 38) u39 39)⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u102 Z288 102),(R Z4650 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1323,(R Z5984 u88 88),Z1323,Z1323⟩,⟨(R u60 Z2262 60),(R (R Z7447 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3434⟩,⟨⟨(R Z507 u106 106),(R (R Z4852 u8 8) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1496 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),(R Z7633 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3733⟩,⟨⟨(R Z719 u80 80),Z5069,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1762 u106 106),(R Z6608 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u62 Z2752 62),(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4318,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1143 u88 88),Z5515,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2159,(R (R Z7293 u16 16) u80 80),Z2159,Z2159⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u103 Z333 103),(R Z4738 u8 8),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1358,(R Z6054 u88 88),Z1358,Z1358⟩,⟨(R u109 Z2316 109),(R (R Z7471 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3528⟩,⟨⟨(R u91 Z544 91),Z4907,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1528 93),(R Z6402 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),(R (R Z7672 u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3774⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5122,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1822,(R (R Z6782 u16 16) u80 80),Z1822,Z1822⟩,(R u103 Z2819 103),Z4055⟩⟩,⟨⟨⟨Z141,Z4426,Z141,Z141⟩,⟨Z1194,(R Z5610 u106 106),Z1194,Z1194⟩,⟨Z2219,(R (R Z7407 u16 16) u80 80),Z2219,Z2219⟩,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4764 u8 8),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1413,Z6224,Z1413,Z1413⟩,⟨(R u109 Z2359 109),(R Z7505 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3614⟩,⟨⟨Z569,Z4966,Z569,Z569⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z6450 u88 88),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2586 49),(R Z7745 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3868⟩,⟨⟨(R u20 Z943 20),Z5209,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1847,Z6815,Z1847,Z1847⟩,Z2867,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4168,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1005 20),(R Z5270 u106 106),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z6869,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z255,Z4535,Z255,Z255⟩,⟨(R u93 Z1286 93),Z5774,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u60 Z2248 60),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3359⟩,⟨⟨Z477,(R Z4816 u8 8),Z477,Z477⟩,⟨(R u93 Z1484 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7550,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3690⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5037 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6524,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2676 u84 84) u124 124),(R Z3982 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4215,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,Z5438,Z1107,Z1107⟩,⟨(R u45 Z2084 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u91 Z3045 91)⟩,⟨⟨(R u102 Z292 102),(R Z4656 u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1333,(R Z6000 u104 104),Z1333,Z1333⟩,⟨Z2286,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2286,Z2286⟩,Z3454⟩,⟨⟨(R Z511 u106 106),(R (R Z4861 u8 8) u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1500,Z6350,Z1500,Z1500⟩,⟨(R u113 Z2513 113),(R Z7639 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3741⟩,⟨⟨Z724,Z5092,Z724,Z724⟩,⟨(R Z1788 u39 39),Z6664,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u102 Z2770 102),(R Z4025 u8 8)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4332,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,Z5537,Z1148,Z1148⟩,⟨Z2193,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2193,Z2193⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z340,(R Z4745 u8 8),Z340,Z340⟩,⟨(R u91 Z1391 91),Z6118,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2321 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3540⟩,⟨⟨(R u91 Z548 91),Z4915,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1534 93),Z6416,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2550 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3820⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5142,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1826,(R (R Z6787 u16 16) u80 80),Z1826,Z1826⟩,Z2840,Z4070⟩⟩,⟨⟨⟨Z174,(R Z4441 u106 106),Z174,Z174⟩,⟨(R Z1198 u88 88),(R Z5633 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2224,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2224,Z2224⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u1 Z408 1),(R Z4773 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1427 20),(R Z6246 u88 88),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z7513,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3620⟩,⟨⟨Z581,Z4973,Z581,Z581⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6460 u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2600,(R Z7773 u104 104),Z2600,Z2600⟩,Z3876⟩,⟨⟨(R Z985 u84 84),Z5222,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1854,(R Z6823 u88 88),Z1854,Z1854⟩,(R (R Z2889 u88 88) u104 104),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4136,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z994 20),Z5236,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1865 u104 104),Z6843,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u49 Z2902 49)⟩,⟨⟨Z185,Z4446,Z185,Z185⟩,⟨(R u20 Z1206 20),(R Z5710 u106 106),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2237,(R (R Z7419 u16 16) u80 80),Z2237,Z2237⟩,Z3321⟩,⟨⟨(R u65 Z447 65),(R Z4780 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1432 60),(R (R Z6294 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2409 109),(R Z7521 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3639⟩,⟨⟨Z600,(R Z4984 u106 106),Z600,Z600⟩,⟨Z1645,(R Z6472 u88 88),Z1645,Z1645⟩,⟨(R u113 Z2612 113),(R (R Z7807 u64 64) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4175,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1011 20),(R Z5294 u106 106),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R Z6882 u64 64),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨(R u102 Z277 102),Z4565,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1307,(R Z5843 u106 106),Z1307,Z1307⟩,⟨(R u60 Z2254 60),(R (R Z7439 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3385⟩,⟨⟨Z488,(R Z4827 u8 8),Z488,Z488⟩,⟨(R u93 Z1489 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7572 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3710⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5059,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1734 u38 38),Z6552,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u49 Z2682 49),(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4231,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1117,(R Z5466 u106 106),Z1117,Z1117⟩,⟨(R Z2133 u106 106),Z7208,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z3060 60)⟩,⟨⟨Z317,Z4676,Z317,Z317⟩,⟨Z1347,Z6016,Z1347,Z1347⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3463⟩,⟨⟨Z525,(R (R Z4884 u8 8) u106 106),Z525,Z525⟩,⟨(R u29 Z1505 29),Z6368,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2518 113),(R (R Z7651 u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3762⟩,⟨⟨(R Z771 u80 80),Z5104,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z1808 103),Z6769,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2782 u126 126),(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4370,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z5572,Z1167,Z1167⟩,⟨Z2209,(R (R Z7400 u16 16) u80 80),Z2209,Z2209⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u103 Z345 103),(R Z4754 u8 8),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u91 Z1400 91),Z6178,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2330 45),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3566⟩,⟨⟨Z556,Z4927,Z556,Z556⟩,⟨(R u29 Z1567 29),Z6426,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2555 113),Z7694,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3854⟩,⟨⟨Z927,Z5152,Z927,Z927⟩,⟨Z1832,Z6795,Z1832,Z1832⟩,Z2847,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4151,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z998 20),Z5242,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6853,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z192 u84 84),Z4515,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z1214 20),(R Z5733 u106 106),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2241,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2241,Z2241⟩,Z3331⟩,⟨⟨Z465,(R Z4803 u8 8),Z465,Z465⟩,⟨(R u91 Z1445 91),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2421 109),Z7528,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3647⟩,⟨⟨Z607,Z5002,Z607,Z607⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6490 u64 64) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R Z7831 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4200,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z5418,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z7035 u64 64),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z285,Z4571,Z285,Z285⟩,⟨Z1315,Z5978,Z1315,Z1315⟩,⟨(R u60 Z2259 60),(R (R Z7444 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3424⟩,⟨⟨Z499,(R Z4833 u8 8),Z499,Z499⟩,⟨(R u93 Z1493 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z7620,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3718⟩,⟨⟨Z696,(R Z5066 u106 106),Z696,Z696⟩,⟨(R u102 Z1750 102),Z6586,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u62 Z2743 62),(R Z4007 u8 8)⟩⟩,⟨⟨⟨Z88,Z4240,Z88,Z88⟩,⟨Z1139,Z5499,Z1139,Z1139⟩,⟨Z2156,Z7275,Z2156,Z2156⟩,(R u60 Z3067 60)⟩,⟨⟨(R u103 Z330 103),(R Z4734 u8 8),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1355,Z6030,Z1355,Z1355⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3506⟩,⟨⟨(R u91 Z541 91),(R Z4894 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6392,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2525 49),(R (R Z7662 u88 88) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3769⟩,⟨⟨Z776,Z5117,Z776,Z776⟩,⟨Z1819,(R (R Z6779 u16 16) u80 80),Z1819,Z1819⟩,(R u63 Z2805 63),Z4050⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4400,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,Z5602,Z1187,Z1187⟩,⟨Z2215,(R (R Z7404 u16 16) u80 80),Z2215,Z2215⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4761 u8 8) u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1410 91),(R Z6188 u88 88),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2336 45),Z7498,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3593⟩,⟨⟨Z565,Z4953,Z565,Z565⟩,⟨(R u93 Z1581 93),Z6438,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,Z7738,Z2575,Z2575⟩,Z3861⟩,⟨⟨(R Z933 u84 84),Z5178,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1837,(R Z6806 u88 88),Z1837,Z1837⟩,Z2856,(R Z4096 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4164 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1002 20),Z5262,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u102 Z1970 102),(R Z6860 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u62 Z2952 62)⟩,⟨⟨(R u65 Z221 65),(R Z4528 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1261 29),Z5743,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u60 Z2245 60),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3339⟩,⟨⟨Z472,(R Z4809 u8 8),Z472,Z472⟩,⟨(R u29 Z1475 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7537,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3665⟩,⟨⟨(R Z614 u80 80),(R Z5014 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6504 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u60 (R u20 Z2646 20) 60),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4210,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1098,Z5433,Z1098,Z1098⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R Z7188 u16 16) u80 80),(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R u102 Z289 102),(R Z4651 u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1327,Z5988,Z1327,Z1327⟩,⟨Z2273,(R (R Z7450 u16 16) u80 80),Z2273,Z2273⟩,Z3437⟩,⟨⟨(R Z508 u106 106),(R Z4853 u8 8),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1497 93),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R (R Z7635 u88 88) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3735⟩,⟨⟨(R Z720 u80 80),Z5088,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1765,(R Z6620 u104 104),Z1765,Z1765⟩,(R Z2757 u38 38),(R (R Z4021 u8 8) u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4320,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1144 u88 88),Z5516,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2161,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2161,Z2161⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z334,(R Z4740 u8 8),Z334,Z334⟩,⟨Z1359,Z6062,Z1359,Z1359⟩,⟨(R u109 Z2317 109),(R (R Z7472 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3531⟩,⟨⟨Z545,Z4908,Z545,Z545⟩,⟨(R u93 Z1529 93),(R Z6404 u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2531 49),(R Z7674 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3787⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5123,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1823,(R (R Z6783 u16 16) u80 80),Z1823,Z1823⟩,(R u103 Z2823 103),Z4064⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4427,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1195 u88 88),Z5612,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2220,(R (R Z7408 u16 16) u80 80),Z2220,Z2220⟩,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4769 u8 8),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1424 20),(R (R Z6234 u16 16) u80 80),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z7506 u88 88),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3615⟩,⟨⟨Z575,Z4968,Z575,Z575⟩,⟨(R u93 Z1593 93),(R Z6452 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),(R Z7746 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3873⟩,⟨⟨(R Z962 u27 27),Z5211,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1848,(R Z6817 u64 64),Z1848,Z1848⟩,Z2868,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4170,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1006 20),Z5271,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z6870,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z264,Z4538,Z264,Z264⟩,⟨(R u93 Z1287 93),Z5775,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2249,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2249,Z2249⟩,Z3372⟩,⟨⟨Z478,(R (R Z4819 u8 8) u106 106),Z478,Z478⟩,⟨(R u93 Z1485 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2467,Z7554,Z2467,Z2467⟩,Z3691⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5038 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6534,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2677 u84 84),(R Z3983 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4216,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z5454,Z1108,Z1108⟩,⟨Z2107,(R (R Z7199 u16 16) u80 80),Z2107,Z2107⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u102 Z293 102),(R Z4657 u106 106),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1335,Z6004,Z1335,Z1335⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7454 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3456⟩,⟨⟨Z512,(R Z4862 u8 8),Z512,Z512⟩,⟨(R u29 Z1501 29),(R Z6354 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),(R Z7640 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3756⟩,⟨⟨(R Z746 u16 16),(R Z5095 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1789,Z6680,Z1789,Z1789⟩,(R u102 Z2772 102),(R Z4027 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4341 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,Z5545,Z1154,Z1154⟩,⟨Z2197,(R (R Z7342 u64 64) u88 88),Z2197,Z2197⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨(R u103 Z341 103),(R Z4746 u8 8),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u91 Z1393 91),Z6146,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2323 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3553⟩,⟨⟨(R u91 Z550 91),Z4916,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1553,(R Z6418 u104 104),Z1553,Z1553⟩,⟨(R u113 Z2551 113),(R Z7682 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3821⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5143,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1828,(R (R Z6788 u16 16) u80 80),Z1828,Z1828⟩,Z2841,Z4071⟩⟩,⟨⟨⟨Z176,(R Z4442 u106 106),Z176,Z176⟩,⟨(R Z1199 u88 88),(R Z5634 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2230,(R (R Z7412 u16 16) u80 80),Z2230,Z2230⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u1 Z414 1),(R Z4774 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6258,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2386 45),Z7515,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3632⟩,⟨⟨(R Z591 u16 16),Z4974,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6464 u88 88) u104 104),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),Z7782,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3877⟩,⟨⟨(R u20 Z990 20),Z5224,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1858,(R Z6826 u88 88),Z1858,Z1858⟩,(R (R Z2890 u88 88) u104 104),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4138,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z995 20),Z5237,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1866 u104 104),Z6845,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z188 u84 84),Z4448,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1208 20),Z5711,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2238,(R (R Z7420 u16 16) u80 80),Z2238,Z2238⟩,Z3323⟩,⟨⟨Z455,(R Z4799 u8 8),Z455,Z455⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z6296 u16 16) u80 80),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7522,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3642⟩,⟨⟨Z601,Z4985,Z601,Z601⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6480 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),(R Z7808 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3882⟩⟩,⟨⟨⟨Z35,Z4176,Z35,Z35⟩,⟨(R u29 Z1044 29),Z5298,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R Z6932 u16 16) u80 80),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z281,Z4567,Z281,Z281⟩,⟨Z1309,(R (R Z5970 u16 16) u80 80),Z1309,Z1309⟩,⟨Z2255,(R (R Z7441 u16 16) u80 80),Z2255,Z2255⟩,Z3412⟩,⟨⟨Z491,(R Z4828 u8 8),Z491,Z491⟩,⟨(R u93 Z1490 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7575 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3712⟩,⟨⟨Z671,Z5060,Z671,Z671⟩,⟨(R Z1735 u38 38),(R Z6570 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u113 Z2708 113),(R Z3999 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4232,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R Z5488 u106 106),Z1119,Z1119⟩,⟨Z2150,(R Z7257 u104 104),Z2150,Z2150⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4680,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1348,Z6020,Z1348,Z1348⟩,⟨(R u45 Z2297 45),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3465⟩,⟨⟨Z530,(R (R Z4885 u8 8) u106 106),Z530,Z530⟩,⟨(R u29 Z1506 29),Z6378,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2519 113),(R Z7654 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3763⟩,⟨⟨(R Z772 u80 80),(R Z5108 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z1809 103),Z6770,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2787,(R Z4034 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4378,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1170,Z5577,Z1170,Z1170⟩,⟨Z2210,(R (R Z7401 u16 16) u80 80),Z2210,Z2210⟩,(R u63 Z3229 63)⟩,⟨⟨(R u103 Z346 103),(R Z4755 u8 8),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u91 Z1407 91),Z6182,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7489 u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3570⟩,⟨⟨(R u91 Z557 91),(R Z4930 u106 106),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6428,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2556 113),(R Z7722 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3858⟩,⟨⟨(R Z930 u84 84),(R Z5172 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1834,Z6797,Z1834,Z1834⟩,Z2850,(R Z4093 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4152,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z999 20),Z5243,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u102 Z1967 102),Z6854,(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2942⟩,⟨⟨(R Z193 u84 84),Z4516,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1216,(R Z5734 u106 106),Z1216,Z1216⟩,⟨Z2242,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2242,Z2242⟩,Z3333⟩,⟨⟨Z466,(R (R Z4806 u8 8) u106 106),Z466,Z466⟩,⟨Z1451,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1451,Z1451⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7532,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3649⟩,⟨⟨Z611,(R Z5005 u106 106),Z611,Z611⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6492 u64 64) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),Z7833,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4202,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z5420,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2047,(R (R Z7068 u16 16) u80 80),Z2047,Z2047⟩,Z2999⟩,⟨⟨(R u102 Z286 102),Z4572,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1317,Z5980,Z1317,Z1317⟩,⟨Z2260,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2260,Z2260⟩,Z3427⟩,⟨⟨Z502,(R Z4834 u8 8),Z502,Z502⟩,⟨(R u93 Z1494 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),(R Z7622 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3719⟩,⟨⟨Z714,Z5067,Z714,Z714⟩,⟨(R u102 Z1751 102),(R Z6604 u104 104),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u62 Z2745 62),(R Z4009 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4314,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,Z5510,Z1140,Z1140⟩,⟨Z2157,Z7280,Z2157,Z2157⟩,(R u60 Z3068 60)⟩,⟨⟨Z331,(R Z4736 u8 8),Z331,Z331⟩,⟨Z1356,Z6046,Z1356,Z1356⟩,⟨(R u109 Z2313 109),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3509⟩,⟨⟨Z542,Z4904,Z542,Z542⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6394,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2527 49),(R (R Z7663 u88 88) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3771⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5120 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1820,(R (R Z6780 u16 16) u80 80),Z1820,Z1820⟩,(R Z2810 u39 39),Z4052⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4406,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1192,Z5603,Z1192,Z1192⟩,⟨Z2217,(R (R Z7405 u16 16) u80 80),Z2217,Z2217⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4762 u8 8),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u91 Z1411 91),Z6198,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7500 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3596⟩,⟨⟨Z567,(R Z4959 u106 106),Z567,Z567⟩,⟨(R u93 Z1582 93),Z6440,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),Z7739,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3864⟩,⟨⟨Z934,Z5179,Z934,Z934⟩,⟨Z1839,Z6807,Z1839,Z1839⟩,Z2859,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4166,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1003 20),Z5263,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R Z6861 u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,(R u62 Z2953 62)⟩,⟨⟨(R Z244 u101 101),Z4531,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R Z1278 u27 27),(R Z5768 u106 106),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2246,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2246,Z2246⟩,Z3351⟩,⟨⟨Z475,(R Z4813 u8 8),Z475,Z475⟩,⟨(R u29 Z1477 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7538 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3666⟩,⟨⟨(R Z616 u80 80),Z5016,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6510,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u60 (R u20 Z2648 20) 60),(R Z3978 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4211,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1101,(R Z5436 u106 106),Z1101,Z1101⟩,⟨(R (R (R Z2054 u8 8) u38 38) u39 39),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R (R Z2054 u8 8) u38 38) u39 39),(R (R (R Z2054 u8 8) u38 38) u39 39)⟩,(R u63 Z3011 63)⟩,⟨⟨Z290,(R Z4652 u106 106),Z290,Z290⟩,⟨Z1329,Z5996,Z1329,Z1329⟩,⟨Z2275,(R (R Z7451 u16 16) u80 80),Z2275,Z2275⟩,Z3451⟩,⟨⟨(R Z509 u106 106),(R Z4854 u8 8),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1498 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),(R Z7637 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3737⟩,⟨⟨(R Z721 u80 80),Z5089,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1786 u39 39),(R Z6624 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u102 Z2763 102),(R (R Z4023 u8 8) u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4326,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),Z5532,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2162,(R (R Z7298 u16 16) u80 80),Z2162,Z2162⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u103 Z335 103),(R Z4741 u8 8),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u91 Z1388 91),Z6066,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2318 109),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3536⟩,⟨⟨(R u91 Z546 91),Z4911,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1531 93),Z6410,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2532 49),(R Z7675 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3816⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5138,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1824,(R (R Z6784 u16 16) u80 80),Z1824,Z1824⟩,(R u103 Z2832 103),Z4067⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4429,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1196 u88 88),Z5613,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2222,(R (R Z7409 u16 16) u80 80),Z2222,Z2222⟩,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4770 u8 8),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1425,Z6238,Z1425,Z1425⟩,⟨Z2382,(R Z7509 u88 88),Z2382,Z2382⟩,Z3618⟩,⟨⟨Z579,Z4969,Z579,Z579⟩,⟨Z1606,(R Z6454 u88 88),Z1606,Z1606⟩,⟨(R u49 Z2589 49),Z7757,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3874⟩,⟨⟨(R u91 Z979 91),(R Z5215 u106 106),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1852,(R Z6818 u88 88),Z1852,Z1852⟩,Z2871,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4171,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1007 20),Z5272,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6871,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4561 u106 106),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5779,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u60 Z2250 60),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3373⟩,⟨⟨Z479,(R Z4820 u8 8),Z479,Z479⟩,⟨(R u93 Z1486 93),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2473,(R Z7556 u64 64),Z2473,Z2473⟩,Z3706⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5042,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6538 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2678 u84 84) u124 124),(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4226 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,(R Z5457 u106 106),Z1111,Z1111⟩,⟨(R u109 Z2121 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3054 60)⟩,⟨⟨Z294,(R Z4659 u106 106),Z294,Z294⟩,⟨Z1344,Z6006,Z1344,Z1344⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7455 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3458⟩,⟨⟨Z513,(R Z4863 u8 8),Z513,Z513⟩,⟨(R u29 Z1502 29),(R Z6356 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R (R Z7642 u64 64) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩,⟨⟨(R Z747 u16 16),Z5096,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1796 103),Z6755,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2773,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4344 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,(R Z5566 u106 106),Z1155,Z1155⟩,⟨Z2198,(R Z7397 u64 64),Z2198,Z2198⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R u103 Z342 103),(R Z4747 u8 8),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u91 Z1394 91),Z6154,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2324 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3559⟩,⟨⟨Z551,Z4923,Z551,Z551⟩,⟨(R u29 Z1555 29),(R Z6420 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3823⟩,⟨⟨Z883,Z5144,Z883,Z883⟩,⟨Z1829,(R (R Z6791 u16 16) u80 80),Z1829,Z1829⟩,Z2843,Z4078⟩⟩,⟨⟨⟨Z178,(R Z4443 u106 106),Z178,Z178⟩,⟨(R u20 Z1202 20),Z5638,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2234,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2234,Z2234⟩,Z3317⟩,⟨⟨(R u1 Z420 1),(R (R Z4777 u8 8) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u60 Z1429 60),Z6270,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7516,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3633⟩,⟨⟨Z593,Z4975,Z593,Z593⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6466 u88 88),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z7803 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3878⟩,⟨⟨(R u20 Z991 20),Z5225,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1859,(R (R Z6828 u64 64) u88 88),Z1859,Z1859⟩,(R (R Z2891 u88 88) u104 104),Z4130⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24196 ok24196)
