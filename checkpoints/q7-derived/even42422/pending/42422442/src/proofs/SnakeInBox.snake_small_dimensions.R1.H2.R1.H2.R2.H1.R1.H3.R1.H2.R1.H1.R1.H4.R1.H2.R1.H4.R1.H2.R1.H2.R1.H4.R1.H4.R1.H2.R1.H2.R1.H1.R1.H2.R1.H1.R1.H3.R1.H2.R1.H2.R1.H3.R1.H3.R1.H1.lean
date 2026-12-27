import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s33447 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 8560262110191096102934) (lf 57349)) (node (lf 1288081174635470870) (lf 6346391609265000529936) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 98531217785703672605851654) (lf 963865983540903982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 138005084799024) (lf 7315726437) (lf 7315726437))) (node (node (lf 13356032135) (lf 3252619) (lf 17181769832) (lf 13356032135)) (node (lf 31339370061833) (lf 7895918115857467949080) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854107422429315212) (lf 9298167937122211463254) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944845590604) (lf 1130538762373087342) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1171471) (lf 13087522846) (lf 1153029269094957112) (lf 1171471)) (node (lf 26941189365801) (lf 7379481342685233922078) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106488855) (lf 140754333827084) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913369) (lf 9076770936559321677832) (lf 7986913369) (lf 7986913369))) (node (node (lf 17044108140563) (lf 13690830915) (lf 17044108140563) (lf 17044108140563)) (node (lf 8389107757) (lf 1008898681950814248) (lf 8389107757) (lf 8389107757)) (node (lf 1827037) (lf 16845832248) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 91268994875406) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3342675) (lf 107763280150566) (lf 1204363)) (node (lf 1466531) (lf 8264898028930557345808) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 123158724870216) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 1130512371275055172) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370119) (lf 3506559) (lf 972867685371478052) (lf 110511187370119)) (node (lf 1044928033423917192) (lf 95667712540696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15101141137) (lf 828747552714588168) (lf 15101141137) (lf 15101141137)) (node (lf 7449927727) (lf 1152999579059339272) (lf 7449927727) (lf 7449927727))) (node (node (lf 96217938911367) (lf 11274616867) (lf 1153040265016705092) (lf 96217938911367)) (node (lf 1990835) (lf 8265006123018195828766) (lf 1990835) (lf 1990835)) (node (lf 119311441649815) (lf 1062934733740933134) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 82472767504396) (lf 2072701) (lf 2072701))) (node (node (lf 10671546515) (lf 16913031292) (lf 10671546515) (lf 10671546515)) (node (lf 1564831) (lf 109962706092076) (lf 1564831) (lf 1564831)) (node (lf 16980386013) (lf 16846340214) (lf 16980386013) (lf 16980386013)) (node (lf 3473695) (lf 1098956382188994574) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 16509747248) (lf 4630814725)) (node (lf 1368103) (lf 7895990169053459496976) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 138553498501216) (lf 13490495625) (lf 13490495625)) (node (lf 16577798375) (lf 1130531063107223622) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 900799095143686160) (lf 8560118003799113007142) (lf 1138699)) (node (lf 59926403964965) (lf 864774696573861912) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135158341) (lf 698136016963354636) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753462198504) (lf 127552476479496) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1225005488064790536) (lf 11543273516) (lf 1153052359779008582) (lf 1225005488064790536)) (node (lf 35737953443865) (lf 774711500119310376) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287348761) (lf 972862741596012564) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224555201) (lf 7969732107153134878732) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 48929945329673) (lf 1135017065582231619) (lf 48929945329673) (lf 48929945329673)) (node (lf 140750441906360) (lf 9298059827641410191404) (lf 140750441906360) (lf 140750441906360)) (node (lf 15101321375) (lf 1107975678689460260) (lf 15101321375) (lf 15101321375)) (node (lf 3359023) (lf 101165002326036) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 17181474884) (lf 4764803079)) (node (lf 26940786663461) (lf 900799095546380304) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 9298077857433082495048) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638012073) (lf 1130538760896692312) (lf 15638012073) (lf 15638012073))) (node (node (lf 3020005381) (lf 878307490654584856) (lf 140750642249776) (lf 3020005381)) (node (lf 61026184060967) (lf 92369580261406) (lf 61026184060967) (lf 61026184060967)) (node (lf 134705007239381) (lf 1130511268005314572) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664576213) (lf 891787497708060680) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220629) (lf 864786796906020910) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 123156577386536) (lf 1564851) (lf 1564851)) (node (lf 119311441764553) (lf 1130511268676403222) (lf 119311441764553) (lf 119311441764553)) (node (lf 3547567) (lf 7969876222341210996748) (lf 3547567) (lf 3547567))) (node (node (lf 828746454143238280) (lf 1135023662652096579) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681115943859833552900) (lf 11677581358) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 1130537658029604902) (lf 1892581) (lf 1892581)) (node (lf 3440961) (lf 90170020102166) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155655) (lf 3440973) (lf 91270471270436) (lf 155655)) (node (lf 999886538786652302) (lf 7379409277394614468624) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 963880284776317062) (lf 9298167915131978907694) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852630117) (lf 1130511270958104632) (lf 7852630117) (lf 7852630117))) (node (node (lf 40134926016521) (lf 3219847) (lf 17181818990) (lf 40134926016521)) (node (lf 101716168335525) (lf 7084306412609045069848) (lf 101716168335525) (lf 101716168335525)) (node (lf 61029271330887) (lf 1130481580922486792) (lf 61029271330887) (lf 61029271330887)) (node (lf 15906726061) (lf 140754334695542) (lf 15906726061) (lf 15906726061))) (node (node (lf 43433863553039) (lf 900806791725080606) (lf 1153049060304551992) (lf 43433863553039)) (node (lf 26941189333009) (lf 105563719991326) (lf 26941189333009) (lf 26941189333009)) (node (lf 52232641372183) (lf 16845488142) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986683961) (lf 1153049057083326472) (lf 7986683961) (lf 7986683961))) (node (node (lf 10256524826167014998022) (lf 14228414548) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16980091053) (lf 8265105207707556298792) (lf 16980091053) (lf 16980091053)) (node (lf 1810587) (lf 16845946950) (lf 1810587) (lf 1810587)) (node (lf 3293463) (lf 108861181181966) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3473749) (lf 130853024677926) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 7084324422609508073488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 117661435084876) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041038983332) (lf 1130531062973005892) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 92919001325701) (lf 878285499884830736) (lf 8560118002699601379364) (lf 92919001325701)) (node (lf 1400875) (lf 783709903281045528) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 891797947497889800) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 7969660047360073564168) (lf 16040911023) (lf 16040911023))) (node (node (lf 783713206245908618) (lf 878307491728326696) (lf 1153051260133146692) (lf 783713206245908618)) (node (lf 12819308711) (lf 918821190637289502) (lf 12819308711) (lf 12819308711)) (node (lf 135804116066455) (lf 698140415546802196) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719085) (lf 9395634188) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118208171532423) (lf 918841539252813888) (lf 118208171532423) (lf 118208171532423)) (node (lf 11806208975238779568176) (lf 117659287601196) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826911) (lf 90170355744804) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 8560172033800502018062) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 118759604551736) (lf 13221568645)) (node (lf 10847144904496058220550) (lf 109960827043856) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638143177) (lf 8265060184905422045248) (lf 15638143177) (lf 15638143177)) (node (lf 16040911047) (lf 1130534361642156102) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 954842291477438480) (lf 8707836071577133973542) (lf 9597722763)) (node (lf 59926403915789) (lf 7822320290746845429784) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972254741) (lf 1130485979237498892) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896979) (lf 6125057697579801018376) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731940489) (lf 900814488306475052) (lf 8781695132953935151192) (lf 9731940489)) (node (lf 12953526441) (lf 9297933724652820332584) (lf 12953526441) (lf 12953526441)) (node (lf 53332287332425) (lf 1130533258775068692) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 7305658327697637818380) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028832560988180) (lf 954875276826345539) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 614467) (lf 8265060173910305767468) (lf 614467) (lf 614467)) (node (lf 193520556818520) (lf 882796796832153638) (lf 193520556818520) (lf 193520556818520)) (node (lf 3211569) (lf 127553281785876) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617434119) (lf 3178861) (lf 135253218738246) (lf 2617434119)) (node (lf 31339370061863) (lf 8265060158517142978576) (lf 31339370061863) (lf 31339370061863)) (node (lf 1495237412451287052) (lf 8265096218100487585864) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040960235) (lf 1071984265065775208) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 918841536568459288) (lf 1098987168514752560) (lf 95117487743115)) (node (lf 91276186993368266130636814) (lf 756691604051656734) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 134704738771093) (lf 1130522263121756172) (lf 134704738771093) (lf 134704738771093)) (node (lf 138554908754132) (lf 7969822176946659196936) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 5704458261) (lf 918841538044854318) (lf 5704458261) (lf 5704458261)) (node (lf 1466539) (lf 7822284270745919422504) (lf 1466539) (lf 1466539)) (node (lf 123709622493385) (lf 1130531059885998102) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227913) (lf 7969885229540465754124) (lf 3227913) (lf 3227913))) (node (node (lf 972878684850667656) (lf 5829855753602429288464) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 117111747289221) (lf 138550143057966) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 107762541953072) (lf 1876131) (lf 1876131)) (node (lf 3178821) (lf 107762206408726) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 108862657576996) (lf 1138821)) (node (lf 1335331) (lf 6346436645261274316816) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 116561118134336) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 1130531062167699512) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 747687701318516772) (lf 79791760605864921497911300)) (node (lf 128105521160359) (lf 9297915701458217795608) (lf 128105521160359) (lf 128105521160359)) (node (lf 12322848423038629232654) (lf 10402988040) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16980484301) (lf 7305541231908302716936) (lf 16980484301) (lf 16980484301))) (node (node (lf 43433863667727) (lf 954849988058832926) (lf 8560181070686570725444) (lf 43433863667727)) (node (lf 35737416605713) (lf 116558836432926) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511432038389123694614) (lf 85221681004558) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7047159865) (lf 6051171644292049518604) (lf 7047159865) (lf 7047159865))) (node (node (lf 10256777031044682629126) (lf 14362632278) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 532543) (lf 7084333445201925619756) (lf 532543) (lf 532543)) (node (lf 1826971) (lf 16846225512) (lf 1826971) (lf 1826971)) (node (lf 3375389) (lf 134149948997646) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 12348489776) (lf 1409359877)) (node (lf 125905692598437) (lf 7822194185559232315408) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270279) (lf 14362001486) (lf 14564270279) (lf 14564270279)) (node (lf 7047274567) (lf 1130534361507938372) (lf 7047274567) (lf 7047274567))) (node (node (lf 110512261177481) (lf 774698305241579536) (lf 8560262117887677497380) (lf 110512261177481)) (node (lf 11611234443) (lf 109961363914776) (lf 11611234443) (lf 11611234443)) (node (lf 102158438002440724053245970) (lf 1130531058946473992) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1958125) (lf 8559964864919107715080) (lf 1958125) (lf 1958125))) (node (node (lf 9346855575561) (lf 954855490918711336) (lf 8707836089169320017990) (lf 9346855575561)) (node (lf 16577257623) (lf 1008893184392675358) (lf 16577257623) (lf 16577257623)) (node (lf 9076770979996205891734) (lf 1130494775867523092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345000124) (lf 118756651761676) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1253401) (lf 963877535526600768) (lf 1253401) (lf 1253401)) (node (lf 1441187619047669808) (lf 7527136367765052981292) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510338079) (lf 1130511269615927332) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 8707836058382994440206) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 135252279214136) (lf 11074183301)) (node (lf 127005338443943) (lf 117657408552976) (lf 127005338443943) (lf 127005338443943)) (node (lf 8560262138234951729288) (lf 7896161332227578953792) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 1130538759688732742) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 1134986279256612880) (lf 1153052357631524902) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 963853888912998424) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544182333624451366932) (lf 1130493675819008012) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577880275) (lf 8560027915313891016712) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 918841537910636588) (lf 1153051261475323992) (lf 5570207763)) (node (lf 105565532782744) (lf 783718699374067752) (lf 105565532782744) (lf 105565532782744)) (node (lf 48933972287513) (lf 140754333892628) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260675) (lf 828739301008605196) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462613) (lf 1008918479804039244) (lf 101715094462613) (lf 101715094462613)) (node (lf 1663171) (lf 1135001672419491884) (lf 1663171) (lf 1663171)) (node (lf 15101321433) (lf 972868789379727398) (lf 15101321433) (lf 15101321433)) (node (lf 3195187) (lf 17181081620) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134560903) (lf 3342701) (lf 130856380121176) (lf 10134560903)) (node (lf 57728185999399) (lf 6198817661073102192664) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980237) (lf 1135019264605536332) (lf 13758980237) (lf 13758980237)) (node (lf 15772246187) (lf 1108013062084804712) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552868493) (lf 963853888912908312) (lf 1071975465952673840) (lf 112711552868493)) (node (lf 131403384971407) (lf 94568603549726) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002018649834406084) (lf 1130533258238197772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974963) (lf 7969876220142187741192) (lf 974963) (lf 974963))) (node (node (lf 117108257235077) (lf 963877534318641198) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056363) (lf 7527172394363048755240) (lf 2056363) (lf 2056363)) (node (lf 1008925627905638600) (lf 1130537656955863062) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3195149) (lf 8707836057283482812428) (lf 3195149) (lf 3195149))) (node (node (lf 1269899) (lf 83572547584016) (lf 1269899) (lf 1269899)) (node (lf 8412670170696942895236) (lf 7896071250339426730030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 118757658394672) (lf 1892515) (lf 1892515)) (node (lf 3293509) (lf 134150485868566) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 135250937036836) (lf 1138823)) (node (lf 417827) (lf 7379454313390888255504) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 112163608428616) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 1130537659237564472) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432583) (lf 3383707) (lf 8560036937906308562980) (lf 84122371432583)) (node (lf 128104447385737) (lf 7527046284777389129752) (lf 128104447385737) (lf 128104447385737)) (node (lf 1843405) (lf 747682759421771784) (lf 1843405) (lf 1843405)) (node (lf 9298226494919463764140) (lf 78074452492296) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87420906365063) (lf 1135014319085289502) (lf 8707836088069808390212) (lf 87420906365063)) (node (lf 11215908654132681342992) (lf 7379562407478526738462) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610110881991) (lf 972862741193359374) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693417238545760312) (lf 8707502790911056789516) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10671562903) (lf 15033720928) (lf 10671562903) (lf 10671562903)) (node (lf 1581247) (lf 7822203208151649861676) (lf 1581247) (lf 1581247)) (node (lf 2056395) (lf 16846274670) (lf 2056395) (lf 2056395)) (node (lf 3490077) (lf 1153012773601722382) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 15570108464) (lf 2483134469)) (node (lf 1026915284316102818) (lf 7084333429808762830864) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 119310502125705) (lf 123159530176596) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449927719) (lf 140754334285892) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454313395251101828) (lf 13087408144) (lf 828753594659766310) (lf 7379454313395251101828)) (node (lf 15771984011) (lf 117657945423896) (lf 15771984011) (lf 15771984011)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 17248919785) (lf 101164197019656) (lf 17248919785) (lf 17248919785))) (node (node (lf 10035244958226898321416) (lf 783720904101576748) (lf 8707908146763358076998) (lf 10035244958226898321416)) (node (lf 1107986675349635222) (lf 94569274638376) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332287348821) (lf 1130504671472320532) (lf 53332287348821) (lf 53332287348821)) (node (lf 210014640521278) (lf 135249326424076) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 31337759301641) (lf 954873077803057219) (lf 31337759301641) (lf 31337759301641)) (node (lf 1153027620231151800) (lf 8265006130714777223212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778319) (lf 1044925283906158628) (lf 778319) (lf 778319)) (node (lf 3309863) (lf 6789077440436839301140) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3260771) (lf 127556503011396) (lf 1105927)) (node (lf 11745419399) (lf 864770298527350800) (lf 11745419399) (lf 11745419399)) (node (lf 15772262603) (lf 9298167925027583557696) (lf 15772262603) (lf 15772262603)) (node (lf 7047028777) (lf 1130533263338471512) (lf 7047028777) (lf 7047028777))) (node (node (lf 5167489035) (lf 10939990040) (lf 140749836845104) (lf 5167489035)) (node (lf 8707709974640019669132) (lf 8265105198911463276568) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530389) (lf 137998104920076) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 7969741112153366380552) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 1135014320024813612) (lf 1153052362060709992) (lf 12013707411)) (node (lf 1548467) (lf 105564391079976) (lf 1548467) (lf 1548467)) (node (lf 6510288921) (lf 747682760361295894) (lf 6510288921) (lf 6510288921)) (node (lf 3416479) (lf 1098955282677366796) (lf 3416479) (lf 3416479))) (node (node (lf 101715094446217) (lf 117660831105102) (lf 101715094446217) (lf 101715094446217)) (node (lf 42336097181701) (lf 9298167914032467279916) (lf 42336097181701) (lf 42336097181701)) (node (lf 17248821465) (lf 1062940781927301158) (lf 17248821465) (lf 17248821465)) (node (lf 3522875) (lf 8560172037099036901396) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 129757942218856) (lf 11208351879)) (node (lf 57727649128485) (lf 7379409281792660979736) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758931085) (lf 1008923970718318670) (lf 13758931085) (lf 13758931085)) (node (lf 68726792478765) (lf 1130534364192292972) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046280383705464964) (lf 1135014318682636312) (lf 140753461166128) (lf 7527046280383705464964)) (node (lf 1071952929991475342) (lf 774706002561171486) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002017000365523092) (lf 1130537656284774412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880279) (lf 8560181037701221892104) (lf 16577880279) (lf 16577880279))) (node (node (lf 954846693886673028) (lf 13087801408) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362575917) (lf 9298059825442386935848) (lf 4362575917) (lf 4362575917)) (node (lf 1008925627771322520) (lf 16845684774) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3375377) (lf 1153051256375050252) (lf 3375377) (lf 3375377))) (node (node (lf 156134677839884) (lf 684626313432203280) (lf 156134677839884) (lf 156134677839884)) (node (lf 43435608825863) (lf 900815588220796974) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990851) (lf 129752774836272) (lf 1990851) (lf 1990851)) (node (lf 3227975) (lf 140747555078166) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 9002983967960930648086) (lf 90117)) (node (lf 1288081174635470862) (lf 6420178585559972954128) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 98531217821732469624815622) (lf 1008901980485697582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852597349) (lf 138005219033136) (lf 7852597349) (lf 7852597349))) (node (node (lf 1122313) (lf 3424633) (lf 135255768875116) (lf 1122313)) (node (lf 57728186064937) (lf 9297870665461944008728) (lf 57728186064937) (lf 57728186064937)) (node (lf 61028197556295) (lf 698134917183275016) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788191944845590572) (lf 140754334629998) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 25839664226315) (lf 864780749256523806) (lf 8560181064089500958776) (lf 25839664226315)) (node (lf 35737416622125) (lf 783713201815928862) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426915254295) (lf 698139315632504846) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913337) (lf 1153040260990173192) (lf 7986913337) (lf 7986913337))) (node (node (lf 17044108140551) (lf 13691805772) (lf 17044108140551) (lf 17044108140551)) (node (lf 1024061) (lf 1134999473396236328) (lf 1024061) (lf 1024061)) (node (lf 1810643) (lf 13154607172) (lf 1810643) (lf 1810643)) (node (lf 3162391) (lf 9529851918) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3375445) (lf 108862791794726) (lf 1335435)) (node (lf 1351717) (lf 9297915697060171284496) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 138551887888456) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 972885282054144068) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261111943) (lf 3539327) (lf 1044925280483147812) (lf 110512261111943)) (node (lf 8560118005452542083208) (lf 7084333434206809341976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1646737) (lf 1130504670667014152) (lf 1646737) (lf 1646737)) (node (lf 7449731119) (lf 5534689829625983565832) (lf 7449731119) (lf 7449731119))) (node (node (lf 6420178585566483398790) (lf 11275624488) (lf 8707908145663846449220) (lf 6420178585566483398790)) (node (lf 16308920467) (lf 9298023791147809767454) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415255) (lf 1071941932995690510) (lf 135804250415255) (lf 135804250415255)) (node (lf 208915598835772) (lf 1153003977374351372) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 118208171532435) (lf 900825483422752832) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226783) (lf 112161729380396) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 2097307) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 140747018207246) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 2097200) (lf 9463472261)) (node (lf 10846892702916925472774) (lf 8264925050528321617936) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 128107668906181) (lf 8265042170506912530496) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 1062958374113345606) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 900827137522073616) (lf 7969876236634862157862) (lf 1006739467)) (node (lf 26941055082509) (lf 7896071238244798824472) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 698139315498287116) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 134149546344456) (lf 1990771) (lf 1990771))) (node (node (lf 79724190736521) (lf 13087637548) (lf 9076897071433748742214) (lf 79724190736521)) (node (lf 4362543145) (lf 7822194198753371848744) (lf 4362543145) (lf 4362543145)) (node (lf 5973401673) (lf 1130522263658627092) (lf 5973401673) (lf 5973401673)) (node (lf 17248821441) (lf 8707601870102859120652) (lf 17248821441) (lf 17248821441))) (node (node (lf 48932092846101) (lf 1135017070347386952) (lf 48932092846101) (lf 48932092846101)) (node (lf 1597507) (lf 918828887218683948) (lf 1597507) (lf 1597507)) (node (lf 14967038111) (lf 91269867372582) (lf 14967038111) (lf 14967038111)) (node (lf 3457327) (lf 107762072190996) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543626759) (lf 3228009) (lf 118760544075846) (lf 1543626759)) (node (lf 31338833174565) (lf 7896107262643771342864) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710733) (lf 963880277192065096) (lf 59928551710733) (lf 59928551710733)) (node (lf 1049465172316979368) (lf 140754334449752) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5167489029) (lf 900803493190197272) (lf 972886377069330480) (lf 5167489029)) (node (lf 61026184060943) (lf 7084306415907579953182) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510599237781) (lf 891797947766325260) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664461525) (lf 972852292208689160) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677893651) (lf 864786790463569966) (lf 1677893651) (lf 1677893651)) (node (lf 1564843) (lf 138549740404776) (lf 1564843) (lf 1564843)) (node (lf 119311441764505) (lf 891797948437413910) (lf 119311441764505) (lf 119311441764505)) (node (lf 3383707) (lf 8560172032700990390284) (lf 3383707) (lf 3383707))) (node (node (lf 972861642219094152) (lf 1135023667417153620) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747322053) (lf 116559910174766) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 1130538757541249062) (lf 1925349) (lf 1925349)) (node (lf 3506497) (lf 91269531746326) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548871) (lf 3457357) (lf 11006246948) (lf 548871)) (node (lf 999903581552459926) (lf 7526983229984559317008) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035937878814244998) (lf 109964048269376) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693637) (lf 891813891691561016) (lf 7315693637) (lf 7315693637))) (node (node (lf 40134926082057) (lf 3375485) (lf 135256305746036) (lf 40134926082057)) (node (lf 92919941079177) (lf 7379454317788934766616) (lf 92919941079177) (lf 92919941079177)) (node (lf 52232104501263) (lf 698139315229851656) (lf 52232104501263) (lf 52232104501263)) (node (lf 130307900154029) (lf 5460866824533992112136) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43432789794827) (lf 900827138461597726) (lf 1153055657374416952) (lf 43432789794827)) (node (lf 35737416622097) (lf 109961766567966) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426780905495) (lf 738675560569667598) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597337) (lf 1153052355618258952) (lf 7852597337) (lf 7852597337))) (node (node (lf 10256777031044749778962) (lf 14227767363) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1564735) (lf 9298122875837170237480) (lf 1564735) (lf 1564735)) (node (lf 1827027) (lf 14496784472) (lf 1827027) (lf 1827027)) (node (lf 3408153) (lf 118756785979406) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 134151559610406) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 7379472327789397770256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119310502125765) (lf 123158993305676) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892455) (lf 1062957274601717828) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370117) (lf 711647910458277904) (lf 8707691955289546227748) (lf 110511187370117)) (node (lf 3154485291) (lf 7822203197156533583896) (lf 3154485291) (lf 3154485291)) (node (lf 5839167571) (lf 1130512367248523272) (lf 5839167571) (lf 5839167571)) (node (lf 131407344877742) (lf 82472499068936) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206245908614) (lf 900827139132686376) (lf 1153052359644790852) (lf 783713206245908614)) (node (lf 12416508055) (lf 8265060166213724373022) (lf 12416508055) (lf 12416508055)) (node (lf 9076798002144061571270) (lf 10403086356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664527037) (lf 101164465455116) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14429708439) (lf 105558351306816) (lf 14429708439) (lf 14429708439)) (node (lf 11806208975238779568176) (lf 123156845821996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338135) (lf 137999715532836) (lf 6510338135) (lf 6510338135)) (node (lf 3227941) (lf 7969885230639977381902) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 127555697705016) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 112159850332176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270217) (lf 954868679756595264) (lf 14564270217) (lf 14564270217)) (node (lf 16040911015) (lf 1098987171132375110) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 954870333050617872) (lf 8781623047872106397734) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 8265042148516679974936) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 64327403610133) (lf 10403020812) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 6789140484234552836104) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724123619464) (lf 900827139401121836) (lf 9003056061838852423768) (lf 79724123619464)) (node (lf 12953526425) (lf 95668786282536) (lf 12953526425) (lf 12953526425)) (node (lf 6510288981) (lf 1071941933398343700) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 7969741114352389636108) (lf 3195139) (lf 3195139))) (node (node (lf 10330573028832560988168) (lf 954875284275494988) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 680003) (lf 954857684640317484) (lf 680003) (lf 680003)) (node (lf 193520556818520) (lf 1130511269750145062) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244337) (lf 129752305074196) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764917767) (lf 3195245) (lf 17181491270) (lf 4764917767)) (node (lf 26940786663433) (lf 9298077826646756917264) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495254455082893324) (lf 8265105225299742343240) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 15906726091) (lf 1130534363923857512) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 107212584894488) (lf 140750776483888) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 7895963155152276619294) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206597) (lf 1044920335097200652) (lf 134705007206597) (lf 134705007206597)) (node (lf 134706416615636) (lf 8560117987306438590472) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 5704425477) (lf 954858784151855150) (lf 5704425477) (lf 5704425477)) (node (lf 1466523) (lf 7896071247040891846696) (lf 1466523) (lf 1466523)) (node (lf 123709622493337) (lf 1071941933532561430) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293449) (lf 8560181039900245147660) (lf 3293449) (lf 3293449))) (node (node (lf 972878684850651272) (lf 6198790635077291409424) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8412670172896167502018) (lf 7379562416274619760686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 138001863180336) (lf 1925351) (lf 1925351)) (node (lf 3195205) (lf 108861718052886) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 127554355527716) (lf 1204357)) (node (lf 303139) (lf 6420223621556246741008) (lf 303139) (lf 303139)) (node (lf 48933166964805) (lf 117660629778496) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 1130533261190987832) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869319544422404) (lf 3506557) (lf 6789149506826970382372) (lf 79791760605869319544422404)) (node (lf 128104447402121) (lf 6420241640352802766872) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322920488879339945998) (lf 16845438984) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980484269) (lf 7969624018563054534664) (lf 16980484269) (lf 16980484269))) (node (node (lf 81605370723237347941498886) (lf 963857187447791646) (lf 8707755023276515573828) (lf 81605370723237347941498886)) (node (lf 35737416572945) (lf 117658348077086) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311441748167) (lf 882790748645785614) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693418338862825560) (lf 639588116121894924) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 87421443301523) (lf 14362001475) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243487) (lf 7379481350381815316524) (lf 4228243487) (lf 4228243487)) (node (lf 1728715) (lf 15838961772) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 135249460641806) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 13153894448) (lf 2483101701)) (node (lf 125905424130181) (lf 8264916043329066860560) (lf 125905424130181) (lf 125905424130181)) (node (lf 15638012103) (lf 15033172046) (lf 15638012103) (lf 15638012103)) (node (lf 7047274535) (lf 1130537660042870852) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261243017) (lf 878296495001272336) (lf 8707836070477622345764) (lf 110512261243017)) (node (lf 15772000427) (lf 112160387203096) (lf 15772000427) (lf 15772000427)) (node (lf 14430150867) (lf 1062934733338279944) (lf 14430150867) (lf 14430150867)) (node (lf 17248936169) (lf 90169080578056) (lf 17248936169) (lf 17248936169))) (node (node (lf 26939175854093) (lf 954870334661230632) (lf 9002983994349209714758) (lf 26939175854093)) (node (lf 855785096216887446) (lf 9298122870339612098590) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798002144061472918) (lf 85222083657748) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513899808129212) (lf 127552744914956) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 13745439023113) (lf 918844280247222339) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187618913452080) (lf 864785691690139692) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6376054863) (lf 891802896575283236) (lf 6376054863) (lf 6376054863)) (node (lf 3211559) (lf 8781623034677966864398) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 17181376568) (lf 13221666949)) (node (lf 11342766215) (lf 123154966773776) (lf 11342766215) (lf 11342766215)) (node (lf 1663051) (lf 8265096213702441074752) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 140754334302278) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 1135014318145765392) (lf 882806686598234160) (lf 1155085)) (node (lf 1062952877763674276) (lf 1134990677303214104) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12544308436063486623764) (lf 747682759690207244) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577880243) (lf 1153011673687425032) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422740499) (lf 94568939372588) (lf 1153052360986968152) (lf 3422740499)) (node (lf 516157) (lf 7822203205952626606120) (lf 516157) (lf 516157)) (node (lf 5973385241) (lf 10403102742) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 891789696731316236) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462601) (lf 1135019269370642508) (lf 101715094462601) (lf 101715094462601)) (node (lf 1728707) (lf 8265096202707324796972) (lf 1728707) (lf 1728707)) (node (lf 17248821471) (lf 1130522264866586662) (lf 17248821471) (lf 17248821471)) (node (lf 3326259) (lf 140747420860436) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208302727) (lf 3162479) (lf 134154915053656) (lf 11208302727)) (node (lf 57727112241161) (lf 6346391613663047041048) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 9298122895628379537484) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 1130538761970434152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835717) (lf 1008913529116033048) (lf 1098997064119550000) (lf 112711552835717)) (node (lf 131403384938639) (lf 7084324430306089467934) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117540287063797563540) (lf 1071941932861472780) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974951) (lf 8560172030501967134728) (lf 974951) (lf 974951))) (node (node (lf 83572884127876) (lf 1135014320159031342) (lf 83572884127876) (lf 83572884127876)) (node (lf 2056347) (lf 900812289685913640) (lf 2056347) (lf 2056347)) (node (lf 1008925627905638552) (lf 11007123492) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3244301) (lf 8781623033578455236620) (lf 3244301) (lf 3244301))) (node (node (lf 19059081228) (lf 7084234350616960499728) (lf 19059081228) (lf 19059081228)) (node (lf 8412670172895966150788) (lf 8265006131814288850990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 138003205521456) (lf 1990891) (lf 1990891)) (node (lf 3342661) (lf 135249997512726) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 17181212708) (lf 1204359)) (node (lf 1351843) (lf 7527028265980833103888) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 13422411848) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 1130538758749208632) (lf 15638241445) (lf 15638241445))) (node (node (lf 92918464454791) (lf 3408255) (lf 1153012775078117412) (lf 92918464454791)) (node (lf 128105521160329) (lf 774702704026288152) (lf 128105521160329) (lf 128105521160329)) (node (lf 15101173905) (lf 1130494775062216712) (lf 15101173905) (lf 15101173905)) (node (lf 1957999) (lf 7231763262812585050120) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387271) (lf 774711505823563816) (lf 8781623064364780814404) (lf 96216999387271)) (node (lf 1466419) (lf 7527136360068471586846) (lf 1466419) (lf 1466419)) (node (lf 135804653084887) (lf 1130522263255973902) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072827) (lf 1152999579327774732) (lf 2072827) (lf 2072827))) (node (node (lf 118208171548823) (lf 15033172035) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953575599) (lf 7895990184446622285868) (lf 12953575599) (lf 12953575599)) (node (lf 1663131) (lf 16375832692) (lf 1663131) (lf 1663131)) (node (lf 3522845) (lf 882783596853985294) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 15838576688) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 7379481334988652527632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147913) (lf 138552693194836) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798663) (lf 972886381565771846) (lf 7986798663) (lf 7986798663))) (node (node (lf 7379454317793297612932) (lf 864770297587589136) (lf 972868784883105830) (lf 7379454317793297612932)) (node (lf 8633859947400709554314) (lf 123155503644696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134419) (lf 1130537656016338952) (lf 14430134419) (lf 14430134419)) (node (lf 1941737) (lf 107761266884616) (lf 1941737) (lf 1941737))) (node (node (lf 1224988445433233416) (lf 878297596391964716) (lf 9076843028238220197958) (lf 1224988445433233416)) (node (lf 1107989974287171734) (lf 7084324435803647606824) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 5973401685) (lf 882790749048438804) (lf 5973401685) (lf 5973401685)) (node (lf 210014103650366) (lf 17181016076) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 48929945346057) (lf 954873085252239432) (lf 48929945346057) (lf 48929945346057)) (node (lf 1153027620231151800) (lf 9298023798844391161900) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6375989279) (lf 1062939682415673380) (lf 6375989279) (lf 6375989279)) (node (lf 3326247) (lf 7969669061156398088212) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 130855037943876) (lf 1006706695)) (node (lf 15503581351) (lf 7822284257551779889168) (lf 15503581351) (lf 15503581351)) (node (lf 15772246155) (lf 918844280381472840) (lf 15772246155) (lf 15772246155)) (node (lf 13282128667113555558440) (lf 1071975468972752984) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3020038157) (lf 13087473688) (lf 891820483057057840) (lf 3020038157)) (node (lf 1062952877763625100) (lf 9298122867041077215256) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704470319301) (lf 828747552983023628) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389566579) (lf 8560036922513145774088) (lf 8389566579) (lf 8389566579))) (node (node (lf 14161191059) (lf 11677319203) (lf 1153055660595642472) (lf 14161191059)) (node (lf 1548459) (lf 109962437656616) (lf 1548459) (lf 1548459)) (node (lf 5973286937) (lf 85222217875478) (lf 5973286937) (lf 5973286937)) (node (lf 3449251) (lf 140746883989516) (lf 3449251) (lf 3449251))) (node (node (lf 119307280490633) (lf 138551552344142) (lf 119307280490633) (lf 119307280490633)) (node (lf 97926681115943860034904130) (lf 105564793733166) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564942040) (lf 1130533259983028262) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3350935) (lf 8560181044298291658772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3309935) (lf 130857453863016) (lf 13355835527)) (node (lf 31338833158153) (lf 7526983234382605828120) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906480269) (lf 1135024762163740750) (lf 15906480269) (lf 15906480269)) (node (lf 68726792429645) (lf 1130537662727225452) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 918828891648401546) (lf 774708756708950046) (lf 140753863868464) (lf 918828891648401546)) (node (lf 1071961176664260750) (lf 7895981169550786134046) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834291348) (lf 1107970729880502284) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781975) (lf 9076689871766028861448) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558232961156) (lf 13423108168) (lf 116558232961156) (lf 116558232961156)) (node (lf 532541) (lf 918826688195428392) (lf 532541) (lf 532541)) (node (lf 778323) (lf 1269808) (lf 778323) (lf 778323)) (node (lf 3408145) (lf 1153056753933271052) (lf 3408145) (lf 3408145))) (node (node (lf 1302559) (lf 7822104113566684741648) (lf 1302559) (lf 1302559)) (node (lf 47833655336967) (lf 7896125293534955274286) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990819) (lf 138004547862576) (lf 1990819) (lf 1990819)) (node (lf 3293511) (lf 7969822184643240591382) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 9076843001849941131286) (lf 155653)) (node (lf 10551960982613777367054) (lf 86871082516496) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 98531217821735768159698950) (lf 8265105211006091182126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258181) (lf 17181925424) (lf 7047258181) (lf 7047258181))) (node (node (lf 22541666230281) (lf 3449251) (lf 17181802604) (lf 22541666230281)) (node (lf 57727649128457) (lf 6420223625954293252120) (lf 57727649128457) (lf 57727649128457)) (node (lf 43435743043599) (lf 1130480481410842632) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429720636300764741676) (lf 1130538762775740532) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 25840603766799) (lf 864777994370547742) (lf 1153030368606601272) (lf 25840603766799)) (node (lf 26941189365777) (lf 7895990176750040891422) (lf 26941189365777) (lf 26941189365777)) (node (lf 47834326425623) (lf 698140415144149006) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986815065) (lf 9003056017858387312648) (lf 7986815065) (lf 7986815065))) (node (node (lf 47830836387863) (lf 1597518) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559213) (lf 8265096200508301541416) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 16845930564) (lf 1810635) (lf 1810635)) (node (lf 3211543) (lf 101164599672846) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3391829) (lf 118758396592166) (lf 1597579)) (node (lf 10773096719422698307588) (lf 6420241635954756255760) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57730333745161) (lf 13690847308) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547813) (lf 1130522266879852612) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432581) (lf 1335363) (lf 1098968476816900132) (lf 84122371432581)) (node (lf 1044936279962468488) (lf 7379481339386699038744) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1843345) (lf 882790748243132424) (lf 1843345) (lf 1843345)) (node (lf 13503516619794991923246) (lf 81372987424776) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 711647915559436422) (lf 11274838056) (lf 9076843027138708570180) (lf 711647915559436422)) (node (lf 12416606375) (lf 900806792127774750) (lf 12416606375) (lf 12416606375)) (node (lf 135804116164807) (lf 1130534357884059662) (lf 135804116164807) (lf 135804116164807)) (node (lf 208915598770236) (lf 90169349013516) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 14429642899) (lf 900827140743299136) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 11543363628) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 2097403) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 7305793436785970806798) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 107764488110136) (lf 10000343173)) (node (lf 10847144907794660253730) (lf 9297942718657935556624) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 119310502109321) (lf 918839882334961728) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 1130533262130511942) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033271307) (lf 918813493921603600) (lf 8560181054193896308774) (lf 5033271307)) (node (lf 59926672416805) (lf 8265006119719660945432) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327135158293) (lf 1130484879725854732) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913395) (lf 135249057988616) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956877) (lf 864785697394393132) (lf 1153055658313941062) (lf 9731956877)) (node (lf 4362543129) (lf 7895981175048344272936) (lf 4362543129) (lf 4362543129)) (node (lf 48934106505241) (lf 1044920335634071572) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304157438144) (lf 9002749775282748817420) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48932092846089) (lf 112155421147171) (lf 48932092846089) (lf 48932092846089)) (node (lf 565315) (lf 7822338316140471222316) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 137999849750566) (lf 1843297) (lf 1843297)) (node (lf 3522863) (lf 108861583835156) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 127556637229126) (lf 2617368583)) (node (lf 22542605918217) (lf 9298059812248247402512) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 1135017065582280776) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 1062977065811017832) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167751181) (lf 900827138058944536) (lf 1044943972181000240) (lf 5167751181)) (node (lf 61026049810447) (lf 7379454321087469649950) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704738771141) (lf 1130512367516958732) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980628) (lf 1044909887320358920) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5704425491) (lf 900815587818102830) (lf 5704425491) (lf 5704425491)) (node (lf 1564827) (lf 7527136365566029725736) (lf 1564827) (lf 1564827)) (node (lf 123709622509721) (lf 972862741730230294) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178761) (lf 8707745985290935238668) (lf 3178761) (lf 3178761))) (node (node (lf 972878684850667668) (lf 1135024762163740739) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 117111478853765) (lf 117659421818926) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 140754334040102) (lf 1990885) (lf 1990885)) (node (lf 3522881) (lf 10066722838) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 101166076067876) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 711647911196475408) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8486466154191170060422) (lf 112163071557696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 1130512370469748792) (lf 7315693605) (lf 7315693605))) (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 17181868148) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 7895963151853741735960) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197523471) (lf 1130484879457419272) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484325) (lf 76974940848136) (lf 16980484325) (lf 16980484325))) (node (node (lf 43432789794823) (lf 918841536971112478) (lf 1153056756886061112) (lf 43432789794823)) (node (lf 35737416605737) (lf 112160789856286) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 747682759824424974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852597305) (lf 1153055654153191432) (lf 7852597305) (lf 7852597305))) (node (node (lf 10256777027746147745798) (lf 14228676692) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4362592303) (lf 9298167911833444024360) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 16846094424) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 127552879132686) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3359063) (lf 135251071254566) (lf 1089541)) (node (lf 10773348923200854310916) (lf 7527046280379342618640) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128106595147973) (lf 138552156323916) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 1130533261996294212) (lf 7449944167) (lf 7449944167))) (node (node (lf 92919001391241) (lf 878294295977984016) (lf 7969876235535350530084) (lf 92919001391241)) (node (lf 90068884478223274941366282) (lf 7895990173451506008088) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7718215763) (lf 1130522262853320712) (lf 7718215763) (lf 7718215763)) (node (lf 16040960233) (lf 6789077433839769534472) (lf 16040960233) (lf 16040960233))) (node (node (lf 783713206178758790) (lf 918841537642201128) (lf 1153055658179723332) (lf 783713206178758790)) (node (lf 16577405095) (lf 954849988058923038) (lf 16577405095) (lf 16577405095)) (node (lf 8191327264458147414166) (lf 738675560972320788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345131228) (lf 107761535320076) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642887) (lf 963875879145439267) (lf 14429642887) (lf 14429642887)) (node (lf 1441187619047702584) (lf 138550008840236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338127) (lf 828752501791981604) (lf 6510338127) (lf 6510338127)) (node (lf 3309861) (lf 8560181040999756775438) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 129754720993336) (lf 11074117765)) (node (lf 11745435815) (lf 9664315408) (lf 11745435815) (lf 11745435815)) (node (lf 15638012041) (lf 963875879145553984) (lf 15638012041) (lf 15638012041)) (node (lf 16577781959) (lf 1130537660177088582) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 963849490866397200) (lf 1153040263003439142) (lf 11476787339)) (node (lf 103915460010125) (lf 7896125281440327368728) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135043605) (lf 16845471756) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 7305649318299359805448) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 918828887084204067) (lf 9076843038133824847960) (lf 1204243)) (node (lf 12416524441) (lf 7084333443002902364200) (lf 12416524441) (lf 12416524441)) (node (lf 53332287332377) (lf 1130534358286712852) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 8707610877302113878028) (lf 3219847) (lf 3219847))) (node (node (lf 10330573028832560971784) (lf 963882476215304259) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1614019) (lf 963864884029276204) (lf 1614019) (lf 1614019)) (node (lf 23623114846) (lf 891803996086911014) (lf 23623114846) (lf 23623114846)) (node (lf 3309873) (lf 134150351650836) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 127557845188696) (lf 4765048839)) (node (lf 57727649128487) (lf 954842291477528592) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495254455082844172) (lf 963882476215320652) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16040943819) (lf 1099005862830047336) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 954846689523949592) (lf 1044953867785797680) (lf 95117487743109)) (node (lf 91277957943850287122137102) (lf 8264898036627138740254) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330671253) (lf 1130531059214909452) (lf 121510330671253) (lf 121510330671253)) (node (lf 138554908639444) (lf 1153022668803866632) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 10182981044251920580612) (lf 954870335063883822) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 2056371) (lf 8265006128515753967656) (lf 2056371) (lf 2056371)) (node (lf 119311307448473) (lf 1130534358420930582) (lf 119311307448473) (lf 119311307448473)) (node (lf 3326217) (lf 1153030365653811212) (lf 3326217) (lf 3326217))) (node (node (lf 1302683) (lf 6346364587667236257808) (lf 1302683) (lf 1302683)) (node (lf 7822338331541218279556) (lf 7527136368864564609070) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 108862053597232) (lf 1990887) (lf 1990887)) (node (lf 3227973) (lf 118757322850326) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 129753378816036) (lf 1335429)) (node (lf 319523) (lf 92368640737296) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 123158187999296) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 1071957876786708536) (lf 15906709733) (lf 15906709733))) (node (node (lf 79791760605869320014209030) (lf 3539325) (lf 7305658340891777351716) (lf 79791760605869320014209030)) (node (lf 101716168319113) (lf 94568200896536) (lf 101716168319113) (lf 101716168319113)) (node (lf 12322920488879339913230) (lf 738675560167014408) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 15906480301) (lf 8559919828922833928200) (lf 15906480301) (lf 15906480301))) (node (node (lf 87420906365067) (lf 963877533244899358) (lf 1153030369411907652) (lf 87420906365067)) (node (lf 11215908654132681343016) (lf 123155906297886) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 135804250415315) (lf 891797947900542990) (lf 135804250415315) (lf 135804250415315)) (node (lf 1693418338862694456) (lf 7305550241306580729868) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10268893331) (lf 14362894422) (lf 10268893331) (lf 10268893331)) (node (lf 516143) (lf 7527055302971760164908) (lf 516143) (lf 516143)) (node (lf 2056403) (lf 16846258284) (lf 2056403) (lf 2056403)) (node (lf 3440925) (lf 17181032462) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 13288128560) (lf 4630585349)) (node (lf 125905692565637) (lf 9297933711458680799248) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512009) (lf 16912449614) (lf 13490512009) (lf 13490512009)) (node (lf 7986864231) (lf 1130538759554515012) (lf 7986864231) (lf 7986864231))) (node (node (lf 6198790635083801870468) (lf 10939924496) (lf 1153040262869221412) (lf 6198790635083801870468)) (node (lf 11745452171) (lf 10201186328) (lf 11745452171) (lf 11745452171)) (node (lf 16309199059) (lf 1130533257969762312) (lf 16309199059) (lf 16309199059)) (node (lf 1958121) (lf 91268592222216) (lf 1958121) (lf 1958121))) (node (node (lf 26939175854089) (lf 1008898681950502947) (lf 9076770970644182138950) (lf 26939175854089)) (node (lf 1107989974287270054) (lf 9298167906335885885470) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798001593970114710) (lf 137998641790996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9335178535360133824700) (lf 129751768203276) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31337759301653) (lf 918844288233209928) (lf 31337759301653) (lf 31337759301653)) (node (lf 141300197728441) (lf 7822284272944942678060) (lf 141300197728441) (lf 141300197728441)) (node (lf 778327) (lf 1130512369127571492) (lf 778327) (lf 778327)) (node (lf 3227943) (lf 1153052356020912142) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 108864805060676) (lf 13221798021)) (node (lf 15503532199) (lf 138548129792016) (lf 15503532199) (lf 15503532199)) (node (lf 5302231115) (lf 8265105220901695832128) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 1044953871208480856) (lf 1908841) (lf 1908841))) (node (node (lf 1140957195) (lf 878296495538143256) (lf 1044936275599491120) (lf 1140957195)) (node (lf 1062944631225090188) (lf 7896161310237346398232) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 1130494775330652172) (lf 119311307530437) (lf 119311307530437)) (node (lf 16309182643) (lf 6789149491433807593480) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570224147) (lf 107213927071788) (lf 9076897081329353392216) (lf 5570224147)) (node (lf 1414164371881738282) (lf 8264925063722461151272) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6510288969) (lf 16845553686) (lf 6510288969) (lf 6510288969)) (node (lf 3326211) (lf 972854491231944716) (lf 3326211) (lf 3326211))) (node (node (lf 119307280507017) (lf 116553870327875) (lf 119307280507017) (lf 119307280507017)) (node (lf 1613893) (lf 8265105209906579554348) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 1044926383417786406) (lf 15101305049) (lf 15101305049)) (node (lf 3359035) (lf 7969822183543728963604) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3211631) (lf 135254426697816) (lf 13355786375)) (node (lf 31339370061861) (lf 6420178589958019465240) (lf 31339370061861) (lf 31339370061861)) (node (lf 14832738501) (lf 9298167931624653324364) (lf 14832738501) (lf 14832738501)) (node (lf 1941613) (lf 140754334580840) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 1134996726496591896) (lf 140751984590896) (lf 774698310208405636)) (node (lf 855780147877691534) (lf 7379472335485979164702) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406036) (lf 1130534357749841932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974935) (lf 1153029265873731592) (lf 974935) (lf 974935))) (node (node (lf 954846693886673028) (lf 12885426211) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150015983770) (lf 7822320299542938452008) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 977398781112287384) (lf 16845668388) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293453) (lf 1153040261258608652) (lf 3293453) (lf 3293453))) (node (node (lf 19059408916) (lf 7379382255796850196496) (lf 19059408916) (lf 19059408916)) (node (lf 1630279) (lf 9298023799943902789678) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 127553751547952) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 17181098006) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 11140464678) (lf 1335431)) (node (lf 1368227) (lf 756683907470262288) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 116561655005256) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 140754334187576) (lf 16443613413) (lf 16443613413))) (node (node (lf 110510650499207) (lf 3441023) (lf 828752495148138532) (lf 110510650499207)) (node (lf 828755251310133384) (lf 7895981166252251250712) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679505) (lf 85221278351368) (lf 1679505) (lf 1679505)) (node (lf 7449960527) (lf 7969633025762309292040) (lf 7449960527) (lf 7449960527))) (node (node (lf 96217938927759) (lf 878296496611885096) (lf 9002983993249698086980) (lf 96217938927759)) (node (lf 1378164161560985618) (lf 864777995108745246) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 122610110881943) (lf 1044920335231418382) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056435) (lf 6051198665889813790732) (lf 2056435) (lf 2056435))) (node (node (lf 10268893319) (lf 15033983072) (lf 10268893319) (lf 10268893319)) (node (lf 12953575583) (lf 8264925065921484406828) (lf 12953575583) (lf 12953575583)) (node (lf 9224371956932425629850) (lf 16846323828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359007) (lf 972855590743572494) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 15972810800) (lf 2483200005)) (node (lf 1026913085091496068) (lf 7527055287578597376016) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564270277) (lf 123159664394326) (lf 14564270277) (lf 14564270277)) (node (lf 6912794663) (lf 1130522267014070342) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454317793767399558) (lf 864780748316999696) (lf 1044926379994775590) (lf 7379454317793767399558)) (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (node (lf 8929188018558074372242) (lf 1130538755527983112) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2105581) (lf 108860778528776) (lf 2105581) (lf 2105581))) (node (node (lf 1225005488064806924) (lf 11543085091) (lf 1153049061244076102) (lf 1225005488064806924)) (node (lf 1107989973884518550) (lf 7379472340983537303592) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332287348809) (lf 1130511268542185492) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249050849) (lf 6789140486433576091660) (lf 17249050849) (lf 17249050849))) (node (node (lf 48932092846103) (lf 963880277192015939) (lf 48932092846103) (lf 48932092846103)) (node (lf 140750441922748) (lf 7527172396562072010796) (lf 140750441922748) (lf 140750441922748)) (node (lf 778271) (lf 1130533259848810532) (lf 778271) (lf 778271)) (node (lf 3244331) (lf 91269397528596) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1543577607) (lf 3342691) (lf 134153572876356) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 8265006115321614434320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053954476615417994) (lf 7822338331533634011208) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257833) (lf 1130534362850115672) (lf 15638257833) (lf 15638257833))) (node (node (lf 5167521805) (lf 864774695634100248) (lf 972885277557686320) (lf 5167521805)) (node (lf 1433647) (lf 6346436652957855711262) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 1130504670935449612) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566565) (lf 1153012773199069192) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 11678277678) (lf 1153056760107286632) (lf 14161207443)) (node (lf 1548443) (lf 116559507521576) (lf 1548443) (lf 1548443)) (node (lf 103971162662587912732344344) (lf 1130504671606538262) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3482023) (lf 8707691942095406694412) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007061) (lf 963886874261880899) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926681079912863791333380) (lf 109962840309806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 1071947981182058534) (lf 876647) (lf 876647)) (node (lf 3375425) (lf 9002983966861419020308) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3342703) (lf 134155988795496) (lf 11208417415)) (node (lf 57728185999397) (lf 711652309242986520) (lf 57728185999397) (lf 57728185999397)) (node (lf 121509793800333) (lf 1135030259721961550) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792429613) (lf 140754334613612) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918828891447050372) (lf 878296495940796446) (lf 140753998102576) (lf 918828891447050372)) (node (lf 1071961176664227982) (lf 8264916051025648255006) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 1130538755796418572) (lf 1761367) (lf 1761367)) (node (lf 135805928259798) (lf 1153030365385375752) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 116558434312324) (lf 13423370312) (lf 116558434312324) (lf 116558434312324)) (node (lf 8389140541) (lf 7896125290236420390952) (lf 8389140541) (lf 8389140541)) (node (lf 778315) (lf 2056240) (lf 778315) (lf 778315)) (node (lf 3457297) (lf 81373390077966) (lf 3457297) (lf 3457297))) (node (node (lf 1288063580368977934) (lf 9297843639466133225488) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 56630687948871) (lf 8265060175009817395246) (lf 56630687948871) (lf 56630687948871)) (node (lf 8929278100447367282850) (lf 130852286480432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342663) (lf 8560181045397803286550) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 9076897045045469675542) (lf 90119)) (node (lf 855771350710796430) (lf 7084261372214724771856) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035945575462789314) (lf 9298122879135705120814) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258149) (lf 882806692436803640) (lf 7047258149) (lf 7047258149))) (node (node (lf 40133852274697) (lf 3187075) (lf 135255903092846) (lf 40133852274697)) (node (lf 57728185999369) (lf 92369177608216) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197556239) (lf 698136016694919176) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980484331) (lf 140754334679156) (lf 16980484331) (lf 16980484331))) (node (node (lf 43432789811215) (lf 878307491057238046) (lf 8560262128882793775160) (lf 43432789811215)) (node (lf 35737416622121) (lf 8264925058224903012382) (lf 35737416622121) (lf 35737416622121)) (node (lf 65426781003799) (lf 10403037198) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986815033) (lf 9076842994153359736840) (lf 7986815033) (lf 7986815033))) (node (node (lf 47830836371475) (lf 14227767331) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980123837) (lf 9298113868637915480104) (lf 16980123837) (lf 16980123837)) (node (lf 2056413) (lf 13288824902) (lf 2056413) (lf 2056413)) (node (lf 3277079) (lf 107761669537806) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3424597) (lf 127554489745446) (lf 1335443)) (node (lf 10773348923201055662114) (lf 94567664025616) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12101460469257547055112) (lf 116561923440716) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15369543845) (lf 1044942876092203076) (lf 15369543845) (lf 15369543845))) (node (node (lf 92918464454789) (lf 684626312694005776) (lf 140748494602276) (lf 92918464454789)) (node (lf 1044936279962452104) (lf 7527055291976643887128) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 123158994157712) (lf 1130511267736879112) (lf 123158994157712) (lf 123158994157712)) (node (lf 16040943791) (lf 6789068426640514777096) (lf 16040943791) (lf 16040943791))) (node (node (lf 783705509597364358) (lf 13087604776) (lf 1153049061109858372) (lf 783705509597364358)) (node (lf 12416606359) (lf 9298059819944828796958) (lf 12416606359) (lf 12416606359)) (node (lf 135804653068487) (lf 140747891392526) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436585663037500) (lf 91268860657676) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10671546503) (lf 918839882200670272) (lf 10671546503) (lf 10671546503)) (node (lf 35738356228145) (lf 116559775957036) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353229) (lf 747687708499165220) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 7969876223440722624526) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 108863999754296) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 105562780467216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595131529) (lf 7896125303430559924288) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 1071965573368102982) (lf 16577847527) (lf 16577847527))) (node (node (lf 5033287691) (lf 918841536031588368) (lf 8560262118987189125158) (lf 5033287691)) (node (lf 59926672416781) (lf 9298023787849274884120) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327403610181) (lf 698140415009931276) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679251) (lf 17180983304) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956873) (lf 878307491996762156) (lf 8707908156658962727000) (lf 9731956873)) (node (lf 3825541145) (lf 8264916056523206393896) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 1130531059751780372) (lf 5973401625) (lf 5973401625)) (node (lf 3162371) (lf 1153011673955860492) (lf 3162371) (lf 3162371))) (node (node (lf 10330573011789929414664) (lf 112155421147203) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 581699) (lf 7896125292435443646508) (lf 581699) (lf 581699)) (node (lf 193520556818520) (lf 1130504672680280102) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178801) (lf 118757188632596) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764852231) (lf 3342697) (lf 134153707094086) (lf 4764852231)) (node (lf 57727112241189) (lf 918813494055895056) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495254455082893380) (lf 7896161336625625464904) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7449960523) (lf 1130533264412213352) (lf 7449960523) (lf 7449960523))) (node (node (lf 81000834017446539126980612) (lf 918817891968114712) (lf 1062958370958917680) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 7527028273677414498334) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307415701) (lf 972862741059141644) (lf 119311307415701) (lf 119311307415701)) (node (lf 138554908754148) (lf 140746615554056) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1677893637) (lf 900827139535339566) (lf 1677893637) (lf 1677893637)) (node (lf 2056383) (lf 864783492666884136) (lf 2056383) (lf 2056383)) (node (lf 119311441666201) (lf 1044920335768289302) (lf 119311441666201) (lf 119311441666201)) (node (lf 3211529) (lf 1153029266142167052) (lf 3211529) (lf 3211529))) (node (node (lf 7969822186296669536392) (lf 1135024766928781398) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 125908377247941) (lf 123156980039726) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 138001057775664) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 101165136543766) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3539277) (lf 107763145932836) (lf 1106053)) (node (lf 8191210140077751713934) (lf 7822131135164449013776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1035945575395639430) (lf 12885540928) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 1130522266074546232) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 17181884534) (lf 79791760533807327459983364)) (node (lf 101716168335497) (lf 8264898033328603856920) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322920488879339946054) (lf 1130485978969063432) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 15906676909) (lf 7231754255613330292744) (lf 15906676909) (lf 15906676909))) (node (node (lf 43433863536647) (lf 107212987547678) (lf 7969885260326791331908) (lf 43433863536647)) (node (lf 26941055115281) (lf 10603839518) (lf 26941055115281) (lf 26941055115281)) (node (lf 103366625961301253300994070) (lf 1130494775464869902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852466233) (lf 78074720927756) (lf 7852466233) (lf 7852466233))) (node (node (lf 10256777031044749778950) (lf 14362001443) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 4362592287) (lf 95669054717996) (lf 4362592287) (lf 4362592287)) (node (lf 2056415) (lf 15570526312) (lf 2056415) (lf 2056415)) (node (lf 3522841) (lf 129751902421006) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3408215) (lf 17181229094) (lf 872488965)) (node (lf 95119098552453) (lf 774698305979777040) (lf 95119098552453) (lf 95119098552453)) (node (lf 110514274869385) (lf 14227767374) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986815079) (lf 1071964473856475204) (lf 7986815079) (lf 7986815079))) (node (node (lf 110511187435657) (lf 774708755769425936) (lf 8560181053094384680996) (lf 110511187435657)) (node (lf 11745468587) (lf 105563317338136) (lf 11745468587) (lf 11745468587)) (node (lf 5839151123) (lf 1044920334828765192) (lf 5839151123) (lf 5839151123)) (node (lf 17248936173) (lf 7969669054559328321544) (lf 17248936173) (lf 17248936173))) (node (node (lf 1187857) (lf 92364211552291) (lf 8560262136579375169606) (lf 1187857)) (node (lf 16577405079) (lf 963857187447881758) (lf 16577405079) (lf 16577405079)) (node (lf 9076798002144061571222) (lf 747682760227078164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131196) (lf 108861046964236) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7895918115861830975622) (lf 963875879145463872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1441187619047702576) (lf 7379562415175108132908) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 794719) (lf 882795697320525860) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 8560262105793049591822) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 134152767569976) (lf 13221601413)) (node (lf 96218610196615) (lf 116557896908816) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107668906121) (lf 1008911876090347584) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 1107994370387132486) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 963877532305375248) (lf 1153049059096592422) (lf 13624270987)) (node (lf 130303739076749) (lf 954846689524039704) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623812) (lf 738675560435449868) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443662515) (lf 7969732104954111623176) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 918828892922937388) (lf 1153049062452035672) (lf 1543675923)) (node (lf 106115288604825) (lf 7379481348182792060968) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973385289) (lf 1130537656821645332) (lf 5973385289) (lf 5973385289)) (node (lf 3227907) (lf 1153012773467504652) (lf 3227907) (lf 3227907))) (node (node (lf 84122774184073) (lf 1008918477656555596) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630403) (lf 1008900880974069804) (lf 1630403) (lf 1630403)) (node (lf 23623114840) (lf 1130512369261789222) (lf 23623114840) (lf 23623114840)) (node (lf 3326257) (lf 135249863294996) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9597689991) (lf 3309933) (lf 129756868477016) (lf 9597689991)) (node (lf 31338833174537) (lf 1134986279256702992) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980293) (lf 1008918473160114252) (lf 13758980293) (lf 13758980293)) (node (lf 16040943787) (lf 1130537662458789992) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787525) (lf 954870333587488792) (lf 1062968266563715120) (lf 112709673787525)) (node (lf 96218744414351) (lf 6420241643651337650206) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 1062934733606715404) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 7305793433487435923464) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235091) (lf 963865983540813870) (lf 117108257235091) (lf 117108257235091)) (node (lf 1400987) (lf 9298023796645367906344) (lf 1400987) (lf 1400987)) (node (lf 123709622395033) (lf 1098963531296833558) (lf 123709622395033) (lf 123709622395033)) (node (lf 3178765) (lf 8560262104693537964044) (lf 3178765) (lf 3178765))) (node (node (lf 1269907) (lf 6420151563962208682000) (lf 1269907) (lf 1269907)) (node (lf 8412634141899923931268) (lf 7822284274044454305838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 138001997414448) (lf 1892547) (lf 1892547)) (node (lf 3260741) (lf 127553416003606) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 134151425392676) (lf 1597573)) (node (lf 352291) (lf 7084306408210998558736) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 138551351017536) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 1130534360702631992) (lf 16443580645) (lf 16443580645))) (node (node (lf 79791760605869320014209028) (lf 3359103) (lf 7969741127546529169444) (lf 79791760605869320014209028)) (node (lf 128105521160357) (lf 7084324427007554584600) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679561) (lf 1130493675550572552) (lf 1679561) (lf 1679561)) (node (lf 139104127393965) (lf 1152998479547695112) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96216999387275) (lf 1134993975838007326) (lf 8560262135479863541828) (lf 96216999387275)) (node (lf 11215841098488869093392) (lf 138549069316126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748119) (lf 1130512367651176462) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693418338057388088) (lf 7969633027961332547596) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 87421443301511) (lf 15033172003) (lf 87421443301511) (lf 87421443301511)) (node (lf 516127) (lf 783720898397323308) (lf 516127) (lf 516127)) (node (lf 1728667) (lf 15973179502) (lf 1728667) (lf 1728667)) (node (lf 3473693) (lf 7969741115451901263886) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 14496235568) (lf 1409392645)) (node (lf 774711505958748292) (lf 95667175669776) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128107668906183) (lf 117661971955796) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927751) (lf 140750642962500) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379382255801213173892) (lf 9664225296) (lf 1153049058962374692) (lf 7379382255801213173892)) (node (lf 15772016811) (lf 116558433779736) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 1071941932593037320) (lf 14295916691) (lf 14295916691)) (node (lf 2105583) (lf 9127198728) (lf 2105583) (lf 2105583))) (node (node (lf 26939175837705) (lf 1135014319756378152) (lf 1153040265150922822) (lf 26939175837705)) (node (lf 1107989974287270038) (lf 6420241649148895789096) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1777753) (lf 828747553519894548) (lf 1777753) (lf 1777753)) (node (lf 210014640652382) (lf 134149814779916) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 48929945346069) (lf 109956397858883) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115624304824) (lf 7896071249239915102252) (lf 106115624304824) (lf 106115624304824)) (node (lf 6376054815) (lf 972867689868099620) (lf 6376054815) (lf 6376054815)) (node (lf 3260711) (lf 82473304375316) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7231862348606289805445) (lf 3228003) (lf 118760409858116) (lf 7231862348606289805445)) (node (lf 127004935774343) (lf 7527136352371890192400) (lf 127004935774343) (lf 127004935774343)) (node (lf 99740291179273090748661770) (lf 9298122889031309770816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274537) (lf 1130531064315183192) (lf 7047274537) (lf 7047274537))) (node (node (lf 3020005387) (lf 783709901133471768) (lf 1062950674377408560) (lf 3020005387)) (node (lf 1062952877763674252) (lf 8265096191712208519192) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704738771155) (lf 85221546786828) (lf 134704738771155) (lf 134704738771155)) (node (lf 9224480056519836713138) (lf 7305658325498614562824) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 963864884029186092) (lf 1153055659521900632) (lf 10134659219)) (node (lf 1564861) (lf 9297942731852075089960) (lf 1564861) (lf 1564861)) (node (lf 53332287234073) (lf 738675561106538518) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 1044912086343614476) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007063) (lf 117653516173379) (lf 119309428007063) (lf 119309428007063)) (node (lf 46734412161093) (lf 9298122878036193493036) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821469) (lf 1130531060959739942) (lf 17248821469) (lf 17248821469)) (node (lf 3391803) (lf 7305793440084505690132) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134610055) (lf 3244399) (lf 17181638744) (lf 10134610055)) (node (lf 26940786647049) (lf 86871619387416) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906480325) (lf 963886874261880910) (lf 15906480325) (lf 15906480325)) (node (lf 68726792478797) (lf 1071986464089030764) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918813498284261508) (lf 1134990677303123992) (lf 140753058463792) (lf 918813498284261508)) (node (lf 1071961176664260774) (lf 7527046288075924013086) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9002984002601856041108) (lf 1098963530625744908) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798679) (lf 7969885227341442498568) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558434312338) (lf 12886237248) (lf 116558434312338) (lf 116558434312338)) (node (lf 1548349) (lf 7896107275837910876200) (lf 1548349) (lf 1548349)) (node (lf 1008925627905540248) (lf 11141341222) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244303) (lf 1153049057351761932) (lf 3244303) (lf 3244303))) (node (node (lf 19059408908) (lf 7526956208386795044880) (lf 19059408908) (lf 19059408908)) (node (lf 47834058006599) (lf 7527172397661583638574) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 138004279394352) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 1098960780235505686) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3293523) (lf 101166210285606) (lf 1597575)) (node (lf 1400995) (lf 7895963147455695224848) (lf 1400995) (lf 1400995)) (node (lf 57730333745221) (lf 117661166649416) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 891820488761327684) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001325703) (lf 3473791) (lf 891802890870849572) (lf 92919001325703)) (node (lf 1044936279962468516) (lf 9297933715856727310360) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1843401) (lf 137997836484616) (lf 1843401) (lf 1843401)) (node (lf 7449927759) (lf 8559928836122088685576) (lf 7449927759) (lf 7449927759))) (node (node (lf 96217938911371) (lf 878297596123529256) (lf 9076770969544670511172) (lf 96217938911371)) (node (lf 1466515) (lf 7896071241543333707806) (lf 1466515) (lf 1466515)) (node (lf 135804250415303) (lf 1130531059349127182) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056427) (lf 1153002877862707212) (lf 2056427) (lf 2056427))) (node (node (lf 14429659287) (lf 16912769148) (lf 14429659287) (lf 14429659287)) (node (lf 1564847) (lf 105564659515436) (lf 1564847) (lf 1564847)) (node (lf 15101305045) (lf 16510050422) (lf 15101305045) (lf 15101305045)) (node (lf 3408159) (lf 1062927584633159694) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 16375513136) (lf 4630683653)) (node (lf 1026915284114751620) (lf 783705505234534416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638012101) (lf 138552827412566) (lf 15638012101) (lf 15638012101)) (node (lf 16040927463) (lf 1044943975603830854) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454317793767399556) (lf 864770297789153296) (lf 140748628820006) (lf 7379454317793767399556)) (node (lf 26941055131661) (lf 7527136356769936703512) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 140754333794312) (lf 1744981) (lf 1744981)) (node (lf 2105577) (lf 118756383326216) (lf 2105577) (lf 2105577))) (node (node (lf 1225005488064806920) (lf 11544059948) (lf 1153051260267364422) (lf 1225005488064806920)) (node (lf 1515577) (lf 7527046293573482151976) (lf 1515577) (lf 1515577)) (node (lf 6510288983) (lf 891797948303196180) (lf 6510288983) (lf 6510288983)) (node (lf 17249050817) (lf 7231862344203410636812) (lf 17249050817) (lf 17249050817))) (node (node (lf 31337759285257) (lf 963880284506996808) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922744) (lf 900814488709169196) (lf 140750441922744) (lf 140750441922744)) (node (lf 15101321431) (lf 1071946881670430756) (lf 15101321431) (lf 15101321431)) (node (lf 3506477) (lf 9932505108) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 135253084520516) (lf 2617319431)) (node (lf 1384489) (lf 7527172381168909221904) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 8265060189303468556360) (lf 1679437) (lf 1679437)) (node (lf 15638241449) (lf 1130537661385048152) (lf 15638241449) (lf 15638241449))) (node (node (lf 42334217707533) (lf 864774695835664408) (lf 1044942872669356080) (lf 42334217707533)) (node (lf 26941189316623) (lf 6420223629252828135454) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510599237829) (lf 882790748511567884) (lf 121510599237829) (lf 121510599237829)) (node (lf 8389566549) (lf 882780298319101960) (lf 8389566549) (lf 8389566549))) (node (node (lf 7748434236364146507923) (lf 13087653934) (lf 1153056760912593012) (lf 7748434236364146507923)) (node (lf 2056381) (lf 117659019165736) (lf 2056381) (lf 2056381)) (node (lf 123709622509781) (lf 882790749182656534) (lf 123709622509781) (lf 123709622509781)) (node (lf 3514795) (lf 7305793435686459179020) (lf 3514795) (lf 3514795))) (node (node (lf 119309428007049) (lf 963886881576763476) (lf 119309428007049) (lf 119309428007049)) (node (lf 97926681115941660810297348) (lf 112161863598126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1130534359494672422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408193) (lf 1153040261795479572) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 135255500439656) (lf 13355901063)) (node (lf 57727112224777) (lf 7822131139562495524888) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 8265105231896812109908) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 1130537662861443182) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891648401540) (lf 10940039198) (lf 8560172056890246201400) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 95668115193886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254343) (lf 140747891376140) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913385) (lf 8560262102494514708488) (lf 7986913385) (lf 7986913385))) (node (node (lf 1237015) (lf 13691543628) (lf 1237015) (lf 1237015)) (node (lf 499757) (lf 8265060171711282511912) (lf 499757) (lf 499757)) (node (lf 190221820510282) (lf 12349300792) (lf 190221820510282) (lf 190221820510282)) (node (lf 3178773) (lf 90169483231246) (lf 3178773) (lf 3178773))) (node (node (lf 1288081172555022350) (lf 6198817656675055681552) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 47834057990151) (lf 954858784151945262) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876069) (lf 138004682096688) (lf 1876069) (lf 1876069)) (node (lf 3408201) (lf 9002902903167637831702) (lf 3408201) (lf 3408201)))))))
set_option maxRecDepth 524288 in
private def p33447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb7c12352cb85ba04b2964c7fb2582091a963c04b24654b161e3863b09fe100a3fac7f50372221c3b28092a58747443fb52c190861ee22f9c5f30d55147628e85170b394afe920885ea57b0b841235243878a183c26383de8a670f3c21792428a6314c42c58532a3cf02048f352bb8ac64ae6259852ea56f1b2c31185fca56b13241ef52458c4613949225189879a4622959c63b0a16100a958c86501261dae421876a86c3075403880ba8677193403a840c86730ce41b0833aa55f010c0a19284a55b185c3315235842648d2953c215254d1dde4408776a557003c0d752a9842a09bc123926301254a9e31980690491101e1e784068f0f21e43c352a58536113c05e52a380f6102a950d17304014a7e0cd85c30a5d4a7628f8406a5374a6c60b8381173d4a6e1be83791759412694d8fc10382412294dc1bf038a3f1a94cd2992536404c13d904aa53709fc143900ca5333b0475c827d1d654a5e10d804d046d4a561c785b124494a4e1a38343155d1bb60ab81728dd31bb42f286e8a523189c11f44dd89ba1672947c0c901e94a3636586e6a5171b2c31186e6a5130e7c19948678fb6219a114c21300720b2411452878192049a942c0c901f14a0e38d8744a5030e6c8f0527f86b60d8c1de47d986aa1f9c3ec527d8dfa0cc4296527b865e14b293cc0c901ed49de0f880f6a4eb12d436b527381920492938c21f056200aa928c06124a149be1cd83b6a4db00742fe526b8c7a10061e38400a4d30f1c0368402a4cf0d741b782d0a4cb087432585fca4c704ac3b2526182ba145c25e525f851e192c039825ca4bb295436f8a4ea4b702443d4c7a924b322243b347cb91021f2a92bc65b048e4956095885ea4a7221c3e35251878e1004048924f8fea221c3b2524d8dfe3672925c01b00420492924c2af05e9491e2678891104f22144135245879a1114921c04907e122362fe871d0da216723acc88d0eb2211c2e5488391221c543adc75b11050f761e283dca483221c3fa5009a482402481382612025402613c826d20114906805903904ce407291fc213045148f603880b6a46f1c7491b523b9b3e362c3828d8ea4731dcc3d552378d9a167291ac607007a08aa919c15702e948c622a846881ff066c2e1820e81f703ec00880fea3170e848c55225a44a172a917c3930222080a90ac38d242948b637186e10bf948ae37a8736a4530e0433f8724a44f1734912c3af0e67213442787e2841707b410543c18b4e1cca0bec71b0e621ccc365861d0bf905de0bb801302f90efe10d80470c4a0a5411e40bf87820d5c1df40bd817e003c05e474d80a60fb23a5c00d0e9a1d2a911c66d08b9103e03f840ea443173490fc73b243b45c4422478d910a1e32207c3cf0a521934207521b8c320faa908c061026e484481a52198c0e08a2908c13700ba3f9409b805f00b248428fec3cf23f948461e7901d0ca24842275c51f0819136e26d84eb0b39485e1908374a42b0df41d74409879e1022909c42923e5484690091f3081e40e42188529206e1c14820520f879a086c02a802aa41b12cc2ce520b885a47fa904c2af05a121ce44388729a4b3494691859ca40f480c43052058c4e01541f747f190861fc2901c8890f51102629084310811480621991ff8c8647ca8fec521086210328fdc15906e947e60ab87af80a205e23abc7570f5d03460f880d0a3ef033c09251f5879e10228f9c3cf081547c632491ef8ca20bda8f3c3cf23cd47b6117802a8ec31e942e6876110a147961ad82fa8f3b47943ce51eb8d360bea8f4c491230f1d743d04815a30e20528f3c6510815479644c8844a3c705bc0b8802aa3c30abc17d51df8b4613ca8eec3cf081d476e1e78651081d47663f6877391021dca8ebc3870779204644c88108fdf05b43f7878190f21e02436c88110d9475636586e4a3a71c6c39951d191121faa005c00b0002182c34283dd10da22043f6482d913220b28e7c793108d1d763ae8814a39b45f44234833909e20ca8e5c7f110861eb28e4c385235d20d63f588891069471e3f5888910c147160f681f10249470e1c8839517d5470615782f6a37f46fc385870d209146fe825870f20d946f682790730e2241f28ddc75f1125225e0fb872501a619d48d747638ec6225c39d51b9a2e2222a8dbc385076d46d61a783b6a3670cf41b482fea363087c1108374a35746ac1d651af855e0b5a8d6c19f03c546ae8b6873aa3531c6c1c486970e69469e38086ff20d9469603780b9002204928d1c077024946863829036a33f46441d6519d8eba1df409e519b8fbe1e4e4478792a3330df41bc8bc0a32f0f441e9859ca32b0e048b4519383ea1c8c0b086d909e946468be87dea31f0d14558518d869a07a28c5c1ed0332082a8c4c62307e1214e3d3812b910e1ec2094c129003204aa1d5c8a307561f963b087e48f8b1d843e247498e92214c2ef518790fe227a8c2c34d013e06740f447c38e760bac44f887f0f85460e2de873a8f8322643e0518182ae00aa106c1ed041945fe25984f4a2fb223c446517b840645e63ee917791321e728bac20322e722843d1c84f0f4545c644c8896a2df0ebc8b6c89711321f728b5c3af01b61e663f181f70ebf1d7c3cc516981b607dc8b3c13d0f26223c3bd43b38b5a17321d8c3b306a60ec28b2c37b03e9458e2d8838f04014586339836f0b39) (ReplayFast.packedGroup 6 0x4dae40188468ff3019c98082e30ff14da6327825ca6cf0adc2fe536582be00aa9b1c4ef07e54d8613492d0a6bf0e741de51d98c16030c01d82c701ce47641ee532380d24c8a9aec81b0f214d6e1cd83baa6b3167c279535788be0f6a9aac66910992b9630783de95172a2c5bb818515c94d4e3028886a6a30b7c123474f86ae0cf2089c74f02254d3e024934d8c320fba9a5c6410cc54d261ce8206a68f0a0c805533f819603da97bc64125ed4cde149807301714cbe32092d2a1230c7c0af4777a12242a4849826d21391d3e3bb874ea63f4b0c20147a58f4a15fa97dc5c104114bc62779188a5cb01d48fa51bd80ea46f26dacdb31b6a16728d9c39f23654b361b4833ca5934acc302803f10c247441ef52c18c62100295bc06505be18cc12352b38c0a196a954d26b24fb4b0496852578c3e0fba91bc743017d48ae1d090a38b820832848d091214609a484c509184e20a0c84852198c9609723c0c781001946fe328840ca37b190c2065169836e4bc28b0d197246d2266327927c911f017c954488986fe45a2443c63324ad2206300932e90ff18dc964487980da4bea42ec71f22c1216e8df91bc90b30f3499f485780b64c7a427c05f259921361e692b6908701b49724841878e4aca41fc3a5252505660ac8172907b084c90c48398b6a48aa113c213044d08b6109822c844b084c112422b842608aa1edc3c507b50f861e283e0849708541254243842a090a201c3c70805091e10a8246848b08541224405878e10123f3c41f266d1e963f387a48f371f9c3cd478f8fce1e3a40cc84f10312036427884c8fb7213c40647518fb61d423aac7db0ea91f3e3ed87ce8edb1f6c3b647d190861f4222bc84308ad1d4e42187528ff7210c3fd478990861e223bac8430ee9202e43f880a900321fc400477d90fe1df2401c88f10050d564478354900f223c403481b9132206a3dec8790f790ab644082ac863b222418e477191121dc23e9c8870fa51d1e44387468bbf21742ef483790b6177a410c8590bbd207e42b85de8aff21042bf481d907a15fa40dc8370afd206641f857e900720e42bf44b1904212c23ebc81b09611f4e40c84b08fa3207c25847bd903a12c222bc80308ad0d563eb8354863b1f4418e47518fa60c72156c7bd055900363a8800c8e9f1d3c00647478e8e00323a9c75300191d563aa800ca68b1924203530180ce4c02952c1df25494b4603692d086770f3c19d52e188364b82951c3cf25454a4610d9290a4bf087492f52758e3a49d2114c60d045149861e99260a4d701b493540ff83da03fa911c3d124450f0638d83c0a45f16ec917523584fa48d23a6c3cd0e994d0e1cd91b6881301fc204521b879a486a8fec07f23f9057e0f7815e8daf1c7436b42bb843e0aea12ec21d04b911761e8845c847f086c11f423d843608f211cc21b047108ee10d823a87db0f341f643f3879a0fca339c71f0ce51cc638d87308e5f1c6c397472d8e361cb2206c3cf081912f61e984bc846f086c11b420983da0822107c1ed041d081e0f682068e6b1c6c39a534187061c8a1f7c3cd07dd0fae1e683ea8a5319342945205879a48128d4c5a723514cfe23c83eea67b0da41b1833485b7064c01542d585aa0d6c16d533b885e47ca95ac41f25694ce632691f2a66f00fc95a525784da495a99ac075266719248f9533188720f3c28f833a88fb187c23e47bb8fb61eea997c2830cb54c8e1389322a65b160c295532b864a0dd2994c5fb0be21bf292bc21505c2495a92ad2550cb548862d79220a64f004409353258e961fda94ec64d253920964478824a56b0f1430292b4910b0f1c4425237a46e16740ae84bc89db02048ed415b82b6167226ec4ed09b90f7e1e283de849308541245323842a18cc12452c9842a4c0417392c8a64304c404852bd8062070404948858a02100a41dc215257920c62bf8831110a20ea98fc63325994c7603d91dca6371814316865aa63304dc04840978d96188c04b53178c9e1bf2433c76d10ce196a98ac8670ed94c1e0ec9306a5c7498c04645278a4e4b8a26cc4d90b3914a61e7807f0a52103242ac6a50bbe21d44448854a627168c27a53118c86102e1e7807508154c3e33286a490d722244354877910221da986c2c70c161194976530b8f620c5a984c1db260f011405d487d8d4a1eec3ed887ca59f18649675305858e119407352cf89ce4b3a3eac8990faa0d52981c14f036e132401f816ca59b085413592cca5f7140497d53018c6e123420052fb878e09bc31e92fb25a14bfe0ed8045016d4bf61e786430876102a27dc1cf017513de27b858309f50fc61e683f0a5f74b0420147f982261ddc3fc525386d20bd23d8d2530f614be61ad82f4a5ef198c2f286fca5eb0e641998359076d4bce322829325b3111c96c52f1807e13240a783df031a4bbe3f48783910e1e0a23ec3cd009e11f2976c6650d094bae0a7818ca5d317bc2f8802a864f0c9c1ba52e785ba049a972c3c725664b44960d2c10ff511f623f83ee88e711f4239859ca5c714942ce44eb879e190421b84eaa5c3018496252df8d9e0dd296ec88910aa177a96dc643085a4b6630c8662812f13bc3754095812a000404b52d7878a00d41ef52cf879a4b3a92cc7930f3d1fae92c87eaa5ab00d492152d38d961bf2967c053259d4b4610a863d04914b3e22183f0a59b)) (q (ReplayFast.packedGroup 6 0x542410e94ff0056097c13c85e70476333aa84ccf319de18041ae836f05ae335c0f7836503e2334c17b82e112760b14667821b241e00ac66f83cf19c601b420a8886927707bc0f8893b127200aaa7fc62d0c0207bc0f8821d00560f341e78cdf19c6105432d885f24825414a7f9507858a333aa82c21d03de07c4a82825f050a320c023802b0bce08eaa82c1f103de483c66f862d043a540401583cf0bce338c11d841526020a2c32d8cc11906219401a80610ed60244a81c12f238954060f881ef241e337c016804700a2320c66184232592196c266886519ee1dac3129501037e336c1448238aa0307c40f68095282a04bc0928cc0a9ff0f3c67184152602252c66094fd89464712a7dc0e503ed53e612694f7869a0a92a7ac3d3079e14b2a79d19f0e49194e1288652a9e3087c10e82f4a9df16bc40154ed8966158427954eb84aa0a82346c2b505f51a1e34686870bf953a690e85ca82830c3c04281408f870aac08487c2a9cf0e842e181ab041553962f685e10dd5538e1d08199040d53862e1819b0411537e2e1819b04151f0e18283950d461f0aa6ec3a1034e081aa6dc69109015366a6494d7a39e172aa6ac5ad29a75324a68d1cf0b99533e08394cd8406532e3ce85caa9930dfc06d81f6a98f093417c466b8cd6117217ec625047d0be617e836305f153163ac9228a91716dca4554c38956206aa60c24d067152fe1cf94bd849a52ee99e82f685d71a8c17554a98b4252a2a5cc39b05ed52de25d815ea96b0e6c8da54b3808a02e2a58c3870e820eeaa57c38723a552b61c387410779460e1cb9182a957188411d54a98e82474aa53c6d10979529637a888391064d028f5c10123d5528e3108238a877167ca1d54a1849a0bdaa4fc54b0b8d1c9e33f8726a93b1154235549b84b24a228abc6e922ad1a2634786890bf952661c894718b6a51c2a4bc6f5292b0e4439c549387324dbaa48c8952899523e1a483b6a91b16dc8b8948b872e51c2a39c38928e5522607680e90055521e30f83f0a90b1bbc0bf8338a907094c1995481a3221c92a3fd43108cd51f622a8466a8e71684a39547b8c460fbaa3cc4b702bd51de12c811b05e951d60a482d6a8e71cf4a2e54718dea1ce2a37c2d128db188411e546b870a511aa34c4b30a59519e2df85650bb5519622a8492a8c70e0c392546180f200aaa2fc6df1839517634991d2a86f0a54a1b40f18d2a03c416b5187a30e124aa2dc5c1231551061d19440a8b314fc2e75457872e45d439c54558c9a101aa29c5b908aa2052a28c6a30e75205639d88150925513e36f8722a89b1b7c9a0544ba3721c8a38ac715113b1d6c44e481990322282a24c827099d511e1cd83bca88b0e6c17d544389ae1672a1dc5bf287550e6a1c8468a8830474851543f8b3e176aa1ec34f017d50ee2af85da902f047417d47c58f8a205aa1cc80b0f2d50de02380ba906720cc45054358c9a102aa19c6ef0e7150c63ed8892a85f189411c542d88ba1672a15c7930f1550a60288236a84f05fca12c6ef066d508e12682f4a843186c11c541f80fe47d21ddc39906960eeaa0ec77d0f4127e630993a693d327e44f7811113d1506e30d9419808e08eaa0bc275274d46f621d91bca82b016c09a808ca8274dc43b2518180ee4602a08c63d048d503e9d3813724b550363b58094a81700cc09b925b27d54846049921101295026303865aa80f01ec999540580624af43f592b495cb133457254038c4e10f442c44e380f2138aa00c63300b64ffe3b293fd825609229fdc03108424e329fcc7dd075d4f7e31393dea7ef1ea411553f580a24f2a9bac61326e94fce2e1820ca7e3189c02a823ca7df01449cf53ed809e0fb29f5c607274d4fa6313805507e54f9e318841d006619be30393dc857719bc15d53e5806a024a9f1c6070c5a4e449d35321805e016c99053e18a4210ac8df53df80aa0fc29eec8670121144e28c85130b394f6e0e28094a7b310a442c53d78c0a4f429eac619087e21629e9c05527994bc602992f090b3013c42c53d187be0f7425593cf88d6202c40e53cd851a4e2241dc63910754f2e14b9388a793020490553c78c72213a9e2c07f23fd4f0e30983dc8867190c21953bb8c7200bc09893baa783184411553bf88b219ca8e5c4c923954ef630c84430cc54eee17393b981224ede9318246a76b186c331443388664a8a21bc643086e198a9d9c6450cc5493e328825c811f016c980924f011d4ec603980baa75f051c99380b6a47b075491e53ad89c214729d5d1c70cb54ea6037814301924b9a9d3c039058648fa9d2c03f04554e8e0348248a7431484972539f8c4a08f29cec5810a5d4e6e2f091f2a73309b416f8b4ea72f01c40e980baa72b0a640239388a727186c11d5391a406218432d533b8ca24cea9c7c0410c264e343f9875704554e3626483dea71709e420f91cb8c2648fc8e583dea713186c11e53878c4e08f24faca6313ea0614504538586c60b5a9c1c049088202e29c0c62704754c960a780c3006e4c929bfc07103a602d2992c3c7264a22129bec047046d4c0e01f83c5029e1e04981537b80ea10ec05c52fd80ea4bf29bcc049088e02e29bbc33f06714dd602083df097e05e29b9c63304e6091a9b8c12b25a14b9e31e806d02564b9c12344e385e6486226cc4e309b122160358884a6df0d2c1db536d8b96) (ReplayFast.packedGroup 6 0x2e5459f82e3014e048c6854955809225546598dae92ab097c024827904c22cf42328e2711f637223f9c7f31b2d23ee322825c8fe716242cd81f103de483c24080b100a2011c016835d06de0b5c33288fb12aa337c6418cc30c161fcc669825d0c56191467582852a011fce13587f292ab0b1c4aa8cb388ca2cf65ca86a3178525561638ca5026e25546e4825d0ca2191470f8e27083a0a1459e84a314212556170826b166d23ee028804703e207bc907802d04be23ec163893b194a34ec09b89551b9225a6170863900be0c5c3d8824692ab097c0f881ef241e0a241468e071c4e06fc316895511024c54908495586ca0dac208841d084a387c71191bf0ca247f44a7c51f066d24ee1638465174523ee12f866500a2011c0f881ef241e00b466f8c831986182c3f98cd3051a33ac31695008fe707c40f682e10c72017c12387b30f6a1ee48e888770ed64fec3528ce7025a3304246941519c606cc2048cc681630d741b782d70b3607bc1b2858903e223ec3f9821b0446483c71b80b1005612041e7893b129e0b1ca858cf319be338c669950905ee0b8467582990cc2320c20b8966929f0f3c2c4859b09020dbc1b28cef1cee38ac721894f05ee376417080e512d1253e31b803b04be0a2c1468cb31cca04dc20b80612a3524ee6c9835d06de0b5c2c4859b03e207bc3f9920f0902086c01580b1044623ec1b2950b05ee25523f9c8fb06ba0dbc16b81ef06ca07c43f992cb2a0e253c49d82fb05ee08740158d211b7653fc67586bf19fd36ee1e684651b053486a838cef1b76037407188b32a2a39940a3950d04ee32ca49dd50703de07c40f6893b2a3a255473b8dbb05c20b8c01c8dd91a420874091802b025e17bca8a825d1cca097ca864955927607c40f6812d03de07c46fc821d00560f344aa551d927607c40f68cf32a270b8c0968cc0aa0f544ca838ceea5971fcc47d835d06de0b5c2cd81ef06ca16240f88481079a00ac10e82f712a637e449d9513259633baa89c2c3058e36ea6fccdf905c60b7c6ee4df98b3616442c485971a1a25ce1708d2492a707c40f6812c8fe723ec1ae836f05ae166c0f783650b1207c40f68df919ae37f46d487f3059212041e6802b043a0bdc6e1893b05ce04b468848fb86ba0dbc16b859b03de16240f881ed12e637e466b80b11b520b243f98481079a00ac10e85f111f6370ca89825f2a4608a46f687a70c7a01b4095824705ba04b44a981111a21544e10e8dc31236099c35a8df48fe736a416481ef03e2253c2328de9079a00ac10e85e91b860fbc220843f193a0a84132891a8163335c6fc835d06de0b5c2cd81ef0b1207c410d920f1c6e00ac2408de904be0f3c232860b007637b44a880db118e54744da83dd01621fcc64e876d2a25547620a84171bea0a6464e52cb99a6330466782df058a24ea71bc1ef03e254b24b9d2cb06ba0dbc16b8e3703de07c4a8e82c5058e333c10d802b0bce08ec12f82c7079e338c0f881ef058a333c9078cdf0b12166c2408cd306de0d94a8f82f5198225cc16f867f12d1547e036863d2a2e320c01a8417277125ce669836f06ba0d942c482f519820b7c35b91d312e54ee60f881ed025a471416e812f27715476965835d06de0b5c71b859b03de16240f8951d0902549ca8f951704be5494a96c23b0436179c015551f86ba0dbc16b8e37259654742c4859b0902549c0f781f12a2e54b410d951f005554b60f781f12a5a00aca95891caa5b246ca95c6b5054154a61c783ac929f07bc0f8894f12a200aaa93c36f03de0d940f881ed05ea24ec4aa802b12a623eca93894e92ab07b44aa895111fa549e0888d1308ca3302a92d52504c209dc64c55259b4e09ac64a5521aa4209e41368da6aa4336e41308dd4aa3b0d741b782d71c6e5484a8e827904c21ad46ea552183e207bc9078d72aa3b07c40f783cd0056246c0f688fb12a6483c1b286b50542545ca78893b0d6e04446935517828e4712965c35d06de0b5c71b81ef03e233bc6ec951d0056086c2f88dbb0586098448d95211c56548c72192cb0f66480c9f59516aa4747cc217842d054154861ae836f05ae376410d8dbb04c233bc161891b0be2166c2c483d513f212043d3894f0256037445792cb1c8647cc90080b105414b2e0f881ed0c7a01b4965551d86ba0dbc16b8e371bb233bc0f881ed079a0f3c7158e43007618f4036951f1b760b0c3098261247e54743d3551f8bce08faa8ec12b25974d4412392cb1a4154660a381229c6f166c0f7858903e2087401583cd079e179c2408e3719de38ac721803b2a3236ec11d825f05160a346598e65026e108c03086312a3718149ee5519879a38ac01d82c312a20374a8a95178d6a3992a86c3cd1c56184c161803b079e390c48e82931966105ca86551591660f3c72183cd1c56105413c883d129624743d680b10ed632cca89c061012138de2c4859b079a12041e7950b058a18344a88e3719be338c02086b519d618c420a951184f2543e9c8883c9c6f119471b550d80c2503a71bc3cd0d6e38daa85c5e7079e0f34a8582c712a2119406e8daf1c3e22cc11d828b051a3294713841d0946252aa85c1ef19be338c667860b0476097c144828b051a336c6418ceb006a108c03086310cb6218443291d10ed60f7c04984bf036206fc0ba8cc2a9ff0d741b782d719de335c0f781f119e6))) (q (q (ReplayFast.packedGroup 6 0x30c09987f9891a1fe2690c27927d533be0308402994319a49324c8384ce36a2516c1ef02e5255630f886e92a707bc0f68521035d253612f827f047a36a249dc61f087a21be23b83ee90cf018413d886690d309bc433c1c5012521760f781f125d11f3e30c844327651f363d4808c886f10dc1144007800e35ea3baca2b01ba2ef2003c0071b2503162189332816301740d9808c8017030c09980e6800f0d741b782d70162001c0058c91018a01246c185890b360124240893a89d7361c20a8d8e818b00b46418049008e011466f9507199e330c06286b519d503163058279107a1eb490187f110c24ad4673844b2666338c20a86310cb5002e6658007016200b41ae836f05ae04dc06284eb00c2002c3508d1d12a60b741798dd504d618f412393b90f66105c9018e27045201546dc46a180c21804142841d0c624f72005c061078e04dc01680c30d42002c713805500a636e46a2821304ee08a43d387ad0e8e1dac0b1808c801704dc20b800a8d431804142841d0c62219c99044eb805a13ac09b82c71c7e0a1435087670f661f2418b82dd0eea014c69f89531a2a4adca0a8dcd036606fc6b1832b1c151dd62cd85890902387c2328423145a128c5de46a18c02166c0f785910b12165c0f891d1240608a46da920f1c3e119421183dc89d704dc2cd85890c9247cc20884290862120427594fd0d4113ae09b82c7001613ac71382dd050a0c5c990876b0f991a861638d1308ca128c51644eb826e016c0058e2709d60a1416f937324c64c82275c05b1c4e37247118601050a0974a078daf05121c4470344378f5a1dac908412383e207b4179812c818b1ad4003400b88ca4762003c35d06de0b5c003825f001609dc1428123018a36fca108e688247333ca108cea818b16242cd80b10b22165c42e836f06ca048c17b800704be002c13b8285050213ac24082fb005a005400b835d05ae04dc3508d8f018a11942198e1e818b0b1c2c88597145a03146d78e071c3e186c195832d23b610dc29740c5858e07b457b860b261a21bc43887750fe21f3c06283e08d431a84713860b261a119420b86c390de1fc41ee46a18c6e0f1c16386650c8a1a846d68e070c36182c98684650bfa21a44a686c30e911a86195832d284216441fa85970a6a36bc6ab8dc108ca142c5e344eb802a005c1b5859700aa36e44aa8dac8017001c12f836f06ca048c17b85890b22166c2cb885d0162005400b836b001613ac1ea86a104f209d46578ca112ab191430c832d0bfa1b5c21f92ac89d7002c64182c706ba0dbc16b80b106ca048c17d8d97005a166c2c481f103da1204652860b261a1194437887115ee1dd43f887cf07c20494062c10105ba04bc0738319178603141c7837b0b76080c3cf87931006130c0fa400b86de0d9409182fb028e07c40f6836f06ca048c09282fa800f0dbc1b2812305f60b74058835d05ae07c40f68007001600b42758955190601240238cdf2a0e333c3058317247e32de90187c892ab0b1c18b87c910d6480c98682290d431a8402a804919291a8665280471b5d13ae2cd858919e632dc1638049090238bc2328b3f014e28b2003c36f06ca048c17b82fb05ba02c401680072a0e13ac306923f0f561f2c18b836f06ca540c17d400786de0d9409182f705f602c41ae82d70b3607bc2c481f103da483c2408007001704bc092400780a207c40f7920f05ba00b4003800b0d42255416383170f921f34435876b261a023469d81b3037e336e6af832b1c0d255666f841719dd1a860f881ef241e02443b387650ed2474492087cb062e0b1c66f8cc30c164fec5728ce719ee5414675828d0c8a1124956400b99e638bc1638465049a2cfa003c1f103de483c00386a112aa02543b3876923a21dc43e5800b19e64c14717400b80ba01840058317058e337c6618ce30c164fec32891fd19cd255602e806103e207bc90781ed0362255400581af19b60cac69f81bf1c15336e02e800b0656336c29081bf038a3502005c665198e002c6af4cdb8cca336c703800b858e1194005495580ba352c6b581bf06563852350c061082233bc4aa86a11c8d33be20886a119c5255616383170f9221ac9868e1f0d43194495144eb805a166c2c885890b2e541c6678dbf026e13ac18b87c90f9a21ac3b5930d1b5e014c69687f32422023420880610d411fce0df81b31b5a0cac6ab41238fe6048c6b949418b625332350d2a31b6913ae31586510c8a36cc6dc80610c0210749ee412382461fcc275825f2a4a09dc13c825d0c8a32ba275c4eb0fe6365ca8382290f561f2c59e81f103da04b468344eb82460d741b782d701621fcc6cb95070b1216442cd859710ba00b46678c830c1a09dc91f87a7025625542758cd300be20ea275c665199e18340168277247e480c43087ad0ed61e9c3c18213002a005c6778ceb0c8a0a4466d86a119be0f1427587490d86197c2fe44eb8c6a18dc67d8ce309d610cc6738cc1038a5052350cccf0426005400b86190bfa1b0c4a08b8f0d421d22677c62d0cb61044211841d084a337c6718ce700a64f848df8cc3198e13f402e8cb383664baa4aac35d06de0b5c0f881ed2a262cda091cccb0b12166c058804909020d741b782d70fe6365ca8381f103da255409182290f5621b43e5930d167a54646894b3d85c604cc18b4123809207c40f68daf08ca) (ReplayFast.packedGroup 6 0x1d9c9018d6704ae096417a4d679c7e37b4a7e883d1b65095e0038dd92a1601640558ccf1b261f3472580910eca490412b894d1b824f1a12bc00701060a8412b807d2a1601640558ccf1b261f3472580910eca49043b39203003a37d46dc8ceb1a3a359c4fc940f1b5a210471386111cd239c49aa8e6c9c97001c007951d1caa104471f8ce3084610943588e4a9bb3333c93387cd000e003ca8580ab1b2607b44a688571bb23954a7e8d152a1a2cda72ac41d0836105c72a893b1c4d3766055950b0f9a333c4a6859b0b22020c00380590b12165c048876524824ee46ec93c71b693766a858ccf10ae499c00380592a1607b46ec940b0586543468e53c79a164c046df4857aa3a37b46888df51bfa18b424692508f9b020c003808110ae0a841b2807b06de0bd402c800f0156364c35889550f9a37546d38dc319a64f1c6e44955885225523e6c00700b21f346fe8e691b7e33cc71793c78846502a3e6cccf24ce001c02c950b1c6e1ee43b580912a360b9c59b93530f9a108ca8053539bea108c6f44e378c7220ec1238d5f85ce344242bc00700f6020403f80592a16020c0558d931c6e0a94358930510ae37f46f48dc31a2237d466b84232775215e0558d5f10ae348c68e8d0d26a6344a42bd4ff0eca1dac095886527f6215c9e38e68a7f737546ee931b1b914c162148db69abf02ac6c984111b6e4ba4a8d93fb0846388c6e48d5f260a215c69d87b90ed602c29fdd2e91ace37549fd8e2708425452a8dcd1d0846344aa8ad5311caa1d9498280b11a8953fe9908ccaa477180c32d4e379c6e37d466b800700f634440408dc300b202ac6c9923b277625346fe523b8822108c6db8de89c6f001c1b2807b06de020417a950b010602ac4a68df9277136de23b9204929b54546c940ab9b2625340554d7f8d6239a26b7c6b11bf902ae0558c90929b1aec12f894d050a09dc6dc8621145a001c007823c929b1aec12f8df504fe36a43108a2d000e003c4a64a2d809a28b26abd5251b8636a41328c9c992b355c64a8cae9aaf355c6ea82651b71355e139827f1b4d325664c8267192934b60cf81e4945b1884167823a815728b46bb80730156097c6bd80071c6e53fa516c0ab1afe09a46bd40ab945a077c055832d0d7648ea641c47b24ed0dae0a180068157320c516825f2a360dac05780ab17ff07c46db800686d718540e9836506d62ffa641ca2d03a6097c05080732a360d941b5861517ff4d2c19e4a2d84be0dbc1b285890b2e28b4641806f00e601d403882f51ab2356c6828d6304da098416f8d671aae1ab4a0d93f5077e35ac6968d291ade13e42468d5f099a2ffa641ca2d04be07bc0f68007008602ec71b8c831aa606bc19795209907320c1958d571ab609e46b34e37859e38daa90c5910b2e10ec227852a945b28b4992c00f0086001a6dbd2770d2a03d2641d5211bea320c6e14d2d888e1a549a74a2d945a052400380730d76546a516c86f02fe097c2c885890b2e02f405a84110896113421a805900de01cc2968a2d09e6551c696862104760b3c6db8e271a8a38fcaa28e549b6f0854319826d1a22335c6f88ded264a34ca696c5970b1213cc2c8817f0a5a34b4aa4954b2a8a36dc1338e54aa9738fc1338db2aa9336bc1338e269a5b35141338d2caa8f165c2c484f30b2205fc2968dd11b9a372469795458a0213240db8ad4aa8709ac16f81b9282a498c1215541944e03945254e778c4639daa9fc04f08f249daa9ec36f06ba07c407b80fb009a0b4aa9dc417080154e60a49537808602e2a9ac1ef03e20874040802aa4b7184c020925b247d54ce1328090aa6304ac121552f8ade1594203485d90ba47caa96c5bd0405549e0978128aa0f541c1648da8aa471804139865aaa3f45e41d6551d9bea10746f64e2388461094711524f8102493a6b2c545030a3592a8dcd7b1b1e09b46bb5519aa32370c1428dd4aa3309ac1398df4aa2b1abc6d14dd99bb233aaa89cd21196f32dc18b5315a62a2202a86cadd02222d02985c2e1261620ea3c0c78102d921e620d8878aa17001c6bd8ccb026604dc683806f19215426a859509082a107c71d550b9c3e389c20c8e22aa13542471f4007800e1af46d1486f8c3e0124220886e89d713ac6c1550988263952a82c6312565540e6908607272138de0238e36aa0333ac1618db88f9b1f3466f54ff9ae609d46bf54fd8b3616442c4859719c60b0c6da53fb9a3a0b7c6ea53eb9b4e0b7c68553e794be03945154d4181ca28423e6c2c31b5d08963e682249a6f35040e28d36a7bb0244931883aa5c7017c971883aa773052c509530583de01440ee81729cef10f473b52eb99a637746e68dad1a194ba6017803519bd48e691c80e6a3b3214c41d4ccf806600bc6674e4f84ee27e2654c411266632942128423083a4762652cca9082a3292725c137005e0a142cd85910b12165c6da8e1f1c8e38ec16193eb0c3e24ec23b805307d61eac3d68d3f09ca1f2c3b58e4b062e02c437f82e11ac6393c1988dcca3df0394512412d86de0d940f881ed025a47bc95152cba6364c0468952b5825a052a659cd4b196635aa907ce5b2636388a8edc05b00ba34648fe8d04a3b3388c0628e1e9cef13941f54e658ac61032721c9531abd38ae19582a69c2b387c6e08dae9c0f00d4a8d4dd9999e338c6e0c06127cd36ee03688869b5b)) (q (ReplayFast.packedGroup 6 0x12166c986b91b4504b600f926c824718dc31e8ddc812f184c9d2408d82d227c2001c0830156364c04b8003082211f49a98d8f083a108c711847b1c3e048c007802d009601346548d3b1b5e04b43038d1300b604d424293f7011908ae901822a890b06c40d98e4282470f3c0558d9303e254d464180fd1b92051415e82cf0c66344c6d7884f0066214c41e40c58436013401540039b1e025c6c98003018a00b401a80330f9a1212062cd930d62025c00180c502460f3c055848b2a6a013c025804d1bd21da40978135238a344a245c0970006031409180ab1b261f346e4848b00be37a468981350b3602423e6c61f27b1166e6f48df90b35048e6c9847b0156003c02c808100f649dc097895501223724a008d12818b000c04b80ab1b2607c41ea80c50246003c02c807b08f61ac464180fd025e0af4167809124b636a49f5859a8247364c35880c50c0a0f5400183cf012e020c055836f06ca0bdc0918dc31bfa017c3e6804b009a34cc15094051be210c40968d5f169d1f366c9847b015607bc0f88c83005603f4097821b057a496c6d44123891637e4091805b0b361e0e09a80908b371d943b5812b10ca4dcc9fd41239a1a166c02f8886818b000c1e78097010254d40258783025e35ec09a80c5238a340a062c0c5025e0f3ca9a804d0ca2020430280ab026a166c3fc862d10c2219496492030ed613243e68093238a476a062c3cf2a6a0134025808102461fcc09780ab1b2611ec06280fb057a210c02d8135280a37c2421cd0b239634623f9cd33026a340a3c1c09700060f3ca9a804d009618140558d930fe61e0c98d86b11a951e0e0558003079e54d404b804b009a18143f988430ece1d948e887830fce253404083cf2a6a0134025808306de0d9442b82fb249e0a9c195865123b602041ea931b241e32cc21884fd237d215e08087f890870f3ca9a804b009a18143f986510102024404a805b0382476c09187f9a636166e2cd85910b12165c2458d248fe7003c430886524061dac048809500ba06c43e68d290656254c69b47cd84561fca3b4cdaf1a76181c717862d0cb6218443292030ed648d40588cda8cdf1814319865a890b36bc3108257859e08fa001c94d012e364c001812f04ae37b46fe8061190600b431880d30156364c027804d1bd236a423d80fb057a20f43d387ad24821fc42424257825e364c2cd85910b12165c09a82570cde3494641800f238919be31880ab1b2619bc23d927701f600b4027804d057a36bc303950e8cdf18c403080d3015600d498d886110be474492084858802100c244848327ad095e0558d931c8e11ec641953f01f600b40268e1f057a36cc98d92071079000e04b80ab090a08743b4800304ae391c316866f26361814430886523a21dac1ef8091012a12fc02e81b11ac60cac70581bf258e34fa337c0ab1b2607bc0f88e1f079a013c01587cd00b219ba12bc0d30156364c0f880610c62494404887670eca1dac8e8920324822194201825710861fe4717885708fe20f415e80fc8ff316cc30287f907b9210e2d980d3009e01347178dbf0c0a4f0c3fcc45527a1095e0558d93091a4c6c6e08257009e013470a425788f607c4421814501ed000e10e80ab1b2607bc0f8802d000600d401988570f9a1fe4421807900560f3470a82cf04ad1f362cd85910b12165c0f88db50f9a387a42bc1f11c5e1f346df484383e2344c3e68d0a8ed3121404b80ab1b2607c43b48857005a210a3b4c079091705148e24485812e02ac1b7836505ee121402f848b1bda37f443f87691a21210e01a80331bd236a43e6c47f059e03f23b4c1ed028a04a2245c485012e365c02f80ab1b2607c441d930b0f720af43b58091005a095a242c0970156364c0f88dcd1b82369c167804d04af11ec07e40978156364c003950b001e01643e6825700f201dc4a6848b0ed2025c6698dcd1ab200bc31880910eca1dac9208865110a4fec49d8dd0812f02ac003825700f225346c987cd09161da403b884325d200bc0188cd719c612146798cc31b76180c04b8cf69087001c02c80ab0c66542c9ff80908ed3001c02c950b1bea33ac6ea8e69005e4f72245c007001e392c2458e551c7d122e20e8768890b33ac6638cd319f6107442142578f9a095c2428e3f1bda001c02c800f2a1625346718d150156364c72387692776122c97547698822108c6db8e1e89170b8c6c9862101564c843b4876b0f96219418b931b057a387c11d893b051238ec3888e0a890b364c3e6800700b2003ca8580ab199e10743188d2700fa1214017809124a21d943b5924110ca330468288851a32122c691893b2595122e03e8d050d36122a660c00700fa364c246848b0d6235aa245c6311b2622142458cc10d62396a660c00f1b2624ec3588e2e891718c405592b2890b18c420e80ab1b26330466394ff0ece1d948e892410802100c44284850916339c49d92e927ae337a693c41d000e01640558d931a4e00bc6608cd310fe1ac46794d27800e107402c950b0156364c2cd85910b12165c0488765025635bc6888d0d107634943578d269adf107400380592a1602ac0488765248204ac6c993011ade02ac20e8d93256e1ac49754d7f88be359e30283dc9a3b18f44274ccf9b2637d468e8ceb000e003c72a8dad1afd095e3e6800700b2542c0558d9306de0d946678e4b0122) (q (ReplayFast.packedGroup 6 0x92240ac5b910294d9e1bd936382d207d29aac06f00e60bd20cec19d293537f66fe8b6d068e2b126e1cdc316da0c245f953539dce42fc13290a68353170c0d4820ea6a303740f9534f87061fe2992c6b9017d4a861cb85bd2542460a990cf0904f23b4a92ac39724a94c7e76e8ee704da3c223b1c5b90ec537561c18dd4a623082c03b820ca61f40747c182e720794a1e9438206a603010c05a52eba5d2328c1418cb0a5d3327c6f382871bed4b8e1b482d0a597010c05b52c78c9e01e412e52b7870607d43cd9490a53b132c3c05291872a51c293bc16103cd49b602182d0a4ab0abc17a91c102021a6c92a952ca4cf01cc9b4525b9eaa3b8c0988f9ca4ab45cc8c15251834e520a176c6a302120bb209fc1070b7604fa90ec37b075d48561be8722a4231d14829520f9eb604c47d152078f2647ae1bd81f6a2d70c448b551db9c2a1fe28e5d2590ff136a66d483b087831a441e051bf86f61fe28cec5b928a139c63a290429cdb0e3c6e04daf9b5e228a734d1e70a61396e6599427040139562c185930901392e8c191eb2a59375639291bb1a450b6e2de8dd4832f065c16d4e4780de02e23d0d19d0f41064e0c994789c870c6c3ea4e3f8726080a71dc3831c4e07d271bc56703d137e60908df89c5f48a4a188db29c4f46ec9a04e2386620a8a70fc20d0192373270ad19b075d382e8bc83ae9b6b19846da4dfd86860d145474db38cfe36ca6f4c36906b60dbc6f44df9823e00aa6f8cdf10f3d37d63ef8df18f2653226f6c31306222d1a6f4d1b126ce0dd26eec30b06222e726ecc3112992466c1d84dd5820a080a6e8c86d0f553736105820d00ee049a6e4c04f07e5370e189830b16a9370608385bb040536fe18592149b730d148294db5849a02cc1524db381be5272165c67f05950ace15993be9b5f1f941d64dad871e080a6d4c7df0f261fe26d3cd930d811f6e8dd94c88597037c16547bf8fb61efa6cbc2af05a5364e35386a90bf9362e13b940e8f9b10543e64d7784d64b8a6b7c05f2a8535ae31995229acb0df4a794d638b5a533a434c05f10d1219e20d8866886f00e421b4d5f84f2502a6adc41f28093566020938a8b3702042cd4d4b80c254ea3e1c5b90f8502c601880b0994b169ca6d409d813a329269fc5bd28ad34ee01792109a6f09e49f14d3384fe3702694c03f2719349e03293508fa30f2c3e847d787961f5a3e9c3cb0fa51ef61e587bc89630f2c258475184321d4218ec21906390ab610b82ac88af0f2422b4d2586fe53ea659c5bd1965348e1c181f6890b01d42424d1980824f0a68ac06d2821344e03795169a23108496a4ae5807e2b92393c3810e4d343603f93e09a1709b495b4d05879e4a72420c06b1081340e1ce90a299f7123431b82e3261d095e310825686cb188c1b24cf780aa4e02679c3872951338e14c941a99b7111c9a74cd3810246fa667c0552521332e1ce94de998f17042b585da99870eb48cd94fa998316f4445889522ee45c43f2820323060b8c90a4cb3872e1ce2654c16919070e0c0fa4bff849a4a22292c64d0a4a1032581c5af0b952a2e12886a92381298e42285ca948316ac2e54a3f99d2339c2ce4a1f86ae0b4a09fc203283a04fa3c0c0c3006e1e022dbc5b7030a08024fac73f23ad27be2e589eba43a1ce24aac39f2845254e22a857e929b06641d0833290ff0bdc17d80c928c121761be944e90af1a5416b484f8d2e0f023fcc0dd03ed095e02682568fe7187465047cd806a181431887cd01261d9c3b291d124820f7c29d8cee8f9b18c401a86050aa6151c98f83de8b3719448ee85c30742082a245c05f26e5121621a953886d747449ba436580a64d8a0f8c441009202ea091c44726210316020861307bd02ae0f781f10189028666581311a0d027620e84231c3d026e92a82468007000c64880a1013601bc1b5409b9b26121404d809d00ea21bc051409da64a0272051cd831b16104c6c3409b81424c9424280ab1b26026c04ec7f3000d026e1b7859106ca165c0f68075013a01cc038809b01320bd42968b4f1516166a050cd93264a2ffc0919325090a02ac6c985910b2e01d403980a3014201bc038852d09160d941b782f503da284c4f589ff143e06142cdc84f1ab5048e2428d930b22165c3e680072a1601d4038852d0246166c6f68d5b1be21fe42808a628b3702ac24287cd000e542c1b2807306de01bc17a859b024601d42c8859700e214b46c981ed0ff2213c50c809f13e9213e6ac82df1a091fe643795088b3701d42c8859700e214b40f68a3b14262904501809f1aca27ba091c7cd000e01d42c88597090a01c4296836500e60dbc03782f52a1602ac6c986ad024637e43fc82991425048e1b2807306de01bc17a80751bda370c091859a8ff3001c03a806f06ca01cc1b782f52a1637e43fc8a3b148228fc1fb94fc8f9b364c9928c82890b1f34242807508724c9442e4843816e02e40ef829e890b000c6489325109e210c2428d9306de0d9443787f30916001c039806f05ea21fc42b8d7a90ff01bc683485780e613ac6bb939905be026c51d484f890a363a421c44b0f991fe6a85836f06ba2894509829905a11fce0a48c828f9b000c64847698082184c91f459b9bda01b46fe81ed00de01c46888e371ab6123417387b916062d443fd809f080a0614554448b825e320ca8540038006) (ReplayFast.packedGroup 6 0x577e1bd92269def3bc477b8efe9dbf3b9476f84151dc1577609981351d2527ae4f585ccabb716bca4a55d99e5240ec2329032abaf16bc1c89226ab8b086cae243ab860e0eaa975c2731b894ba61c89220923f247c9744cc39d6e40e4139901c92530dfc661491fa5d60a041428e10915b24a448f830b1159575606991eaab6b56d488b8417225d571610f82d29def105477b55b5883a108c8874addab6a2b7418995c4a7870df49e14add95ba27faae9c6210d3157461858b94a2f345e417455cf87224ee2ae6d1cd0e45572e2d789eeab930e4c84955c38436570a0ffc5b10ec207faae3cd2515e517de2f485f70d3150663109418ab8b280418695b4a8871384a2155c3843a0a72a65c7931a4945ee30f83ea9b93187c6e450a9826a04cc7465099aa7a001a56ac55915a9425e03a80470171424e2d894cb04013b461c7917a95ab14fc2a58ad49d97011c7234ec99da23b64765826704fe3b2276cced1050e09c47644ecb9d9609cc8494ed19da23b64131827b1d913b6686082651dd53b46854909904de3b42767d5c31d9e099c13f8ed89d9f3b3c1399096ab8742c477f8265218d103620695c18bda12f2ad8c19b0ace14b256ec31115b956ae131900aab4b0c145f84b91ab4a2e42814c2e305be40a2ad1c80d0b992e465c895a32b622cea5c8cb91169a0c3c51c50cb85c60b7c86555a5ab565692878c2e721e156fe2f685e10dc929fe2ac854b14fd4ee61be93b8a33f21741be919ea1433d5416490a0ab7b16c4addc38f2b7317343ce8202ab6f032402180f8ab6b2b8c579830f140d56ce1c98940ab630c041828a16a99b16c41c794ccab5f0c2c1898a84ab5b20342e755a5ab4a28941868a12ab570c441858313166d56a62ac8716ab4f155c213c087084d569618183071421568e18483011451392e8b89177055e0e7c72555a18036003c0bd519b9a4a466c17443ab87220eaca3846eb8bf2179c375559f895214d2916c5a5245a1cc2ab9c3830f2645f4691872501a655ca87dc6e92b1643eaacec34321b1566e1ba832505e9483e9078ee6ab331894373558bab1631023d4c0930f5248faabfd57f182904c67948eb702623e0aacbc04324f14fae00893eaab2b00440078124ab27011c05a540ba8161e5aac1c5b90212560a997c5a523a50bf699782fc85e30654178489d913a1c5aac8c34b017d53ce1c2839b29e5563e13990be85b70e5416d558d873e53eaa51d42f29464a5c667942918d1562e36f8c38ab1350bca51872eab0f006c0bc558585ce42faa11d42325952236326888cab071a8ca3245f38bda17ca9e8c39727a251c2427c389109d56061c7951f1b8155fe1a28abaa397472c6e053ff804600749ff557d87120dd2abdc24d069a2532abcc23105a955de118829eaaeb008400d8126aae719d416a55718d265244397556f86420cd2ab6c24d2ad70e7c92a55698d620b52ab3c24d073e47028d5c3912355559621a80b6aac73e5409a8ec686471c741918374aac3008400980f6aabf008407b555da2ee45c4725555b8b6a16e463c418f8d361cda0c5c399291d00260c780090315556618591db86f6476aaabc21b043a0a7aaaac17702d23f02aa9c04301ed46d61ce91b4aaa30e74aa7c385077953fea7f87dcaa9b1a44396554b8fba55268b89470a8370f341e8941b1949551e1ad942685fb0a7c17e82a4aa8b013411f554387320d241dc553b8c8617f2a9ac359066d54c61d093f2aa5b0e744fa5525849a46caa5dc39f049a0d24a9287a3114232cc8c186ef0d3652eaa92c349072e16f4a078201020205fca90d52112a9548e17b834d2a430da45ff42f1863e2ffa15dc2f1057554761ad83b685fb011c17e551b83324bd20e3c087038d3b56a7181991daa2532a8bc31f06e9545634d8838aa1f0abc8d7950d85a601349c45501832a51e2a7fd177281d53f6023823ca9f745dc8b88e5b06d2392aa79c2af112e226c3cf8e4aa9b7186c16a489787061e4c8be88969c970e5c72554cf8bc21b9aa54c6170dcd526e009801b0169524616b82d3290701349cf546181f63ceaa2bd2591a4951469e387dca8570e6c4fa542785f60bdc03c9272a847006400780f8a837009400b80f4a82316f41cb8200a81f0e5ca964c698b4612042c984f895972b2c2ad855318d12b2e56b854f15954f5e0428f2927ae3ada236c46d286248a2a05c77d0281501634d810105f1477e2b084b307c6477aa00c30f16d901f603e82f8a13b087c10e82f69ea3435c84e82c91ea145d68c183970b7a45d29ffc12529e1094612882f8a7f712cc2b085a307c613c20d3c1a7034200aa3b1c7630f2148362d1920ca7d7003c09342bb819a0aea9ebd3010086006407a4c7f8aa631fa419c8330a19274625d859c85d30de41d741fda2ee1f040fe82e902fe090419949cf939e27440154e5b8b7a0e5c8bb91711cb549461d092509bbb37749eb8bf2a7c7041469f53e1872e37029eed41d02714f5e185830517714f4645087a30b6d4f1e8b88cb2a7870e441d753bb868e02140e653b9875e46468c8934085d70e5408482eaa56f05a495b41cb868e072a963d291217b1d7c4504e279c4e532276dc27d21793b5696383369d933b54764827d1db54e962ca858709e54e661ca917705b54e36084813ca7170dec3ccc79907594e068cd83aca6eb50ac0e6537380be))))) (q (q (q (ReplayFast.packedGroup 6 0x19247a38f498e0e38d27a3d31b1e871c1c7404f239cf24c6c7164f1f8c42189478f86330e1a378278fc8810e1a39ea689c0471a263c7c7a08f23256638227a0c6310c66373a791c881256638b43578e389e3f1c7c38e821b079a189c2fe86471d053c663838de29d073a0c78ac7110e0a386a741ce831c1e386c92286ff1c313a0e3868e831e231c1c7304e83a48a1c1c7424d139a263834724931b0e1a1c447108e4d248a38f2689c6311a26385c4408e790d7a3a0a689c6312636196c2ff86010c06344c709ce2d0d7a38e2689c36706da344c036883b0f721fec93484fd0666384c3888f11088a07541f784990aed384e4378e129e2321bc72c4d139b8e378438892451ba534067208e29082e32c267fc6050c0638ca5f5c63d04c2349c429876894bf0e1cafe41f98932129435b86b501f607e47bb480f80e60a3c05c41f983f2129424c80fb0d6e3a5c252849901f6203c35a86b10d6e127c99a8beb19fe3de407d8d0100de297c68986011eda3d3c7b3863100da09b404d865b05ba218442f81270252474492080110b8202dc78a8f750baa3c4278acd29110a3c7c0e78f229e2301bc318806d0cb6026c42f82dd24824b9c09492690022008406784fd016e210c91e856b04160d9c2ce823f0bca12f2680c06f14be3402703c2c5247d297e902804907de0fb49c18a5f016e188c2cf829f03b2580c27a4cff97d6127c99a84a5093203ec40786b10d6e33fc7034d019eda10547b34cffa66a3db420a84191e5a01241f783ed0bc6167c6808cff1eea174452f84d50b3a006422e4e07894a126407d8f1104f2181c78a86331c0e196c78c8861058a3cfe90182269e2b181c13c8f4d1e920b143189391044d3c4624c849f1e223d3478c8f431c0e48143028f649e2318047888f491e2a381e0328e069e233c6c30080671e9e381e13682df01352fae24f9335094a126407d880f0d621adc66f8beb1eda3d1c31880fb04f2181c32d88612406089c1628f7897d72fac20c8f6c97d73db420a8beb1ee933ae1628f4099bf01cc023828b01712fae5f580491ecd2fae03980b70ad60fb47b34a5f809202dc2b583ec901f1adc7ad41f9894a126407d86b71eb62fac252849901f61ad435886b7093e1a6c66f806119d63c44142863103f204d479a8f3f1e4d07e6318828500c2020c07d8a2b14c2297c50c845506fe0a849028e0708d23d9440786a10f3600c40fc4f3f8c0235ac04d885f060a49045df8f3f24d13c4624c84a50d6e1ad407d8f7699d710747bb4cdf894a126407d86b50d6e127c7888f6d0c924ccc2038019001e16fc9118cdf19da33ac6738f6f08424b047b14ce78baa144a66fc423084a339c2ea855f07da338466f851299cf16fc7b08ce919ce4b061f683ef09ba3c76311917e9e23129424c80fb093e292409a8f2f280e3c3a5f5c4a5093203ec35b849f23ce3db424c84a50d6e03ec7ad849f0932129435b86b10d6a03ecb138f77083a18c4030869b1e3a04d47888f350c02196c42f9241258233bc79f8311060a3c3c24f82f3246e2faa788cf35026a107431880610d36180432d885f24824b046778f3f1e220a242718f0e9e7f16cc5de845528ca204c3c9880710064d4423484ab25913c4618882c5060a3c4417984e306922faa78ec41d1a6628645158a5f2c520a247a186a10cfe00d40188a651e7e3c742d092f10e5958a604182a7240a3de435080351ecd589e7bb82851e511016035850b080958963218662813718cc04d55f9872257e2b11c54b1605489e1c785b1244d58861c28896ac3f041cade561d8b820e741055619806a182c1ef47a9858a09dc3d452b1806a0a1c31892b125654d5e2b884a7097e4d5a27dc071008a13eab0bd6172c323bf2b0dcd2700161dcc3da5619a22a108489b5617ac2e3c0c20b9120ac2f104c20d8ef48f6301b4170883b0f620c52b0ac263217d08b601c822cac2701bc05b5319805e09ac98c5533806654cab08c05f04d60242934c63d24d11b0e232803b0d864c32b07ce1522c958360398332ac170d5c1ac852919a60ccab04d4690966160427856078b7e51a2a59d5a1296554deaf1953693d716bc4f5560580e60972a6bd4d703e5580e2c585daac030e1c39755ff8ab2173aafec7410e6145fe2cf855f22fd57ee2e391cd268153fea7f83b0abf30df458195cb108e21448be87e5242a1c0c1d655f7870a524aafac3870e7e0f02af9c643080d57c60889186aab701e447d4205872e0812a8dc3952b95440e8818423083a436a9e0c34b2a3536d61a68db48f9b01843e648678066219a178c34d05e14dde2d7955a832705bc0c9519d872a4672663c59f198d487e01e93c0a13b0dbc001867506ba0b5a43fd09d10fd45a60bf9376a1e30f148b4432383de0c8a660c38d1981432e1c88395169942ee2d7921f0b953e7685d8f971f660b847ce50bba19643c485d55ef87021c8aaf6c02102e957ae1bf81f6abd342f48b255e786ae0cdaaf2c019001e03f23ccc37b07221e62ad9c1052b6546ee8dd922893df16c41cb89ee9c7f041471f55e38032003c07a55dd8ca217f292dc5b129a142a642385cc826304c48548e99026e3c3a87fc04f07dd3c5e92d95dd1d3a04dc78b4dc988fe372215cc2b90ce5434e87f8285050e108c86950ffa1fe0a04881d0df082e439287fd0ff082e440aaf0d5b51ded) (ReplayFast.packedGroup 6 0x1c741e795dc81e307240788967051a32c41448ca30e3a1c6c3869599197507261fa8967051a03c40e4825708363404b138e5689cb0d7c1b385d9076e4a0a200c6b71ce9095e4b3828d03921c7c12b862b0c6e39ac12686aa84af259c146828903923844030825f04ae18943138e6f1c521c0c38780351ce6395ca9d84fd0a4633bc3fa8d6884af259c14682890392384403083f504be1c742c7859504ae38a401a96031cde1c0c739953b09fa33bc3fe876d0126226429181b91ad1095e4b3828d0512384438e871b1d06193c7b68e728393259c0e48e830c9e095c38687110e0e39848ea8e8484af259c0e48e830c9e0a242728e1a8393259c14481c904ae580c70c42578392259c12f82570f9a580c72f8401037235c43838e850a4654ea200c41d00c24ac212bc1c91c66095c0d881c5037e06e47128d3d1ac213a48fc42579bd61074318825f04ae100467742578ffa1fec3b688651a76220467082571c5910064b3841d080235841988f48880313f438e8841262e38d20e4c967051207243868e088393097c4b3828926e6107403080350f9a38846b38ae50982541442f88650ed63d9420e863100c249042008cef0b6613f4a9d870d1c36254c420878f039154ee38e9316a6e71074318871d0fd2490467786ff0e1a13f498b8e1a991f323c6e996031bc248ec37f8de2a4771c746f74c8f879e1c7c2cc83730b1e161c10d87051bc622343128c8e99cb1bfc6f04c8f8e1637824b3c9671af128fe20a8ae492cf339442f812b01e2259c51f953b04be580c65d86ff197a0cbc9538c8e99cb03c451f953b19ca329cb018cbb0e16589c6564ce581e228fca9d86332c0632ec3858cad0e3a1bfc65e8ce5082a32ac6f7c64d0a3e1bf2672c25f256528feb01953b26e604ac42f8ce5083a097c51f863319fe196a51fd53b19ca10749b9812b10be18cc12f9603147e48ec7004a3faa764dcc3dc876b0256217c672841d2c06017c98c8d6b147e1c2c6f78cf8947f16642c785870b2a589c72c8257147d37be12b8e7a99cb4dcc095885f2a76097c6728def2c0618ccb158423256558ae719870b1c493886302842325ad37be38e871b2b3237bc9828e4d0e1638f26f7cdef082210a46b58e449bdf189c1b8835f10b20b5c6674ce5ac4e259cb0193730256217c3dc876b0f66474402f953b0e3e1c6cb158411086237bc71093191ad600d46b38ce51c8a117c31082cf0d3158ae67f825f2c56108c96b8f65097e06c42bc962d8bb23692b15c71b1c7217641a48744ac531bfc7405627999e4f9602a837106be4f92b01c71d0e3656629b9c25f2a7618cc9b955fd8e3e0dc41b38649280e0bd4355553b92ce0a5c6c853e5a80624ec16b53d98c4e4f949ec8ceca7cb3a0c3248e6b057a017c6fb9371826e4c2a7bcc71d0dfa13f493e496792ce03c415249678cba086c30d92e71ef2259c207871f0e3a3a0c2fe937127431afc729537186ce0db49b88334a7231bd493e5371a6e2105c12f871d0dfa13f4291819f24fa374c0e2866111c949f693e9268a6e31afc71c4f799ef203c465893318d7e32fa973c71f0e3a0f3ca9d52c18e3e16641b9858f0b0e38d471083cf11194756313871d0e363d9a7a7c6471971139638d86ff1e9e386427295be92cf259c7048e831ef21974708496781e20a940788ca323aa383420b821b0c3619746f38dc70e3e0dc438e83670bfa4b0417b8e1705c219844b352c18d6638728eac71f0e3a086c1e78f791c22186ca9d4f7981e219541524f77a6e2217a1eec46507b93db638187091cde395c7b3c4e50dc93d9621193e49e83395c8e88d109e3310742118e209e2b38e420b8cbe81e30a2c14a80f1081f0db41b38332848714bc97240f184861044078840f1e231484a0f4e039e2a380a207c295048610440788529081e380c078824308220a542948f15081d03c6121840f01e2344e6898d8881e310440238f1101e248f2788cd85082a3622078c411008e0dc41af862707de03c411f4e039e22383a68fcd1f082a10647124d1f9c7a107c7104d1388323632337c85905ad103e14c8d9084870a64207866f04863902337c40f0532097c337812b05164b446eb4243881e0a6412f866f02560a2c6eb8df71a26347c16f80650485344e14c828b081e37dc12f866f0256375c6898d69008e0dc41b38f6705ee3d92689c71f00d24e8c41d862b0486344c735440f852a0a2c1b3836d06660a2c2078e031e81103e12f866f0256103c124828b1af1380e1b6836705160a5419a84350a51103e701840f05163dda701c28b052a380c7b68f1900da1c1c7284f779b1201b46bc4f6d9c1a01b46e34f67886a501a7b2c071028e10d409480b729be507a701c28b04be19bc0958e03048a35e2701c25f05160a543378e030e3e0b747b28de305c23a0432486aa9ecb0a547a68f4f8e0e1c147074e038256380c6e24f4d88724e82701cde70e0e380c3888df326624b446f7466f852a0a6438d87e90cde37dc6f3870d1c0218943838e030e2237cc9228deb23aa181425f83df09d200fc69a466f85320a2c12f829510be19bc6c84f478bc21bf278fc6470d553a0e38f871d04360f3431385fc9a270b74355466f8e3e16641b9858f0b0e086c68983cf0cde189c4468e828cdf3c7c6e3866f1c113c7e1e7871f0b321c741b9858f0b0e086c78f888d0bfa)) (q (ReplayFast.packedGroup 6 0x12043188cff049638cc49588851ae2328c19588571bc1328e1258645047524ae24087f723a234a46a781790c8b1c4470c417981e219040bc86210f7650a2125c70b0477092c11d83610c8a1c34707464586c208ec125892b0c89327e241881a9257092c27246458e1a38721b0c3b91b2108ee1dc8d91047618143008e1284771914430885f10ca47443b58d511b3a49041258def090203c410d862527de0d8411d8e351c1234f4495844b194e28fe0308031037e024a495d24102561c7c38e892b0bfa193c3238dcb1c6249ac3518d14847703c49f786250c62120438e871b0dca12fc1ef8e21000200b401f803b080608ec6468cc509fa112c516814926ae15ac6f946459aa218c412584810c8a196c1b0c0f127de1894318824b1bde120438e871b147e386c7048d39007e1b9425f83df0fd249041b083312a76357427e806b08050d86078836706da371c1398ca306c20cca51fc2831af919162408e190cb60a0c700424b9bde0ee42409603049639bc742863119fe0cb46f0864510be196c42bc26d1c0119161968de100da18c438e9241080613f437e86471cfe36ec700424b9bde36846a183b9090203c419686451bae092c6a3864103ba50a42f086211be63de47068cb08497092c71446458c8a0cb46bc4645ac0633fc24080f10c8a1af435b8857193e09b46dd8f791c62178451f86411a99327e24080f11bd628fc69a864103ba50a42f08df31b02327a42bc63123a2218432d826d1af91916120960319fe18c424085870b2a374c27c864524d213f471292d104da34d46f58a3f23a2218442b844b03be15d2322c6450fed38963d98645a3a21912125cae50fd204ac9208e250c56193c3238dd71cd601b4125926a9c4b1c7437e84fd065a49a46eb4dd387721204078864103ba50a42f08621065a37cc6e98cb11bae3de4706c26b1bed37ce22587bb0179374e65f8de51b0309cc7bc485790ae196a6a1cdef07720fd472b8e610c62350a125c6a30495350e72b8e0d1a8632b424080f11b022d6a6a1ce25090203c42c38595008e0efc19684f11cbe374c6f98d43260e0764ac34e0d9c4a395c24080f10b0e16542518451077e0cb42788e5f1ba605e46a18df3899a4b241368df282f3011c0ec949b02f137be1dc8d912c0649326c0c2851be5354672f866f8c4a19ba4b6c6c319d924ce0a38eca86c3011c225836090af32fc1398de48c8b3a1c71c8a3f1aa11906028823c8773191425186450892215c30d8481077219bc3208e251cbe24cc6a193f50e06383a499c63b00c22b943f492410dea100a320c3b90e02215c1dc864508921bbc30d866f0e124b843fb91d1090238cc70c864127ea13246a74641ac321aec6c043b98c8a112442b848107721902456c6bb210519061fa871d0b1e16546f58e350c8222644b68dca8773191422485950b0e186c33784f110ae0fd424080f10e3e0dc438e835f0b1e0d9c10d8def0c821bf444c85fd29ea1ad435f832f05ee0ee445689331bc238044b6c26b1ef122b66f98dd304d622b2499c4c7119624cc4b6870f061243626f7c6bf1d11360673d8e590e02420a337c0f10e3a1c6c9f7866e9ac339fc9f78d4c99fb38d4841846519f9340671c8e6325aa3a1a322c8571a0203c430d86b509021c7c1b8871d06ce086c35f8d61125617f4702864505ee33846f24d618d7e35843228de504d63812680c6b51b3133861708b4e90af1aec998861b01e21c7c38e836706da011c2268ce30f7602e40388cdf1a0204b23ddc37106be51d2337d3a50dc9120620887bb19c2120490288570cdd358607893b48cdf19bc9d08ce0890333846b093d509013586670866f27421eec67088578d7e3c52240c0f10b32161c42b8cf70d76120242bc37106be215a670cce11b21346e78c8cab082a329a670c66f0f76362420e8c928f7719bc20880f106e20d7c02387bb271208dc9f8823d0c4233847208d1f1a3651d405e4d1b80e601c41b3836d03be346c7064ce181e24fc402393890f7601c4039841119c2052405e8d85082a104c72b81df081d346e19f83329a03190419e4967aa72259a3ddc0f1008e1044a9c8ce08cdf1eec33780f1008e1214670c0f106e20d7c11b823d0c420b5a3ddc7bb0f1e3384714878f0436189c0e48dd701e233dc6fb826b27b133863dd842501e2338467b8d010dfe580c9f28e5e9a03163c1e7821b0b0e1c7c2cc83730c4e22340788cf727ca3982670c71d1c4a253c6f78e34929f1bfcb018e328feb1bfc73f466f8f76329c20880f119ee189c1b8835f260a19ba3ddc3cf0e3e16641b9858f06ce161c1b6821b0f76072444687f500fe0cf23fac7f50846086c3dd81c90822107c4a7871f079e163c2c3859906e62234656836706da102419e494f84361c7438f83cf0bfa19240e480f106e216641b68595008e425c11d82bd129e0d84984815f005652244b3c14701a1253e0978e5d028e346c6f98dd304da2206032930a8f771fd420f84230822016631286210bc218141e292a3273601640408075193632b465a8cbb191218ccafe8cb90cca0b9c3dd923b19791eee10a86c50bbe1eec12547fb81e20dc41af848505ae08da3facd910f1f086c30d92e68edb253c66942578d6e394a078c0f112ce0a24146821b0392189412b44e980ba06e47b242579b2236743868d8081e303c46c441c98e3e) (q (ReplayFast.packedGroup 6 0xb9e1388fc3098e3f32138c4cb0992417212bc4f328f613d2125c70d20cd07262aa94c48323064481c827d2061064613c8275209505e602083de829b168452f40f1858a09d491f400181e24fc40004081810237141388de6810309b41418dc680b31564afc402d83be02ea000c179090203c40168675000201640408e411c5232c43058d7d090a25b412b40818f1e32ac2268ce30d6a1eec1738e4880b300040bc80591c8205e49d040598f1e00041258e6b1c5200d4016860b079e1204078837106ce086c6fb86c319da013402c8315249e194404081c905f621fc8ee91f30c4a0514939814d09fa06942188e6f03f635a472b805d03224bbc68843159c2237dc7358dd70c720b84207888f0812071472b405980020c543c78df7049639ac714848101e20dc41b3960300b239bc6eb82f700be0b8441d8b4f0f6610c47a043158f1e37dc041891f04d601646eb424b80021e3c20040018002092c71886b71c71092e000824b0fea095c65c86b7197d095e21a93351b31092e000824b02f2095c724424b800200b4300848101e20c54b0183db1cfe1c6c2308ddf04e635ac38588611cba4744218824b2c3111861969628813709cc04d43db8e3e192435582dd00b20f6c14292ea87b71204647809b80be026a18ac001062a10c41dc843106ce0db470b83db23fa1db419943db8c9a3d0a18ac3cf00021c7c38e821b062a18ac2fe86250c8a383c3868d50862b1954041891f005a180424093ab0caa020c48f83cf005a1804240871f0e3a086c32d88650ed60c5472e86490bfa189435b8d00862b120401a8d110fce0c5443483db1b3900060008d7c87b703c410d862527de286218ac0f11c12383c70c87e727de34e2173c0470d36120407883710b1e0d9c66f8e470172373c68b82ff00e20b9c5fc8a3b041e041c5804001805a19d43fa8001008e1fea000c7f50c5a00b430084810436000465382850cb6217c09583151b96194404081c923e61894218962a862b0b8424540598b1e1654328808106560cb48f991dd086214ba000c7f5005a180424080f10d860c541ed8c85290632ec00091d110c24c6c11a86ff065a32f2000c48101e22b94646864100b2490c37f8001197a221c1968c9a80b332b4218805887b7120430086c30cea03c4142931b10c247441ed94831b3a1c2c24080f116b610c46c643db890203c41b8835f05ae50bc67c8ae52852331218ac02d0902180436187f50caa03c448f931b10c2217c43291d102561dac18a8461190a337401a84e91ace33241ed82dd05c2493c66a43db805a19d410d848b19aa072419884090c4a33f4674870119f10c562408655123e4c6c43187cb10be21cc43091d10fea18b401686650d361804078837106ce161c38d859507b6586496484ad191a1a949f78315125e10c427843158cea2e1c5ba867f0d82127c18a83a50e8911862408655123e4c6c42f887310c247443fa862d005a1994078837106ce118425686a5125e10c465687e7098e32349f78cba895b0b74170924f1935118638d80f1090200b498d88630f9621848e880351ace1a6c3fa88650ed62234495813508c2217c1e2862d0cca18040bc84ad129d28660e48d30929f0dc41b38b73125f1a6c35191e705ee2d3a256c49f129e24bc5c087490b5e1734256936a929f16e4248875d109617345b0492b944619fc50e86a3062d22361b88367025e0514b08809105f6016c9278d0e8feb05e46c4402d82f200b43fa8e4490af1bfc72647f58d7a394a337c7eb2c2100b624080f10e3e1c7410d83cf0f1e00b47148e67145a188467681c90bfa37dc01d8dd70c56192473582e107ba53f465843dd84d604dc02f93b72c2100b61e7871f0e3a086c01686490bfa188435b8e7c8773479cafe402d843600b41dc81c90c42479c21a8856877335f411ac26d1af100b63378235077237ec1ee91c700590ee624080f10fea39e45169419077233d465c8497093a04dc50c47f5890203c498d886110ca47443b5802d0fea00d401d8cb5090a33c23fac02d0c0a120407883df046e12040238051009a32d46a48cf102d234ea016c48101e252ac1dc802d1afd19be0bc821b1c5a18844a792c0846b0f3c240871f0b320dcc2c78587043608d4791931b0c42223474096030fe90f76240931b1bfd08d611a8dfb0d7a381211ac85f025621848e8848101e2086c11a8e79145a188467a81c90076377c9538d6d081239743f392431ac108d61e7848101e21c7c2cc871d06e6163c2c3821b046a193444686890c4a39ec3858e5908622d6a11ac85f02560f741e780f106e21c741af858f06ce165410d924f0ca202040e48689046a479c8ee82d710fe10c40d2852e87bb03c41b8835f06ce0bdc1ee86bd05ae376c24282e1091632d21eec48101e23794170848b169e10d465f43b98e3e1c6cae943618c961aaa125c6df16f108ee01d83dc82f308ec29b866f06c208ec29b962b047614dc2ca858709e20d8412583b907ea120407887cd1256328c5ba845102f21c2c31892c91a9d328e26384c9197605e46a7492b99460d82322c70b0c89092e1dc892b1c5208ec29b83f50496114424085870b2a19bc2788e6f098e3072495c24b047614dc1fa871d0b1e165438587050cde32ec74282731132378242bccb5050a37ea125c23b0a6e19bc1dc8d91047614dc2ca858709e2) (ReplayFast.packedGroup 6 0xcbc05f4b79871251725bac1f50f261f7c3dd41cd8aa2022c0e64b7385ce3f1a5a7c5a50e7e1a4ca574a5f8d26365a516c5ef0bce0f3c1e684110cb2198c7839125082e44ea511d0550a16417a50cc4171d81278e1c3873f0775277e285900293b7170cad849d389ee1b9c4e7c3cd07a6272e2d284f292db002c4e9896d12b125c633f912892570f3c835892b082a42024b6cd25239e173a397c3890d261cba474c9cb02d223a24a8c00b13c605a447c494fa8ca20443c8492f82fe1bbc298491f82d2535a479c3992a9d230ea38873b12e21a8c4ec43ab86860eaa2c8c5910bb50fe62d0871b07a20f4c1fc40a1a38a0284648487f8dea27621fcc1ed07f11d5e3ab873d093e02ec43f47578176129424c849f136a230c3ab80dd1e751d5e24c84a50ead21fe00589c290eb0c547f648718b7e14b23fac5550ab623ca3f7c39d27e51fb6873909f05923d4a3c7c39b24911d5e00b802501ed02ee05d87ed08321e3c3ab83cd0d7e41623f6c3cd0f1e0f3c82a478f8176104c20f83cf125641923abc0bb079e41ac1e6841320c113ae3068e0681771d5c3f684eb01760a6485a87ef0fea01b43c787570fda02ec497825f079a44848a886810f4e04ac41d86b522a51fd63ab84eb0fda02ec14990cc8f1f43d43abc6bf01751a06162876881e30b145f540bb925e1fbc3f6825f09d60f3405d894f222e3ebc8a3860b10fe1adc8a490ed0c6e199424682e319f621f43fa8875218e0f64901828f0516441c07890b087f317042ce42278746537a05dc0170822007c2758147016e24bc3f787ed04be0f3401280bb08be1264092812707f2105486e91190c021e3c360911b0d020a2c85682c525da21c43ab82268d03446c33286010c620b741d1825f21860bdc036824706b61ecc8da886b0d021c843a2478f8d6e44821fcc025003e13ac0a381270fde0fe431b863d22920bcc86343f9925e009400f84eb028e02ec093812507f21adc8a743f9879a445c8a3860b21da0b741d1845f002e104427587ef0fda097c8a487f507f21e3c66f90c72382091c3d9886b251e4c347b7478fa28e182c858878f123e1da23fad1470cca097c43e86a5218e21d4145886b0f1e4bb205dc41109d6051c3fa83cd079e542443f80bb094d21f631b887c929f1fbc20a83cd20ad24be35d86bd10ff453c3f78415079a44823fac3cf079a347c72b47ef879e418a3f6c3cf20c610442f785e70cc60f34836841520ad1e3e85882c5228d19be1618f70880b18ec20244eb879a0f3c27585d30d7e585a2e9d5b508361094210911089d713ac35f866f079e0f342e9877388261064779466f879e0f3477b460f81ba25422e9ceef0a37107c77c44eb879e0f34b0b43e1a0ae418c20b8ebe8787002c4ed424b87460832051c6f52105019e1e783cd00cd002e1e783cd10fe002c033c66f0496019c34180a284970f3c6c4841512563642033c06701770f441e985d30bae1672033c66f079e41ac209868320ed002e43f8411079e0f34495800b20aa416420e84191d76415c125899d0b9e211c3c9917d19064d0403381df0e1a4112033c037079a0f3c82a83c3003e005c05b80bb028e40cc7c38067018613ac1f0875302c6236a1f0c21504260f82275c7b90f5a342c69083e1a0420a2c807424b80160f341e7905510fe24ac82c841907c1002e43f824b0826002c06983e19a461e4c275400b90fe092c20a892b0822104c83684171d82420400f80171e6600ec28d800b25fe48f405b8fc91fde06c40a783e109d7211c2e7899c87c31e3c3f783e0801721fc495824b082a3ccc840903900160b1c275400b90fe092c20a892b082e3b040a38f8d20724204799851b0076104c014801f002e009400587730fda0f8442385cf093a273a1f0d17d0f1e4d0430783e08a371194275c6bd20f1092e43f892b08220f3c00f801720ca108c302841f1d7a418c125904703be02dc05d8149028e097c14a828f206a3cbc7c490112046342c42993a6849721fc1e7892b20ca107c8318d89079a13ac39085e707a217e412586e528861c1c834851b0fe9092e43f83cf1256092c832492b879e24ac35f906a925724ac20884170d7e3b1c2f385ef2086198c35d825f05360a6414986b5210a414c80d902f2112182c020806d23b203c2495c3cd0d7e418243ec06d05c221f441d491f9ba24bb2475d1bb1a4922e6446934e86ab085c10c8354911f45c48ce487f8ff621fc4ce44c38986206a43fc49f12f9218e1d1820a8ff71fec431887f108e1e4c8be8d2308ca518a43fc97d0b9e17342d485b10b5616b41e783d3121e27642ac887e911b0374a1c486392fa22342518862911b19bc4ce897d079e0f4c6918793108e17342d485b10b5616b448789d92bfe21fead888ea90c7218c45c48698dbe57ea431c0dd0ff725f424b89828cdf19bc1e685d30bae36146c191968feb17bc2fc86fc8fd71e5441384d08f770e441d647a98a7e277a3c7c79322fa320c26693408edb1b640b08e3a8d0717646d185d90ba217546d291968cdf0f3483046458c0a108c33792d68c7318343d4462b8d760b52194c329265513a65ae8169150d131e0399306895b183443586830e421b9a240c05f26321fac11d4461a2063b7a204c61d0e524a3211dc60b04751006163930a87b7419413c9034862b0c547f5850320d10c5628084ff1fe5)))) (q (q (ReplayFast.packedGroup 6 0x1fee000887f0ff636f243fc2c5058633c2017c02f07b920b60008d748c17182c02082c52a211fee1638cd08f531afc6d2475782924b2a375c1330be91a0e1bd925b03ed183e259855f09e107ce0b481f28bf3002c16b82d3019247b2256c2c5095917d613c82c32a25179e7f38eb903663f021fcca87068a2d621e7c00b0c423282055c00b0156001a05dc0132555019e365956e802f330c00b8ec104d6409a00bc28504da3ad2005c683133a002c4e983cf121e019c1fc80170a6e02ec485854b125e26ec3c887a902c2459200bc01713a60e4434195cb1339005e37785e7002e257c4c285efa33a45cc917401787f20f3c00b819f0a62158c2f389d307221a0c4ce88fd131a588cade884510a2040472587e52a4a250c64789268bcf002c48043f9801624044e98683133a002c48783f9292a228440685e714821a0c29f899c8bcf1a0c4ce89d300ce0e444df85552b950fe603389d307221a0c4ce86f5137e15541fc88cf1ac621fa1fcc6f50d0626744e98067137e15541c8800b121e172ca669093108a04040bf917111860e7c49b43d3867e56321e8c34306370c4c1d840678d0626744e9800b121e005c1e784a30b9a21148b895db0dde019c2b3819f0a61019e4e98683133a576c033831b119e587c4ec431b93a61a0c4ce800b121e525a033c00b0dea245200fc50b20c5002e00b801f001626742b587568017002c4d089d300ce007c58188470f2645940b08017139e158c4ca871b03da007c2d291970b52274c0338b03108a45c4a4b40678a6e02ec00f81ed001614fc033871b0b4a465c2e1899480cf005c1e783d313ce276c3fd401f80ce005ca73801f0742462c0cc8581133a274c1c885f5160621443f288470f2621142f785f90dfa005c1bd891d22ca07dc1d7833f02c20cdc0f281e106360d643758571015e1f5439a82bf0d221a4c307401f80ce2674a7389d3003e179c2fc83910bea1d1437295cb211a1c0c48e406787a2002c1fc806713850f461e8801690130474a7147f5904e20221e8c56f0ead0f362da84ab0b8e21148b8882d0e6e327c28640298d7a423a00bc9b1003e0f3400b802911c2236c48e4029803e252c4bc40178a6e005c2ac88f8802f00a400b8173139d0f363fa88ef13a60dec58188470f2625441e688a926c6232a1e6c37b03ee034c0fa83d1079a1fe465288e893a7007c4bc493790a21f94423879311fa47842f785f90dfa007c24e893705f60da419b89a5867e1eea4c1c11d07464782497d17722e2458c4979494902f0e8c40b497d8fca0e7ca94833f29f52396a66929505c642ea3fac4a3003e1a0c4ce87f5134a23944b6c55912970d1448ecb0310a21f943dd47f58d0626743fa85cf10a21f9446d801f12f21eee1bd87ba91b7236c00f834512f10f0e08083c2921b0d4c0fb48d59f46561487c48b3873647021e1d029261d00962d785cc803f007c1c28399076e553c341899d004a16bc1e185cd108a45c48ce895f0d7a25b2012c01f0e7e243200fc683133a009400f891d12fa22cc4a585cd108e1e4ca6488d492971a0c4ce80252bea252c4bec5af13390096341899d004a2476341899d0b5e127448e894b8b92211c3c98982923b128c29b80bb12f9234e42395fe918f0dfc9b145b7872e16da459c8b32836332446347778eee234c13a827904c24302469cced04c63b6a3d4c5e70bf20f344e945f58a961ea200fc01f0d0626744f180258b5e00920e4c0db1e75028e29f94d8804b002ca6888d2803f007ca1e86bf003e0d3c05685e7002e08fc153401f8d06267424e84a30b5e007c66595910e7e17340e4884522e20e64a49834b033e0d64a128cb2803f127425185ef0bf21bf400f89e3014602ec0ea81df1a2d007e24e801f002e00942fa83870e7e50ac9af80fd256917d62f385ef0946198c341899d0b5e127405180bb0a6e24742f785f90dfa179c1e783cd0cb228b41a586e721a63c143818eea814717d42f386990bde17e437e894b014626fa68bc3991a1f54d4a494d018ab2172a67fc5af29b123562ac88d48c1f183c45946c38c161b0a4dac3950d46042440a494b936a252c33f89c28eb31d643924cd586e2335267ec399295933e61a5923699eb46e49144ceda172099c86a4ce981ba0e44671c345271523f647e89b1933a1a0e341875692db179c00b82af05a60d2411e4907823a54c247ec69b11fa241c35b86b524420e2c2d785cd108a45c439b908113ea553c382896c920f1a6c4d485af244217341cb8845120e45c441c94e7136126a634d92e89257429c85b826d2135247e2a6891e91fb24ac35b88fc92571adc24b892a925b3bd44968efc9257002c49589c2928f04048ba424b823a092a383c707128e45743819108928f1bfc386910c8e0f442c8af870722b524de4a38d25135124b620a8f08923324642e3491d923a24b4a6289368ff71fec4e14cdd871a0eba66ac00105a53326a688d24998b0dfc16381f6997f05a47ef4cbb80020dc41af82d2996306fc7dd495192a2459247cc00b11f132b61bd922692570f344959060994f4d8c0b4937499470fdc2474c8f861a0ba24acc7330759234e46994c912b12466a658846921b0e243978693265e1baa47ec49d109e506a0e4c90f1216243447e81c9123123be2ac854b11dd260e4c18d251285243e2d685b1121d32362d184f8970f) (ReplayFast.packedGroup 6 0x1acc17b895d0602276a4bdc5f7133e248caab8661246e086c4cc897b0aaa16bc51685cb239e348a4f3c9e705920b1c85249e79e8a0b147ac49d98bee276410d893f20860b1480d49d98bee087c11089d906ea086c6b98d7b058a24fa4ecc3b52b86248c10e821b0d7e1dda4a2c945133d1a5e08e82f48bef1a5c2fb492b843a086c4954939a156435c1618f5c9237087410d902b207e098480b45f7916a267c49f8dd504362c0c24e85f68d2f000c8d8869713b2248c48d8015004604bc07a821d04360a8435d893892371a5c48d892313b30c3c49f491b802a008c09780f5123624e610d8f35160624fa48dc015003a17dc35d8497016e0d3caab4697a0761a5c1da90428d2f0054011812f01ea323c79489db13b114d634b83892b890f8629a83e08ef302b4ae142638be2007490941fd88aa4f3a09cc2c51e5102d613189390442087419a8b37016a020c49f813929ce4ca209cc139025e4ffa09cc8ff0442257448d82ab07260c1409c81fd0ef124e605a8083166e0e641d0839f12ee23fc48d895d127e0c449ee82da816b02d413195c2923723fc082895c84c704bc00a8023166e02d41a480f5127e325c4bb40b5966e04bc05a891b04c60cfc49c42639236324c13140b5924602d418789db93b6279a131c21d04363c9479382631e5502d609780b51245325e1888f289927005401180f4816b0c3c05a43b19da20ec2647d3252aad2cde06d893e960728b480a82c3207528b616482c72015287e1ab8332928b1b7c4c44939825e087410f821b2012279c05a8309128a24e41d086b505ed02d610e901d0436402c10e900904be005400e82651d6e4dfc95280b9016a4dec9bc8fe5206e10440ec9035206601a42808fbf0c2643c24a2c12f06260c244a2893907364ffa4f3c21d0436403480f82612061276e10e821b2b5640724ecc0db1235274e054822f0539273e00186752a0d21a62a588689387588442349bf8ee63bba4ddc019001e03da4d8c39d29592686a8f8200933b03749c54995871a0c0c8cd498d871e0c2c7058e3e929f253c3fc49858b660fdc24a4979871e0dec44d88a111461e4c3d187e503ee503c09983ae92e706142a0909292cf0e8c08e820692bf19fc49b479da7c21e741d949518a8229024a5c391068a250ea38916d0f7524de1be9481075d24be1bd916a879f0abc8f082f5235e0f3c1684927820e53fa48ac79322fa464a487d5f1245d242e1bd834527024d8a480c3912b9523f6135883a91f30b1c073400b8192012c0054647850e10849ed417d8c8e474c334817c8fe70abc50f91c08d331fcc33486e10d3105e630984c902f11e0e02d878286cf06cc1b348ef80f647d218ecd0b24c650520a9c153063a1e140c648e1913622843c987a311c123a6445889322ee1d7c470c2030f03320c3c08d2291b70514942400b80164602467c00b2459069e00581a6832f002c0cb48cb801637e2461c00b1bd11fce00587f28d13002c34448998016364a43fc00b1b4d215e00591e28d0f002c343482d801652223fdc00b24e11ec6005926482fb002c0be45fd801617f2015c00b005508ae319805f04f60924303827b006608ac3d947a9a3e617ac22e4759828e391a317c051279914d629a8ebd08263aea29ac42108364152272c5af2b96172c1a995cc82bf16bc3ac40819b4a057c2728080881f01241f6436da6d20cda1b3c03300ba024a0ebc88f1115020604081d702be0d9c38e858f0b2a2264701436b82ae073c022836a86cf479c040c1d702be0d9c1b68081081e344c29483348103057c00081d70caa0a7c0408b5a87732e9c0728c26846b00043fd8dab19b20b246fd415f82be075e3d48d9082bf1ea46d280011afa057c0eb808305420ee435b823506e20d9c17b88ca8773107421183b90d6e1af46c4837106ce0bdc11a923b0c5e14d46f1462f8c5e0b846cc462f80020dc41af82d3166e35d41628d94877310946c6424380be54ca0ebc1d71b4a1ea46be815f0772090c1b8836705ee08d4000835f19360a8465c82e10d7a0b4c43f8b368487057c6be858f0b2a50d431781d303be090a317c37106ce0ee417b862f00ea1d5c0008d79199a35d468488c30dd518be03a93ae83af36940eb8d7d02be08d43178d890d6e0d7c68985d90d7a4a0c1d29493069220b464d8cb910fe1ec2416cda50d7a02f40a487fb167118be1af86bd19a914d66e588cf19c9075e6be815f03ae36246bc8d7d02be08d49c841d7846a00040eb8c9b192e32f465586071ef236ec7a741d7846a00046d08d7903ae181c30286011b6221bc6de41d79b123de46dd86471b31057e6be87a91b4a057c6498da51afa479c3d4815f065a215c6d2832d0c5e13f46d08d890a6a142c2ec8d5503ae15da317cd7d1b4a1ea40af882d065a00046ba8da11b1218bca0492bf19dd215e212841d1a3638f472888cf10ad20b60008279050a325a0afc32d051e057c05e81df0a6b36843828d8c82bf002c1b6828f098e1654195815f00e654e446d832d043a0dc42cc858f06ce051c4b3802b014a2384927925f0a6a20b468f85d90aed238635b82fa91b7002c14784c700e608741b8859906da165402493830656259c9b248cf8e3a1c6c3118f66919735e46708d98905b20b46cc8d911a6e3332461c5990b1e161c2ca82df12e522a6318940890ff000464b82c51969)) (q (ReplayFast.packedGroup 6 0x1fc683f8b770c7a23843f84b77a0fe18f413082230482104420e841508323b1482f907500721fc402488431a4201bc3d38f930256349a3f8d07f0446090479c87f10822107420a84191d8a417c83a8039008611e44dd88428fe318f4036826127fa1426303885f0cb5141609593a91a163e4a124c4eb0d5a420a01cc63d04c205240a38f391f260b0c01c8d272c362fac3d9845f20be480c66d883d20fd03161248fcf012e4e3c3d387ad20ea49043f89269018a13f425f81d50ae9092631e806d06d61ecc12441fda0d209840fe829b254a41d4298831516ed07f67f9861304c2414496892a90f6649f48e892030a0a142468c8681282e07f2121c24324c623f2655c14501f532863869050993f1c4483a4c9b8e2241425c1c1c103763f3c0058ff288db19fc2364ae387de0fc423a846f09aa1672492c14f036a0632420c84125862b92490c0472761238613c95028f6303a441688572a011d8e0f7882d21390f3e1cf94f1055e0bd412c87b123c20f3c34d89550ec642741ba838511c25104a9894e3150e2d645b08b5f0722150485d48e1855e25545718ae1073e53c415782f504b20f3c3d88763213a0dd41bb91e10d36325c4aa838f16c6248449285bd0e764a8472d88a10f221f7444581f50f461eec42e814f281e06d403188e095c70e7ca7882af05ea09641e787b10ec642741ba838512aa2d623b1c2af12aa0e7ca788c9723c21a6c17a82590f62034c1e7882d03de0dd41bb83850ec60b3469195730f22226c57185b92b1a16bc574944117012b8e1cf958d0e6e1cec3778391066e0684571476396de2e0c0fb83910ec51ec61cf82af05ea478438e871f19761a3c3d843cf873e0d6418f8321105a0f3a64bc39f055e0bd412c871b0712325c41681ef2a2d325e1c4871b073e0abc84e9217079d297e1bd922493cf0e3c4e7c5b10ab2172c84988470f26273c4edc37b11d1273e0da9164934b3f540d98ee8933f16bca4b477388361dca4ccc05f263108b6308822c91fb017c47e499181a6273a4c4c38526b5183e2cf860e898f0a3c26341d183a247e2345c617251908162de820486e30d8c1b842b38d160aca4aec435266925661cf959a928f09048b442cb87020b2a176c39505d9251601c8d8a91870cfc76c437186e2230a49fc39913e924c619086d6925756343ee491ba8b223fea46884491d325642e548b58e86554229ac3890a69087e49f88b5070a5714349821e81f303e47da82df21a1087e4cf821f04360e1416880d32b8a19d46ea48b5927e22d4ae2838900b122d645a893e91b31c6cabe48b58d260162452c0dd1ba91dde64f95288ebf087410f82f705ea1a6c4a346e7a81e0b8c8c145fb807248e491f45f780d220ec953907a8b2308744958591217e099c87b459184c209e486745358d265712250c37b2bad0b661c48a5e81eb04bc00a802301ea02d410f821b07121a4c16c44738dea3dea1f9c4d524c10ec61a288d8866b1ac417c4263802a008c07ac0f50a6a03da110ced704ce3be202cc05912ed084629e8a4080b3009c4cc821d044208441d0805911b2066419e86ef26520cd43ee91712bb50166013899900b2267a108c263097e009c4cc899f07e611cc013899904c612fc4cf83f311fe16c41c788a506f6084464d89e72716583c94a83b1029e1564031929c88e71c0c387890087e722941088e3b242a222c449889522ee20343f2945913220cd447f838f0b622cdc101916300c6053c4744335843a08841d081ab134a0cca131c0271332267c4c4854b2bf1009e4cf8263066a17a400a80270bf61b9c0b9917f128a1642138c6d913b5098e19a8271067e17a42fd86e704c625144cf837b192e0e2c1c794df11fd098e2b285bf0b3e183c8bf81d104c651a2138c5e90bf61b9c19a83910bee267c4f38473268238ec449875f1a46034c13883430eee22d2138c16122fe15942f48015043e086c16a82d10d2a0d5c1f994df04e24ffc4ae8cc111fd09c63bc9073123609c44984473866a17dc4cf85e90bf61b9c2df80150436008c4a2859f0966183c8bf816119061e6c44a94630cea328449f82d52b8a0d741af847307de128407b4ca1861a0c4445ac9230ef222d24f3c37b04360eb46b2938b0fbe0b1cab9893e8bef267c1c885e90bf61b9c1bd83af27721f7c4a2879313cd16462fb8e3a8b1316242c84335872217ec2f886fd043a0884650833f06720cd40bf83a111fe2644a389173282132864c889438722250a64fc7dd22ee45c46494c9b8b622682516cb031e6a04e651681391e49325e8c883ac9927503ca029182991f16c41d695a30fc52cde2d88d0093cf320c4edc16122fd276610e821f07461a5a4bdc5af0e7515362a685ca8eef532449f45f791b205a44c4401d8732007211ac21d0436429cb0a90d881f31a6c46a82e305c23e6200ec0150046007449f80810bee08d424b84a301f117de00e835f0d7a0ef200ec015043e007411080230bee0e1c1ba80072bea03f22fbc5e90bf617dc4ec8777127e279c37380150436008c4ed897b002a00744a2899f0cfe2cdc05b849d12fd2cde220844b09ed279e4ec877712f624fc2fb85f10bd208742fd821b03be0d3c37389e71246251427b92d92011279e2f485fb0dce005410d802313b7279c0a480f492f7005401381d902e51dde49f821d043e086c4bd8777017e) (q (ReplayFast.packedGroup 6 0xc4047901900b63e4c16790870d62420c6b5842f0d410b3e319805f00aa0b8444383dd0c023ce4841847f059e236a058c12320fe0a147e78031011e406405890830c020d9c843862d085641a420e86a100c2196c217c13710ca3ce43b59403257a41d2215c05b1f26194411243678162420c091907f011e406402d8f931f9e138c144905106ce41a4a03842b193d0d9e142841d0c624c5451f422588524a8a058c12320fe023c80c8055127641d4385871121164144144939e811f016c7c9812320fe3f3c01e8279011e0d9c84180b110c2480c690883d1e720af4027847f11b502c6762907f04f208940589068844b00e4816907f04f21944112847d0ca20bcc33486aa86cf3b1401c902d20fe09e401e822309d61eb4901876b10c202c48348651044a50241b3862d1fe6421c71584e2844b104495140b1883a22a2047c039205a41fc13c8049011e480c43080b120d218c4217940920a210441478758816301e499d408f84f2348441e84eb1e720af4841847f255d016e112805b08823b1202dc2250822023c80c8039205a048c83f82791f9e00f402d81350f06357c05887670ed63ce4841920310ca187c23f8dc9107a487c15e908b0d3211f6843862d281108960479019007240b4091907f04f23f3c01e822505ba0b8c843847d210613ac901886109163b1409a80b08917048c83f925f20a20c74217c6312812106421740b1824641fc047901904f23f3c01e84eb0f5a1dac01c902d0f0602c469984251fe641a4686907488fb023c80c8039205a048c83f8fcf007a089417190870c960b7413c86070c3e11f479c81330186348416185fb0f5a117c3b583ef001e012412e8ec5054e02c423dc32b1fe508961128ec5026a11ec841847d0dd63ce223dc279088713ac1628cb6844b1bac1128f38863b479c8344225809200e4816827908fa420c27582c50f561f2c18b812f10b2203c311847a811f3f3c313808f006e00c479c8ec508822162047c62700aa023c7628225051608f2112c08f1d8a189c091907f205a342c3d98771088221bc90288592106117c79c8133018623e2047c62700aa048c83f8fcf1b3e368409a808f037e06cc0e090511fe641d4195902d1a161ee43b596110822107457190690a32507a047c285063a40b4112808f20d24fc4215828904d3326c83a408f844a104409a86a1011e122a112c285063a40b409a920523ce41a435084772105048e7e782691f264104112906902463b1401893c9205a00e480c8055241601fc7f98d6f0a11089682082691f263f3c9ea843f1e7200dc306902d0886336c9028ec520320894299907488874f5479c80c30266117c23b8443210518369ea8f39018604cc21f8039203236dc902908308be110e47c876f10e61ad467d908684d33f3c134806f00f23b1481684ad2032410400784430a134f2c82842699f9e183480c93d3205a41041348299052e3b148288443806214249ea8f39026e35dc47042698c1a406402a861320ea110c82093d3205a482c834806d27260af431f908704d24f543ac8f3926e23b12134c26904d61ab231fc63f27791ab6762802d805a4142309d20b20d2410430690190c263b149e9902d04d63f3c0e0803100be106c0498765025623f4470461380aa0a6422387588c1b3f3c256902d20824f54219843f1e7241a411290750a663b1414980490eb114ce13b81c1083610dc4564225858600f49798ec504ee04dc03087cf052241441128509838a06fc83a92cf1f9d12b601c904088f7090c828442fa0ea4914121c70d211503160e78fce80730314762803920d2090c82f812320fe181c130886f21060b142178f931a163cfc3d9442f818a3b1401c906912ba421c121905f10de420c3328123009210bc03a8261044609043ac814725460a7c42180b725ca17b42f081d903a614cc1f78ff3096617dc98984ad0f65090e0628ec504863e4c0a382431f2601040628ec5007241a4130843312ba41fc843847b107a1e9c901812b10c217dc98d8ff3083e3d3483a447b857a0b1416190831e7211ecadb42438082031476282431e72019401c906904c225740a4908710761ecc90184eb0ed2420c15e847b01f5090e03280c51d8a00e4834826113f21e9c095883b03fb257484340c58a1241fc062905f006600e483481fd04851426062905f0c26017c31984230c16221c245d08305bf1ac484340c580be00e48348261018a41fc31982df1076342c8438f930852501a16fc0330f6604ac90185091a4213ac20882479e7211f4841424388663e4a0fec2df04c207f4275908304861aec83f424384c218cc211848b025614220fec05f0f4e04ac41d8d0b210e1ad483f40c5807241a42198f9304c2048c9ea81311e720b0c44088e08073098403687f1018a00e4762841720be4f5479c82c3026e1ad498590868073031420887f10c7a01b413081fd20be010420990750072090c3d9920309d622b2121c2471a4e4e8c16e8f931fe601bc993923c83fb1fc4036826103f903163f8806d04c2090c76280c520be07f643793d521063ce41148b770f4d03163f882431d8a113401c83f504c203140fe42438fe201b46558f39128a04dc306824321061ab48434cab80661fc413093d520be184c65a87650f4e1fa43c1923f1a323e4c15e845f195532d60368b77825620ec470c6b5210d) (ReplayFast.packedGroup 6 0x3e4c9018041205a087404a86471706414479c82691c9e4062030c03500c2352c67780910912120c2558137279d017602e907500b600cc83f803120be00a4302865b0c6210c4834405d80b600cc83f803120be4c6c8438041205a00b476286b121061c44828808f00ba11ea047c03320fe1c2c845871120a20104816802d1d8a016c018905f1ab63f3c04790190c4a09a2047c035058a18e42a98d58808300c482f805b006641fc31992b3005a3b14018905f006641fc014804120d210c483a80392032086c02f805b10be2194095876b1a163d944cc8f9317063ce2020c05b1eee00cc83f802d1d8a35ac062402d805200cc83f9041005a40b401c9019089602c2016c029006641fc0168631086a41a2016c02d00b600c482f803320fe181432d803120be00cc83f860510c247441ef84bf10be4904014844b086a41d48348d29110a3f3c7f981cf06d6055c3d79018805b00cc83f803120be00fc0208fcf20320a2c9f7908b005a328202dc03320fe4104142827905063b1480c9051005b0efc845803320fe00a422582248053023c83481230062417c019907f0c0a00b476281fd2116016c8e88029210608ec79c82290cb621943b58e21097e00d4a7281d0845300cc83f825f04fe520c80c41fd806641fc0168ec50062417c02d91d11c4212fc688870d15ca41d4828908f1f9e17640ee857883a34a8c82087831f25048e019907f0c660152047d041006641fc318803120be00b4762805b23a2388425f82850f9a41d4959863100c2217c43292410ed633bc7b284fd036215d202dd04110c21fdc3b3803120be00b47628035006641fc142931b0f06421c7c9940720d21f34030863120ea100c7b284fd036215dc2ec908e805b00b45ad805b205a023c8349041006641fc318803120be0a2c80c860b018b00a4841402d806641fc016901904f24102016c25f011e016c8168073006641fc018804720820a0c016905120ea0efc9cb84c7062a13dc173853118cd024e13c802d008e4062047c05b00a9019618f94b680b700cc83f805b04da410202dc03120be00cc83f860500b6420c820806520d236ec16f4065a08201940478f9280cb00c482f803320fe1814032888703f9023e03a84ad20324104023803320fe00c482f8605280e421c443931b00d221847f991d11e9a41d40a38d29018a02da02dc4ad2032011c10d803320fe18cc018905f0c0a196c430885f23a204ac11d8f3900b641a424282952082414468593231f263fcc0a1800b247a3f3c3f3907480b700c482f803320fe18cc302865b10c2474411d8f3910be141482040338d7e423a018c0331d8a016c83f803125e640b2018d0410062016c83f80331d8a111c04784fb1fe600e480c93f5128e4142047c05b20fe00cc7628299048d016e0198ec50882016a019c12320fe023c7f9803320d201fc90540338062048c83f803320324fd48288053011e3fcc9e6902d04de4b3c83a81c50436106c0498f9300163ce4a098d3a812700cc80c812320fe00c402993cd205a4b3c83a841b27ea414413781c52082347409a940d0f71023e018812320fe4b3c83a803320324fd482881c5010605fc0f4808f20d214c418a8879205a0a3454682812081023e018812320fe4b3c019901927ea41d4828842d25e21c3c8454033824641fc01990692792023a019c2290062048c83f92cf20ea106c030803303a23fcc0dd80930ece1d949019241110a18dc843824920810746256902d0062048c83f92cf20ea0cac82881d1211610fc978422984ee41020e8c6110066219c13d93f6824700c402d812306ca422c21e82248247016c2088031087a11e423b90751e72420c091901904fe10dc0d881bb04863fca091c12304ce40b2091c05b082200c431982730456048c3b387652406490414783e3087a10a423c847720ea41a479c9083110a08a47f981d120310a3e018836521161c2c83a84e727d2091a091c123048f12b480c424380a60f8c919412380b6104482089991e7211e4018836527d2048c845422ba082414432a808300620a3c79c822b00b61044123906900c2357c1339018845740b4152822b20324fbc121428f851e4142133c0310c4e09a41339050851f00c423c83650485099e1338c9e84d30a243204267887a016a123c42900b700c4978908b0e1a00c4978908b00b640649ef812389ce089202dd05100b600c4978908b0c06014c0918267095a40b414790411d8a00cc12384e70e9a521c22f908309d60b143d5920310da218434285dd0cb5091e091828f1d8a00cc820826720ea0cac7f9805d0376357c31c824684cf048c047828f04d23b12091c1231d8a12b4816826704d3107418e426780b62d6a112c70b20e9048e01884c7011f12b4816405b8062097c02d9051011e406413f82671d8a131c816408f8c4e190202dc25f0062014c13e9387203100c6018904080ab479c81640318062023c80c805500b63e4c091907f044a1114922908b04d21d62016c25f050600b2134c295194102c683a80b119350896091907f006241d40479019044a02c61df80b0844b09a483f40b18e16422a018c08f2032016c7c9812320fe3f3c6cf8da11d8a00c4058836720d20894208842527be481483a84df08de144c4774225a05a3b1483f8225059e192484343679d8a048c83f841d016240b402f82851f9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121624284fb09cd14162a7855311c513ee24f84a509120f2c1e485bd10361e448df854f1181121624284e6885f041c21744e78862137e25288c8898f16f41e74485894a1212256c73d0bb512162428489886222aa242c3c507960f242de881b10061f74411889b099e137c65943b188620ec2213c3c5078e109a1d8c8c907622342216c5bd1035061629b8185098e12142af84ad09120f2c1e4842d0fba206c271c5b913ad131e29b856528b6120c48944ab87d645ec311872c890b12141e284ab0e7a4182255c5a108be127c1f5917b0c461cf439644858a6e121424f8575030a14dc1d894e71221061626381850b7a0f2c1e4881b059e1f74411889b196614dc1e283cb09ce138c25544e7878a0f2c47684e3899e137e38187ba898f16f41e583c910361f7420141858a6e15ac2af8185095b120c47844ab8a6e15ac2b2848313b9122e0248075016d119e23387f5099d12262a38482890b278424288f687cb0f94a7644838722120a242c3c5079605a43f5936689070f2c1e386f528e216d4419447f87220df41a2954b075911f68ce85b9103111ee167882f0a1d0efe1e283cb077d11be3c9934e889f0f141e586df099d0efe36f83bf1951111e1e283cb289a1b7c923443f81ba1d0caa7946088771d0caa7443781ba11a2218c3c5079222348df442f878e0f242dd91e9040510b620188f088570f2c1e386f50a210f3e9ae8d24830b16f41cb83cf030a264a201c3450f750f3e1e583c9079d0f768bb87a30fba2284a94870929290f3e3d28200877f51243ca43b1878a0f2c36f924710b90dae1be92150e0654a2165c803105e0b2a1b3c5c328d108c6118865f054d0d961578359063e0b4c8d7804d00550c7618e9127082e44f218ec423083a4452170c83f07f10b7e8bb91710dcd0b3e1e483cb10050b2e37a850c8097012caaf8174851f17040d3820a851b11dc8bd4281873e0d24a5e418f87322ffca60824d06d21bbc0c782f684df0e441be95f9075a1c24387944b2bb509a60cc94e303c2045408c817884cf38540fb4263872a1a8c91042498d2a4722123c305055636cc3df82ca81a30ad40684243823a0be211dcab102d2307211ac1492b2d08ae0a1930084530a6449942258516248200ac015192d087e00a87b0843b00543b1417d802a05f210dc0150bf1085600a88ce834f00540d34197802a065a0fec0151195074600a8688839f005444c4189802a21fa0bcc01510ad055e00a86868273005441640f5802a2132036c0150bf900ae00a802a803b4b7c3984015803a1afc10d8015043a402202cc5a72a99009e13b8edc804709ac769401d82ae007400a821f061a0c3c18088bd12c227640c48902803b005412f802306a2007400a821d043607649a94023846a005200ecfd3002a087410d9353046a164485f90a704be17c42f4866325b21044227843b21c243d4875817900da18f43f49241110a4b147fc832f21f900560ab8977003a008c00a83b1043e0dec10d83ad12521f7c3c9897f0d222c0caf5401592ee007401180150e8a086c821901b043e0b0c1628dd519c623d200ac977004e1cf400a40239246087410d834d053e1de402c821b01ea14d413188af0272005401186b91e69008e10d86bd1605005629a80150436008c821901b043e0b0c1628f3b210a1a4407e40b58d7e331a00ec1cf003a02d41c888bd072e0e5448189d912c1073e491853500b20e2c1c2948e82af055c00e4189873e1d7a0abc2bd043d048e2ac92248227223c3ee40c58b622632058c6fd012b1bd4005409390ba222c8b89498812345dc8b89411290a32ca047c4b30abe14ba030c3a311b101761188d9680b733dc02ac05109ed01062d3873480731bd4a388547113900ce1528047053d00c60a780630e8d00b603180c30225002e820802d006641fc018905f0016108c762841520d201d420f90750822024a016c03320fe00c482f800b08463b1420a906912ba421c208812300ea107c83a83c5005a4064023904100721ecc3da87b710d621dc3c3908f0d7a420c332930d1e7254e40a4875705164bfc91e81b1205a3f3c7f9821505c201a401f814f0d4a06243a5810b1a7d00e6019907f0062417c00584231d8a1054834802d2032410401c895d083e41d420880410a423fcc2fb902d0ca2337c14592a3249e0f3c9be4041806641fc018905f0016108c762841520d21044972402d8072414400584110062417c019907f082a41a4091841f20ea108c762802d03aa076c7f98fcf246a1e9c09593a300a900b600584110062417c019907f082a41a42118ec500ea1d5c79c9041006641fc018905f0016108c762841520d2257484384110c0a00b201cc03320fe00c482f800b08463b1420a906912ba421c03a841f20ea104430281df0eae410479c9437203200b69d3803905861eac81687cb0ca22cf49518f928017410402d802d1d8a00c482f803500ba21943b587831f2600cc83f886123a2359c22f9203001608ec3408f3920320514014c04d24f1002e020902d00b600b4762803120be00d402e88650ed61e0c7c98079006641fc43091d11ace388442f9241043a00a4302908309461ac4843862d00c241a421890751a2234a48458fcf0c3a023c09b8f3924e6002c2cd408f80ba21848e8803120be00cc83f86051a523f3c02d802d1d8a00d4432876b0f06) (ReplayFast.packedGroup 6 0xf5426087e918a21ef42cf84f1000a058c0aa8537038e0f7a2eec105020e30022d3d40f283a04ea287c7a1281d123e83085d920ad03160628c3c82471a7c39b863b091d031655c8c3f0a1e294406285a70746304c091831318620ecc974884510a21a6c8b887e52bb61eec3778b5f067e52f22d3c5910b36048e1c185af0722048a2cdc30b17c916465f88263189915fe1c8892e8a1f30f42878c3f14a215fc56894d50766270c54e457f8a1e30fc528857f09c70e14271457f8afe53545d4457f979a16bc27345338dd243ca287cbe504c630c2062cc3d0a1e0314263c5af086d031652884c7018a143c58985af05ba14cc5db8535855e0f1c1cf955c8a6726b42994519830a0e04422884722e245f428c91828a6706141c083970b9a4884422884722ee45c48be93e10a3332ccaf787250d8a18d4304867910a914463ee91771b8231ea287cb33098e29440628c570a1e2f5c1bd82af071e55b41cf8b8b2aba0c4c9fc450f98ae0e3c49740c58a1e144452880c517e20b6c8bb884507663132062c37d2c3e031460045118a1e294458f8b051b7e1f8c40683b3165d143e5288b3318ae301c2d8837b131914363418cad026656f2284c5ef189913ee18895a4898f30f452884c7162613ec56d85b129e6534c54e44fb873613ec15785b10a0b55742ac8a6289f716c45d484e78ab25362271c89711a5132e44b8846898f294458984cb098e2ab2265ca5109962c4a268cb13180e17bc63d44cf908a2cda265cb37108a45dc16d8be4898f4e6442283b315a1126e1d0828f0192428a245d431293912260e8836488fb1a8ca29447b8b5e11d622a922f02221a8c8c3446dab5a224a161c2c32035119e35191aa88bf0e441bc919d060645ba21bc4370b99113ea2791cd293d111e35192e8886f1ccc137442f871e0c0c8bc922e80b708dca17805a885b0e5c4948d25067e10aeac68790884f093464943cf8f22222c662946287971d0c82143c9ab1a21121e3c8450b9906160c283cb079216bca7790a8878b1c049a04215870e08520c2c18513350efe05482f1013e00aa167c5ad2989065e2d684908327064c1678197040d0b3e08c811500550b2e1d181fd040d046608c94dc830b10bc1658185077e0f1c1e483c5059e204c4eb8491091e040434d86a312de0e6c8f29446878b0efc27142cb830a0b2c1df849f0e8210bc4de84fb13c90b2e0c2849f078a0f3c2da83cb07920b2c4018543113610b21e7c3c52c3a05fc21543c5877e0f1424c89cc878b06141e283cf085e10dc1df8185085e27742cf85c1084e1d0c2ed4437877e0f2c1e383c9122616f440189d710261244247810102221a6c940896e885f061424f83cb079216d4165842b1006150c0bf889b2c3a10b6a458908879f0efc24f8957079e25220c2c3bf030a127c4d189af079f150c16543c581ca0efc1e2842d079e1704b0e84e702fe10ac23689e488570f2c1e485b5106210aa1e7c0e507960f2421785b5079d10be1df83c507960f2448985bd103a202c234442d877e0f2c1e48537084e0b2c263891285970f2c1e383c90b6a0b2a213c537077e58740bf842d084e23344d8850913c910b62da847a884f51041df896f08fa275a1dfd4e708be159429b8427085e0efc0b4842c885f117c2af898a884f117c2af898b08be14dc1e283cb09a2208c1df8427088e245a216c44711ed0efe23383be884f0f2c21343bf877e10bc22f85650abe14dc1e283cb085a231446488a702d21344415879b1952231c46888b10e82213a216c45f0aca157c29b83c507960f2424d89c911ce05a426888230912271a213c3c908590efe22f85650abe14dc24c83bf086e272447384270ffe20942274437877e117c2b2855f0a6e11d447684270ffe201c1e283c9086d11d622f8537091620a4227c44f08e9122e1e283c9101610da1dfc49908be15942af8537093e26cc47189b908ce0efc4e04467885e117c29b83c507960f24679814d0cea1b642334475885e117c2b28537078a0f2c26884cf02d21b640a688f6885f06144d58185085e539c482442f830a10bc23a445f88be06142658905093e268c1e484a5135622fc24589b511be089c4b144cb88be06142658499134d132e22f85bd07960f2440d8805030a0f141e4846901ba11d625288be88bf0f1424f847508be132c3a185048a130f141e488b88a0b41dc830943b24360fb48408049084a3b1a265c5bf09ce11d424f83c9138223ac4a484a5070a1d0c4609447136e26d44b244758e8616fc24f83c520ee41842ed943b08ea0fac3a689c90c463f44265908c885f0e5c217448b878a0f1c0d8855b091513ee2a7844689cf16843a085da891316e440d447b87960f1c23d418589320612138d17d0f26320c1389340811f16fc0474185830a2602241c0810b3910c620391f50bc2003c1f743b187de183a03fc07f23e506160c284a507960f2424485bd0afe1e6c8df88b6830b06141d88483094a10c42e0849f1182156c2a188a7119a53840cd92bb0966137e29684ad8c9a4a8a241c4a50862120ca7388cc88fb0f2c1e4847c890b168425643b1890a137c39e8485094a0ec226fc18508be127c1e283c7224244dc1f683eb001e4e6a245c0871d7e415c2459062890b121426f849f28b6141226fc48509be127c4dc83c913aa26d44b5855b0a860e8c47694df13b9)) (q (ReplayFast.packedGroup 6 0x211c3c988070986303413182b317b51d06397934f1819130e2d680dd08aa4d4426192308e670c2c66e431b84de539c286837b161e0ecc42388510f261f948df9165161a05848ef8b1126c629dc2b38d2d067e0d3418d8ae088db51342a5846c832f0fd40cb472fa7f61db48ef426f84de291c137872f0b6256f4080838f149229342aa837b022223a451b8343055e255450a473183ca27c2397c26f29ce2812388c647146d09be388826f0f3a303a388c26f29ce2c22137c50d29ce09bc1c4837b0e22173c423879303ee034c323872d961e098c57f426fa9ce1c442e788510fca09bc58b47118aaa2c2a387c55516491c2e20a906a8e03137ca9846eb86c6373207fc38907460acc16c8647005203fa373d3df05a9137e0cd85c309be4a7a030c2af00c11b5e148902e8d9f1b3c36b841514311b5e83284231d791b3e82a9059083a3aea35cc1ef13a11ab6024805303c502360468a4e8d4328e49178a588d3316c4adc46898cda1a1e067845c835b06b40d2802a8d0b305c36f8c108d07160c9ce46818af241da33cc54b0ab227ea096c6fb0df204b2334c44b087a015a18ec31d12590096aed88a1101a009232dc4b90dad194601084bb2859191e34991ae8c8315642a58ace8c7f0c7c46c463b80ea559231cc26314f918de1b193110ff5068e2e183a3041a082c0d181fc8c6327d4349873f0e5e0d8ca1e94908c5b074465d4027804e426a312c60711e610fa303c0090e7e10fa300c3290c06073c17b459b97120c3c5ea450995aa31fc56c443f887e126421f8a51001251cc30080fb09431cf479d443f987a14246098a51072210fc250831106262d141bd802525d22114428869b22e21f94aed83ad0dde0cfca5f443f887e1282284c0090a121a446098a510712166c8d782b30c0d166e2cd84a084cf0dec13342b3a3520b6431283890d2246bc02682af03da0e8c9cf88d915161b3c0e782b300d914266098a510a121804012860ba40e211a284cc13001229441c48693004a211c3c9850909420c2c8df8bfa8c0f0abc974869b073e509a284d5d5235d13ee0c6842b8f0e0032062c5af29a5002652880c5001210ac27d860717ae0c3c5c5834f0c5a1422303c0c52bee13ea284d237190113ee2158a510012315c1888bd70616301c157831317160314178834d12aa0934ab689d303fa2cca215c009018a2944303850919f210fc30584fb28b60d343188bb7163e10aca64460d873e5282305c313061e2eda27dcb4506222daa21fc4fb087d142606295f70c0e0024528850918260c4c305839114a218e457586370c1a12645be4639aada2c4a31bc9791965142652880090c16166c284460da37e26743cd8703112a4852284c50917e1182e31b8607987a2944305860d0c0d18c61888ba88c0f304c61e860704dd10fe5cd830b176d0026062863119f200245288c57087e18c431bd45b018918c6004863117ae2944640862d8c5a5322318c0c50c6218dc1c28743077518de3188009018a294462b945b087d18c606295f7001232042508c568c5b1e4c42383b318f511a64dd9272879719d472a400980120f2c234462781f617763008f3a88d300240628a510bba304c1be945b072224bc49b83af0cea1f743ef91770f2611a48f582af01a646bc58983572ab918767258bb68bbb00240628a510c3a4f0c3ee917722e2516c2ee940f165e4674582461fa33a313230ecbf100120314a2d85098a122c7a309c17103c900260048c3c8c23197c1df94f88c0f1f8c40683b3186100260048a5107220df41d791db0fc620341d98c6d092e318c2aa85ce80130024738860718791836afb80c48c0f181c528860b804a211c3c994c91751181e1c285af099617322c8d4a70b39091e12385e8845b17348e69228801303142c88009045a30f21e2c5b129a508b65f28a5104c62cbc1ca8105078a0b6a004c34b2bee0e740fd81b114a20edc1ac81991daa538c4a683371fca494412a8009024e4a1c37e878500223ca42f286cb2406036c11f903f045a402a2c8c59118a917762ee8b0502122cba1e2cd3f0f3e25048be83c488df009423788468c03037406d8bc68a2316c43b082da887f2ccc1c88511243903160628499087d1346083850e887f180456d8a51087e315c6748c72887f18046398607018a2944268839b087d181e3008c73018a29441ce843e8c03180455c446988d22bea302c5b92355180606284990c01180e38e92168c0300145288ce9185117f61888df52785044e0898dbe8bef1a7434f86dd0db617c6342886d0be106162fb87a680630614018402d830a00b22fdc1850f0100360c2800c8bf306143aa45f7830a1d1a2f8c185103d17a60c288368bbf061496e44c1830a177a254c1851041091e0c28752838f06143a54005818a12640e38005158603145288acd073610ec5688e2f1539071e0028ac3018a12645288aad159a071c540839d08762a741238ad0838f0e0c1c991cb15a100160e3800488d34f845e641c7838e126406243df973646745e6432787360e1415783272685071e61480c5038e29449a7879710160e6c3a1954f186236cc5d441c7985229449a78791102230c4ac18be4800b031424c8a51188e31340c2934f0f3622549a086d901ba375433b867b0f2a1e343cb880b0f2220448b889ad0b7211544a9812308d212a436388210e92) (q (ReplayFast.packedGroup 6 0x1316a73812f0b9e211c8be8793007610ac1d284fd15fe1d546928be90b6255ccafd94631906348c902867501a6118caec88030632131436381510fa61f1a387c70f0b9d1e6e0e8879a8eab173c42387931a4a2e3a387c349108a0e641db83591cb517a63e7845c80771d5401d842b0fd60e5491086a30b5e1734422873f2a5a17a4387403b8eaa10ac01d873f0b8a54b483b8579169e173c4238793108a45c48ce85e90d03349457c45e985be410a01dc42b0eaa54b42e78847100e1e4c42291710e7e0e1c27e85af0d0212fc2d28b4f23a61f443d6867508aa5274a3e803b12b62bfc1cb8cb30d32424c9b686c9018604340c0800c8247173c422881122e216bc0918397230632cc849936d0d3a1b240c085e88d03171434047eb8ab2155455247e38f261faa006c7bd00191d5625187e301fe10ac2d785cd108e1e4c40387ef0f5a1f443f4949d0cea52bc2d28755299207cc5cc47ef8b5e17344238793108a45c407f80fb233a1fac06e87ef060a3d6a3f7ca9b0ab207cc7ba856117951fae6928a2e8fd303748f747e38e7e10aa3e8cd25172d1f3e338837487cb16941f246478ab215542a58ac888fb0e5423e40058e420012170c3a505c10a3e1d0828e8c4b0e24323444d81fe1892114c44d045108ae037822a8f9b0abc4aa4489825e12223e5c38f13410f3629c83cc814304bc05047b587121a4c39a47a586f62392215c4fd0f4a1ed43e5838f139e0e3c2d88aa711ae1734ade8845108e21448bb87930fca08048b291eb0f76053c0318925006e036421547cb8f6a1e94a73896d14e91efe691946301c6036433b867b048d1ed65ed87a58f6a25b43d247b58f6a16bc2e6884522ee48bc60747b79a4a2eca3dad4e70b5e17344229171233a2c723d2c7a529ce1ed4ade811115691ed62238a7c8f5f0e343d74491872612423d8ca250f6228f202ad20500a908b655f8ac7045a2a5a3d9c0e514511ec62d7822c8f5f0c0c4af47ad9a4a2a4a2f4c7d10bd11eae2d68559086d1e96560826315451e6e09c82d68eab3494512445b94ce19fc51742b988b60ae2314c1371d7111268d09038846708cc314804905410a7e14a862883470a7c1528047016d03fe07f879b034651aa18dc2af0891068e07f879b07360abc0d1831b0491068e07f879b0346112c3d294e70736565450292552976096493987548f4b0c949a147a1872e1a62225c003089642723cdc1a329ce1e1e5028a370f0717bc526477994261a8c50e47678d4629320ffc10102fe07fa3b0c27f214d1cc62ac90ba8e5b0e140c546458df255ba142d25d1f9900d601a864484d70a1413590ce84ef0a1413b90b681f303e446a41a381fe068c47946af8cbe01b231bc29524fe0b42305c3990c05112612c844901560dd218dd4e70c15068e31b80ff06361a548e480f3055e0e6c0d1860a8c6f03fc18d839b055e12249a194e706920c94aca87550c171adca134325a5021e3c192860a80530abc1c280288c170e6c157838506ea1abc65d44898006542c225c6752a791126190825b0911110612c878e863703fc1c29493063510f60bc81ea86370c6ca73812886370c6c24b86bf01fe1cfc2088767070a1fbc31b8399076e1104927832d0656002c29885370ac2112c21e85cf0dd2211442491770f1a1cb457f8aa10c1602149dd8ebd1d76210476144418c6e112400b90090ec2110421a8047273e4dfcb0487788c6f18dc39847798ab21de2224c44b0892005a3bcc54b14fe144455547718966272a30ac61529b51cc639887788c6f156431b431b81fe0e142e28771025255d49f585c3073a129c34a8e1f06351e06067866a8ee31d9c07f83850ee2524c05e47718ece03fc2e287ef0262129c23c86bf0d6e1dc400b924f0d9e1e041848511207a3e0c81a848d16491e065fc879d16011dc63f787708ef32d443ce8ade8ee32d2c2888ae08ecf03fc1c2876707320eda3b6c4b30ee21db405b477180920114279476d80e201d4a34472d85b61cb231cc5590c711dae25c876a834b479ca1a833880cb0694032476b8df224c23b4c6b305491d9e1a480fe8ecb00042ce464194fe4f843204029a39200a41694763aa1a0b5a3b0d06d204a09b481b475f83723a923acc07900de0a923aac2af070a51bc8e44753a0923a9475c81c31d7d1d2e2c694688e930abc9aa80b9008e49b2266cb7320e6133482b474783de47ea3a0c9bb25951cc62d785c9108a2044ad98ae92b062b9a388c105021229f2385d20f0e163a8409b8f1a8e17483c09a81331d2d18de542851114e1188616b862105a1182e2d885cd108a45dca08454d8cbe55da261c70b210112460888698886f172c447884486cf15348e78ca8863718dc16b41978c16173207fc19701fe291a137c5ad08aa124207fc36704de0c6c2b0819706f603fc50283b3108a211c42891770f261f948b191652a5205fc0b0833f068a1cc207fc19706ce16b421b8a550b9a111c4288a370fca03fc20189f0886f16b421b4367832e293218dc19706f6293c52685ad089e527c52a8845108e0e248b8879323d6034c8ce8710832f0c6c1378c0f0b5a1734422884722ee20443c984c30e82305c38d85a50e8e15842598c0f03da170c2ce84532a6206ac080819706cd130e18d8c0f0b5a173442291771822130c3a3d3e11611130e18d8c0f08da305c2d685cd108a) (ReplayFast.packedGroup 6 0x90c1ad832b24dd0366074803b01b2092c2d785590b96211c3c98d2510921d6c4229171023a0e8c60982ad0dea20e434d94c716760d1cad4865909462eba156d51523c1092e06c80e903e6259c08e824b12a221148b886f51072002c34d833105f1092e12585a9007615642e588470f260c620f9c9670496163c0f6832681b303a401d85af01b215642e58845108e1e4c69281f301da2c220f9c61d163d036606c8951108e1e4c07682ad070a225c0f940d9807650ac06c43199a4a2ea206cc5af05ba0c642ac85cb108e1e4c6928afb01b22f5a18cc3850b5e340442288471c96225c58b40ed872e25ca074c0e9007603b42d785590b9621148b8952d06324a445ed4319aa5a187c5f840ed8b5e15642e588470f2634942d785590b9621148b8831927a203b218ccba90b8a304c39f8b4f0ae630dc0bb8cbe81d300ec07485590b5e172c422884722e21e4c69283df25222e3a074c03b01d216bc2ac85cb108a211c8b8838106a60e545ed879303ee034c8be83a1057a04bc1c283b7067e0d245f48be512b62f84a5295730e4a20e434e86dd0db64fc433a869f0bbe57643e48318870316bc2ac85cb108a45c4398947117ca1a8c61842158dea546a074c03b0b5e03a4680884522e22c4c076d29115fd03a61cb89730b9a27ac9108845108e18d48bb879322fa50440c081830de230fc4c787be807703a4076803b01fe2a644fb82150afe2afa01dc03b120e03a410a80ed157e0dec01d85af14f60e042e643c98fba0f3c17440ed92da085407680ff01d2295c5d894d518890e06422897d10a103b601d890701d200ec10a95ff01da25b458d42158b5e085407f80e91496534c5d14215884e03a401d8907073616bc2e688470f2621148b8917707020f24586955d19260adc10a8ba3118e309a1c0c5af2bfe211c8be884522e245dc1cd890707920b7427e8ba307f22c341cb955d2822503c8c18cb30552060434f869d090e200c61686c907021c943ea867d043212a4a2787bc879357fc1e48844884f03a455943f998e22ca44e28bc30a322cda1e4ce4b16190f1e56089f31c5e2b1a172d4c1142903a6a7380e8831f0d240c7412382721892074c0e9024629da116c4d115a503a609182e501d203fc2d885cd108e1e4c69289ed0a1a2a5a074c03b024608b4074836b8b623322074c0e9152908b62d88cc905ca048c1cb85b1007617344f58845108e21448be87e51c9608b41b58a9e85cb00ec09185b119922a541cd85b1055e55741e342518d52094210ac73f04b60852122c0e51401048eaff812301fe00ec423879322fa0f24122942b05c90f261fc803b01db03b41e443f9908a00ec1cd83f9077a0d6caae43f9908a45dc09180ff01f600ec1fc84270c8219e2213c39b108a55748b8917719260bbc4238793285603eca5d8259085604c426295930d7a28b21fcc39b2aba45dca08817f22e2324c1778cb30dde460c2ac80ff07f210442b085311e6240dc35e842920de1b0c82b43f9a97602f4098842a8637045c08d802a862f093496689548003000418d4245ab8e0d1418b41238076048c213824507f203a42d7831729a20d14ae343f98b8a1d1482983f90b5e53446dc95c687f30e7c94983f9049a559c54586450a9a1a9c0364245867e091407483178ab216bc2e588470f262474ae342458b8a0cfc3a282450ab216bc2e588510fca1eec59194c515e50916821839f025e0b7415e835104be09343e68a8b062e40bc08d87c702563454122906b0c6647cc3309080884f00ec21385b107923402213c1230ab200ec2d885cb01db21148b89177084e0d42074c71b073e0abc1c48625002a03b4074811b00561d1c03244cf86a2414c231d29307f1073635b82f8824700ec09181cd03e50ab66928af083e750ac58b41cd8246133c01d94bb055a16c41cd917722e25574ac68c9306b60ad415b833f04b2096c680884710921e4c3c68d25175a2ce439f9589042a15640bb8ba700ca07cc0b481cd0056034c7ef866917410ab62d8839b055e141206cd2b7070623ac2ac85b1166e2114423879322fa348c0fa934128c6036423181630db619dc9b687d709620ab43a883970fa9048e01d84e30ab213f44758383256e2e9449e8af102be115433d812289a70abc904909d0c420004300448ba45219fc072848a88d715542e342558b5e53a439b41f382d2247c0f9857d0af61e5c3ca880b104e11ac269867504a90f0e2d685c884ab1b64b00403b80762f7c01d94e7072a30942f786a30e6229ea01dc03b04aa03fc1e185110c7316bca698b8e8a231ec452244c5a69e2eb2215c5cf080b211c3c98d25144d0f0ea73825501fe0f0c29b85cf108a211c8b88793080a467434044058b6214442e6884708f61f8a1e1c129078618e483b90371f161adc1719070878714443c3425589460952172cb1724522bc212ad4e704aa14dc3f585af072a27ac91085cd0dde1a6c42282e50aaa156453c42e5a2ee503ca08817f0a62479c1e14255898a0954a7385cf108a45c48ce8b0e84ab0954262803b0b9e2114ae483930d3245dc91785b122e2546c16f91830d360b941e1924f206a30d420287fd0b9e211c3c988450706320cafd87d5029e1b143a842558b9e211c8be842b29ce0e6401d83490d8e2c5c91491b715e1094e19b833906d20c7c190825504a61e6a363c70f0855)))) (q (q (ReplayFast.packedGroup 6 0x1c3c21b8c2509a230d2387cc31187e075c6144705893a1712380c5c50d8618b42d7849d181a189e31387011825189ea708627181d10de29f84368d871b0c10a8ab90f5630c2361c5c5093a00ea2e2c6c30b8a18b4382839d070a4dba382c263181d1b0e36185c50c5a291c665821514a11c0629f94e925211b0e361839d13ea17143618ccb042a0022363c0dd01b62e8a361c62d173e1f0c607469fa9aa303a346d4d5156917162e28681842a113233ec3f72b4d19e62308ab88b8b17144f883950ece1cc22e2c5c50b5e098c33c467ba9b22eb233cc4e7174900ce1528033247919a69f596128c9301e4a6e43cb9a46518c06983ca8c8353645e5463f8a725362319d4d3176518c624e80e88be318242f8462d8c5a539c18c8be486a72ea429f83528c5b111ca738c31042b14fc10a4627820211f206ccc2d01b22af22fdd1710791173e2d790bb235625ec0e195e88b8b098c55a45ada2e2267a2bdc043251d1186a2c9549108910f62ab85ce81fb052c24e80fc88070934056943d296a0d6c20144058ac610f2201c34f07361da417b43ab9c86396a1bcc3590e9d0cce7e38fb703763a92158c05307dd094eac5910a82470de409183990e7e553a10fc1b10bf5048e091801506f1048e60a812317ce100c3ee888f1865048e24e812283270d8c1b4834d0665048e1bc838901be18c41bc8193002b005408d8123043a10120c9c25301be0de4349857b0b4a10a45bc87b506d20d8c15886d90b8a0eac0cc94e702323b540c9821f02f20cfc05282d503c64fc429b856d0d7e47d42308bf30b5a3152088c455022115ee129837901be189c34983890332462ca7381190b021ed4a72949106d20d8c2bd425386f2037c12986278b8a0eae1d58b208853169421443ab81be0eac1bc442d8722242a1bcc37913c6127460a8379036210b461546218ac612cc24b87008c3f0ff48f9461d822e1a322d4c359143d158618f816f28f1153ea2887ba8a0b153c6214379927e30545d585050ac22aec1bc894b023a54c461e437986a237f41bc83910b522c520d0c24d023a090c08c896712aa068415a802b014e052c026952a8ac330541bd8505049a55fc2b0811d048654c434d937723551586282957f093a09341c8837b0eee2bf44948b2a8a0b55fc28244758b7a11d2282cc1506f614145d5861d17cd14161c88505173a24a424e8bfc8a0b1584282845f093a31ba30ec391075a1f748b8947108be539c63c460ba52e4df40a546018a8e16b22b0c56115f917ee2a3850889f7059427d45df868a24a218bc39f062d1726929833c87570dec5f38b1529ce094c61e83ab16c117165f385ef186516ce0578e3688c30e442308c050dea1c54a3844618b5a2e24635830708c116b637a8715252115ee969825d0679094e1c4918b04a616043da42538742539c0cc834d0a9a094ca7292d2885b037c2bd8bab101210b458a45a992560eb22bdc57b17cd0f96015817907c915f622a83f88af726545d545618bde2f3a2a6c0ad069a09a20a9d1710faa32cc37881528a0b2c542828c328a23093417887cd069a144228cc0990055144608d811713a600aa282d457245d08661a18b60842f085c10c87d489c71c44554810714e90446351811089a7157ca3444d199ea51c20ebc1d724510fe62d994c285db560c3e282ec839316cc22a8ca28223044440a40df9576037c1fc81c888d3112c157839b070a134c3058469284e2564354862c87f31d0c47941c981be2aec25280fb0e860fe454c81c913ed0fe606f83f91575054607d815087f31d0c1fc41518e863cea087c349246d037e55d80df021e2abc0a88ab285c3167c27a415182a212941c889f105c226720a8c391055e559c4aa869b0202514c55a410f95662aec06f815128e62b1c55183950706237456084550b721a8c08743c7870624520a8c15115420e44aac89f085d3539c21f40df9576037c55f83911532129449789f681bf037c54b84a509a20f1a116d5952c25037e54a84d1072212942719471087e037c18889f081bf0e4417487df22fa48a44fe80df29ce2a0c11689fc89c7226c451917d0fca48a4174831113f9134639e83f9894a0fe2213c427080d13160ab91d282a3129455d410fa33a226c3c9917d100607d4a27881502a2043c2fd44a99b5e52521fcc3f928c110ae00591a720e61c1483e44298712524439a442791de0ff2202c2af073e18fa1ffd5e10ba626fa1fec64923ce0be21fcc0dd01ca27b21efc14f0bf50f3e0bf808e87030ff41ff824686a71bd412a40e992da03641c0835301d254b460640e992a2211442391710f2645f4616929110720e0c34d8c0d03ee30b45ef80d328c619d48e48ba3299203a4525438186a603644a8884522ee16dc58643538076036461441cb810a072a144c28928d90c9eab38b6286331bd401240d992da0362156d5671429092e6928a2881b300ec06c824b087e16bc2a085cb108a45c442387930632291a125c0d9049616bc2a082ad06a616bc2a0832686a710142e543278b8e21148b888470f260c62156c2ad073a0e141de83b713ea092c0f68327064a1af401443278b5e15042e3884522e20c9c237929117d10c9e9488a36849700ec12542ad80760ab412543198ff20d4ca3842ad81da0e644fa8a0508de2c5a125ca510c0e11343134095865e0252074c967102e) (ReplayFast.packedGroup 6 0x7d206bc54b0b6206c408a80d682b700940ad80250a962c42031c0250a6e12740318b090b62172c423879303372e7c073cd251819018e24e819b0a6e16c42e588470f2653341c7909300c621140d8837b13b607d40fb80e7029e00dc1dc80c301ae24f45d18ba5038e11543c283f91249066e29b802502b72bc42d783910c72045485d830d00621a6ca638ae081c705ec0f7815a80af015ca1086ce81471edc622402581c6028c1678025199603ec52886070bb900961dd80a301c610fc2e1819b25760b3c134826f0dde16bc2e68025108e1e4ca6982be84df0b3c1dd80a301c610fc134929b0b86066c95d86ef0ac612cc29683f50b5e538408094df044e0e2c1e687391136227c8be875d0e4a116c24a86a304de28f2134c3bb0146038c134843e859f0b3c071839d0146332c30391d700110b3e1dd80e30146188421f42698b86066c95d8563096614b40f6871b0b4a149ca98856109be01ec06783e4831f1e4c42394588147028c071818f04d203545d18a27285611bc5d64269831e0c645cf418f81c6028c2d594d3031e0354a15853f059d063e2d580a301c605c6a698a4b148e03940cb40a3814605c4afa85ab0b9a211c8be8793108a45c407183bb01aa2eb41c194631a46320c39193c10cea034c0b086d903320d2c0c7864903c24e0c63441718b56173442291710146267c5cf40a381460eec07182692bea168c2d580d514aa14fcafd819923161b642b082cb0b1605c427d426981c6079618c8a4682df0b2c0b781e4822b0e3423e40e3893a0eec2a481151012038c1aa411587760deca718119033216bc08a83910ac205e401580a504d2078c19f853711d115261dd85ab1012538c08c81990a9a038c08a856102f200ac052826903c60cfc29b856d0b8e211442491710eb61bd4a3887172386196486540e3a9c604640cc834b022a1584071826888fb0c0c52f43cd94de291423e8a6a859f289c5268a4b059e29521ddc3bb0c82332c3808549079a18fa380c6410336332c1dd85490c7e16bc1c8857f004a577c37783130d862d0a051c5af014519061dd85490b5e1c0463b853f0c811c06a6a8ba68c7f2ed4a6a8c4a8a930eec1ef8a4e879b15fc5cc826317950eee1ef85490b5e03541d187010c7e06642f686ef0e0a0f341dd8008879b16bc29c94d9079a2e92382ca51079a2932380cccb0de3291c34fc69f173d18fe21f8a470c7e2e7a1ddc607070e0eea2a4c0d507be06641c885af0a9215fc01295df0dde0c4c3618b388a930e442d78a2705ca15245248db5142a0c34aef42e5872216bc48e890114be0cfc377830d05c91b0e1a694c08bdb0d2c68743df901203521aad4e329ce04046238bf108fa31321a9c3710ce5080e8bb8203042e0f7a15fcbbb14524d3c5d84165871e34942f6892882a7172c94a94cd21262114423806322e21e4caf582bf133e054a06bc50d071e0dfc2d885cb299a42ec8498845108e018c3c9835501ae0d4c0b246398b5e0e4452f41678b62059a318c0dd01b62bda03ec73f26b501de03b807c8ba71964389424b8496295a1e9c5b10b9621141cb837b07a623a22e7c3671659146e1c885ce87ff57841ff85d30ee6146a13bc63104ee4c82318d0f70ec23b9a135d31f04d6563c87b462d836a1d7a15bc2b705f517161bf81f48afb348caf58a3489c7138c4f44519a2ee171227dc3e909f111b66588eae87870f7c1004393814a14620c3c26315f105b61c185b11282424c2e591cf07bd059e4a090930b96211c3c9838308da0d541ef40e787261e92071c0a5005500c6018862d2bee059a018cbdb01aa2bfc1c7862d057a0f0c097895b02ce06c41bd80e30a7e5164a669093108a211c0c3879303ee07d40618037006200b43b7877f01ce15f40b640e397b60f0c0b3837b01aa2bfc1c7812f0b62256c0d884fb093a2f7c5f085cd08aa2114423881b2b7a27ac8bb87930d920434085916303ee0554071800c89f70dec1c785b10a96527c0b294cd2126211c086810b0f2613ec0fb462d971e0f0c06a8aff0b6212746648bde878728dc06a83c315fd05ae6f8940e82cb0e3c2d88845108e45dc3c99163040645948f5816b02ca00b2313c91b08990f7e03183df03e917b63c88709278d1716422945881af0dfcaf580d709f707d401b84fa89a357d407443c38f3a2f820b3caa101aa2bfc0b393d117c9059e55080d515fe0f0c07495f517d22cdc4238793108a45dc2ac85b112b613f41cb87312b965044a0786f1030606045f0810b090e4db41b38c830962059c2fc43c39542035457f89e717b50e06a74948a86a7121c1fc40d58c5a0d4c06a8bdb2bee0d4c31680d507022f6ca968be919962f9429f8be1171e0b3c24e8bde86db0d2c0cc9493278215341ac836c87030d4c31680d517b657dc316835301aa2f6c6658be5146e2e3ca648793108e14fc1e18be081ff0e14aa140d586a603543188aa081ab0d4c2688a3712b62a8407485af2bea2fa41c1836717c603fc5f2854112a2057c4228847109619d48b8879322fa20046918c832682034c01b80d502c2058c36c86090db620e424b8c690cca2f845ee83d50702569a07fc353146e03fc31c44d186a618b45ed44538bda533a21bc4530b8648321a9c5c50d8618b41a9849d2bee30342d7862686a71b0c38087052a5a332c21b8ba50d460d4a21bc3950b5e)) (q (ReplayFast.packedGroup 6 0x7f206ac2af073e180c0e78001855e0e7c30191c104b600040e882d2802b003400a844c8063035401d8031034607cc1038187074a16bc502826303fe0854226800504221cbc0cd81c729922bc20e3c793108e071a0cdd4d3033508462d785cf14ed081e0f981a3030e07fcafa8b16830f068c1ca8a0504c61a0458e892f030d07fe0748a7683e71a0400641c7887a2c920d1c5b1034607cc0e381ff089a1e74a698b9683ff1e740768aa8838f07cc0ff844d038d07fe0f9851905b507ce3c18030838f0b6c8bb8845001a17bc59b8ab48347189c006419b801a29ca0cbd5210eb2068a0cac3592bcd056e8fa941f00f6081a01dc49d02b60e5c00a803b01d219e20adc01501d229dc0cb819502b5065e0cb80e9002a29da0cbc015007603a40ad8aaf15662ae40cb8a951a4a16b43c841979352260a0adc01501d2056a0cad42b002a03a40f98abd15662ad42458a9482b7035453b401589460052016c1970059005600695f7032a056c00a800d1012066c2d78534802b003400a815b801a57dc0ad419b9632131c593415b832a0f7c24e819b02b600c423d8c1a83372c6459284471601065600695f7001a065400a800d101216bc23588451c962c242638b16832f121c086810b103617e428386c90961065600683df2bee16bc2aa85cb108a00c41318395161e303c16f95de830b1a4c214417b8b76243a0b6c1b109a1059e3238aca80fb0e1c03e406183da01820a9c03117cd015e15e805681d306c407441158b7a0f72073c3892ae100960f78650803b1c7400e400d80ae00940bd80e7001a2eb457885b1144e53449a7400d80ae00345d140e78946015c012800d02f604540d880e702ce2e82073c05702f62eb2062c5cd108e1e4c8be80e6801b065400680c5093a054c02b8197030a15b41f185b10b9a168c422884722ee1e4c8be80e702d9065e062849d00ae125c5154195818a009402b849715e906163ce8bbe818b12740a985a3004a015c062800d001212cc2b18af10b5e15542e58845108e45dc1e3816c818b009402b80c515e105b651a93e117a10036afa800c818b23fc1084057818a16c4a6980c502da015c1b58a4a80af125c02b416d8946015a073c3cb078d015e02b80e7018a16c4a698a4881cf031407381b102cf15540b340e7818a16c4a69805714aa03142d894d300ae003401295f50aaa05b202bc0c5001a015c1a780ad01cd015e0c288eb00ae127460c418580ae0034611818516b5015e0a98057018a16c42aa85cb108e1e4caf58b030d7a0b0c82141858e7e50ac82183010061039e2d885cd108e1e4c2e295eb02c2034c0f081ff0295016e1fb87ec80af4a5ca148ccf046e08e49be805b00ae003c2f08e64818b009407380c51409054e0a98ba702f606140a985b110d22eb20c2c02515e2054e0c28153004a06541e28153030a293a0caca0f29aa2cb20c2c54b19fe06140a9802506fe28142d8844f14a906160a98cff001a57d4012816d940a05b4525416b82d642841638cea82d742cc33790ee82a7054c251854b0aaa30720a9c00d030a0d3c1cc816b033e062c1ac83370dde27bc0a94167872e059a0a9c185001a05ec0b58025069e2c5c588838302a616bc0cf83990316100c4458359006245c419b839528650616012817b001a0e640b5819f069616cca49837706b20cdc37789ef15c22c5c5888b0b02a61b7c448875b0ba505b62d8891882d700940bd81b106fe05ac0c28b111876261c1cb816c82d72c4c2d8816a830b16ac1c085ab089e2c5a0bdc9e3001905c60cf918c82d730fc2278c3682cb199c352845710f500fe01f8213030a025a0a9d44f162d03861ab954680c7158c8d6400d804a03840318153001a04043d04063893a018c070800d0202291c3ce816b1765018e0708025093a018a0aac1e903c215b40bd40e181c2055400640e181c200940b2800d02022814188888882cb003407381558b620404add40e7893a039a070c02515e1035e0ca8560814702b4a7c400d81ae009400680e10b5e018c2e688470f26092c3ce80a281c3009400680d701c216c42868171144d03862d78a050c62065a06bc025001a035c2d78063148e1e7431940d7804a00341bd80d701c2143451340e1830e0e4457792212bae1a6ca638adc81af003406b850d149a035c006842f0a1a0e3c51b8461087e125c0cf8a490aaa0b9206bc57f004a0034502406395e62c74a6a8a06801b059406b85af00c612fc070800d173d038606b849d0b5e3114a6887b6801b0dfc1cb85cd0d3227ac9108845108e0434085848722ee085c3c994ef282257ac364850702aa03840064165893a009406b815395e62c6c6928793108e0ecc58e40d782a6127401280d702ca00c42488995174905960188ba308be30920adcbf70bde316a0a9c4a3093a039c0d88153174215541e9415382a615540b28c1882a70dec1c785b102a5039e01280e6822b2bc458688eb162d039e2d785cd108e1e4c5788d251619035e578803108be2c3a031c06301ae2ed424e80e70f26211c1d98c4a81af152c03180d70b62172c4238793093a066a06bc0251611018e031815b01ae045401885ef174904565d3854b07a5035e06b8115038e00c42178c2e838f0dec1c78555183a36d45ae8343191d04561bd838f0b62297c4ed90930b960c3419f817f108e2d743c980ad24ee) (q (ReplayFast.packedGroup 6 0x113c1b8819b067e03b4002837b0afe0e0416d87dd0e66054c126839f032649540c742db87220014076917722e251c421f94e7031e55b416d815283270e7c12681992af654840c98321023e528430881ce889f0d140cd444dab7e4ab212ec35925c5026604c80ad04b90f4e20f87e7106a0f4a223d06d0a02419210cc1b12aa9001600282188247001409140df800a037a220c0050b3510f6002958a885300146e14411800a290a201c00517390fe60028b0687cb001460443e3800a31d21efc00514b90f760028c6e87ab001453443d3800a15721e7c00515ad0f360028c528797001463c43c5800a31521e1c00519010eee0028b208773001456243b3800a31621d5c00518910e360028996870300145d54379800a30aa1b8c00515750dae0028c3886cf001461e4355800a31021a7c00515b10c9e0028bd88647001457e4319800a2f3a18ac00517910c060028bb885cb00145e942df800a24d2167c005151d0b360028b60858b00145aa42c3800a2d1a160c00515d90afe0028b6c855b00145c6428f800a2e12137c00516fd09a60028a2084c7001463e425b800a2e0212ac00517f9094e0028c04845f00146014211800a2fca100c005166107de0028c328287001459a40c9800a317a033c005184101761cb85bd04e2226c3cf8cb304021bbc1e7402f8a8e44da010d5670d6200141cf805d213a0abcab380d5039e180c1c28a8b04221f3412682d5045e00bc00c8021023e019c1a6829501be05cc1298143093e1d140644143800a037c3448143065e1adc0fb42538f9a00bc08f956700ba019c16a82950d6a501c90286cf034d050e1908379028606bc374865a82870c841bc9275275a06ba033c7cd2ace017406a81cf073e0c8401780190042047c35a824d00ce191494482a5035e075442d402faace1ad402e82d5045e559c06a81cf06421f34126802f25120a940a38142834f55b4585402f80ba0b54117839f213a0abcab380d5039e180c54587cd049a0d3414a82dd0d6e094c08e81a706f20a3c37c84a7263a3cec8359043205e3b1c208863d005d094e35b82530236128c9999205210a3cec821902f1d8e0c74240906084a7001406f8143249605cc0fbcfd11fea06cc7634143834e468a06ac68f2af103267638fd1038241da02ed56700ba0b343e680c9049a0354aa9952a81ab0174166838506ee1f340698101049a04740a1829d067e1e640fb879122ee503c584405d8f9a0324ab382af073e0354169805d009a073c07b83230635035633a868f0006035210ac9bb2a71084e0e7837105f5084638e871f00d9081e81886291e5507fe1ab938483eb24e416282c71e7905960e4819a818f16d41c883c911d645dc8b89411281e32cc8c186f70a0e206c063848702c9007e18a801f001507260fa84a5000a0e440d88c3d132e310437a85b528e2024c44d889f11421e4c3ae87a303fe2c54404849d02a630cc61586a30392128c61041ff87060e441e18d3e83eb0014252812283e700142828c5283cb11e49f641c7a5b64d2c29841a3800a37b20cec0050dd2094a0cdc0051829057e0af80051bb9063e0028b14830f00145768927170105be0028bb9280229720b6c005043230520b1c2c10755057e0028a5d14660c0c52140ed800a294a074cb5d0dbe2d8a06cd0390e1a40fa062c00521f5016e2dc846680af0e7c12c9253033900ee36986a90df900c61269522805b0c145d84015800a041c0828c02801b313c002c03b0b5e00b402d84e7018a00541d2800d01da00142d7805b06ce03a4016838300ae00c45d3872f1742155c21e815f108e57ec33a87930db207d46918ba502c2034c3ce8c6915e20fa406c40ed8b5e031402d836701d200b41c180570a822544a6c815f108e212c5d386750f2645f44008ba503ea348c9a0816101a61b64634849707aa19f45d0405b805a015c006868d152900b606283830e4216bc02b8015074a003401882dd13e2289c0748367149e016c002872f1492155c2e5815f108a211c33a879322fa15f42e2934101a600dc0b081630db231a401683e9140a03660c3953080b716bc062800d13e20d9c52780e900ae289c1c18721006213f42a0895102be211c33a879322fa29342be85c5198a4d0406981610db2125c6348a49084e333c02d40c58b5e015c00a800d018a03640b685590cf50366a698a94818b005400689f102da295202bc015001a11342d5805702de068c29b85390a7a27c455b8ab108de03145594057802a00c4a15844d001a2af406c80ed0d2a2c5c015ccbb0055005602b818f002a131c34f418f80ae131c15e844d00ae063c23783830335063e22680570706003401889f1148e150428d891d0d360d041564057801a015c00a818f12da015c378418f955e15fc54a4057801a00c4226805706322abc60b80ed05662c2202bc44d001a03a418c8aae802b00344f8896d148d003600695f700ae00540c781c708de0e0c263819b92ea303c29f86f502be13942fb8254831f003401881c7031e305c1bd92e92bae1a6c1898326831f00540c78031001a1894069819b0029071e0f28014834711342a0816e8337243423040c58b460f8c062402da2e245dc1cb940f2822460c6598217005905be018844d070a132c52040eb8c2605ba015c1ed073e0abc1c291c906ea03cc075831f03fa1104015418780ca) (ReplayFast.packedGroup 6 0x56e1ff805c818f0f5c02e40c3835a0cfcafb82c301b6524c1c381ad06aa0b3406187db073204bc15e822303ea125c02e80c71996181c0fb815b0d7e0fdc11e40c386aa06b413a827d0732030c063c37f031e0e5ca648dd502c61e42061c12f057a538c2bd86bf1ead019e2ad805d80ba030c605405d80ce1264033805d1362060c0c08c611a4a031a0c0c06700ba060c6918181116a10e2063c8b5178101760338cfd00ce01742528a4880bb060c61180c704762c2c0338c1b020e34fc37a805c8307019c0c181a713622c2a0d3c0670f2245dc2528a4927c2306a0c1c1a7048e308c58581830f2245dc03385b700bb017460f42478306308c95b8c1c834f019c3a180670932129445a843928c1060e03380c70227126406f40c7ab221d0c03340c3848e069c0c08391018e030c5158a610b7217ec39c40c3834e030c1388bbe8187031c1c880670b721ce4061889a818f031c0898183034e46641c88067125e2efc57a91cb09322ef2063c1130dde091c0d381810722019c1d28a2b14c228242dc842f14760f24063917722e210fca0794110e7616fc080848702fe1a6c8d9881b23ce567a089c181022629840c081a71456117c1d68a3a8227091c0d38271177e044c5c983ad8746019c2e08181074a082c37a81ab087d09c62fe82478306069c8cc818107220e945328bc106220ebc3ee917722e251c421f8c651cda539c59341a78306069c61140c38f26126406141a7834e0df4123839116b60c4c13883ae834f0df4123806704e21eec399918f17ba516c0d3427183020e4403383a50fba1f7c8b8917d28e24d0421f827128bd091e0c08a488407120421f41838302019c0c1820301f610e42504203a8e6019a0c1c49900cd06062528066819316f41cb917722e2504439c948b02fe1bbc047843e818704bc8df91eb019210e4a3991bf025e030c3ef87e5114631848be818110ba3172061cc6106f64f0c39983130185060663080c907220e941389471087d030e5b8802117ed00de1be8391075a1f748b891830b7a45dc6d687cb0fbe45f43c9919f1906518c9a08d230c121b6c01b854f0406060c0c080c30de6199412344c78d8e5502122c631048a282a258c0dd01b62f120e0c1c101bd12a62f3862d013912562c685da89230b341a0819a850f0a1c1b8443988721dd2245c50120cd12062da86f5068a070a0bdc45502f50ade22e866d056d11661f78f1d07d908ee11d8c83184503d68c4862301ea136c22c83ee88db048c0378745099d00c61cf803084a3048c3a24027804e0592109c251042509fe0d88f851f163e1c7c681d904fe3df2233c56503c5102e1bd819a87fb116c1c043f9858239b412d420182523e0c00ac01507f2042410043d586460c141fc4329825e03ec1948f2a85eb07fc17a41a383360c441c0416f834605ba1dac0fb1e520ca606e83d5062903be1268349073e02fc0c5835b01dd0c961fe840a863f47c48f941b39fd606cc7e2426182ee1364a1f42438bca3d1a10ec45325a501be2528027804e047403786ef031e32cc44d917d093a53cc0fa402780de0e6c013951d12ce0cc434b41f5870248a41bc41ad859a0d1c1b8411d82460d52037c4a502460d5408e806f28d6087208ec2af043903be35b82f680df03bc1da811d00de0e7c35b82f70652128c040411d81de0e7c08e81ad043a07d4aa7421d893a11b208ec349073e0cac17a878f05f20d6c30594470d6640241664027823a4d2410e832b06b6090c35b94468047009c9a98261004508761cf811d26920cac34b4139863e04e2102c453255907d610e8324835b096408d846681df02fc3a1848124de0d6ca228101073e0d6419b817f102e0e1c9a182810c3a0d540c78381040a1e7c3d1917d11424d04a3192291966522c381843d0cea0de41b394a303ea03bc0d644818d6e02fa0fac1f51ea111f6237819120264d1c806447b873e51da237c2ad058623ac137446d870223ac1bc446b9c760ab2233c39f0b91116e22d8dd90335116e09782da87ab036c07283d488730af406d93e687630ec421ac60f00a645fa208cf692262119488743df81ca28c21e9c65d0d5d0ede99685da86df0e441ca821086d71d1421e91568667054c185819a850f05a41b54027804e42fa13fc4c907a509ce8df8378833b1d140ce426988520f7c208830704d1099613990c504ca42ba139c27f04e6425213dc43925c908f611e8ecd050e42ba11ec27d04f63be211bc4ff0a024012115cfef03663f220f7c5130819070619981ef036607047f641ef9d7e06dc75541c59296037a0e1c391095106fe21a840a81e745ec37340ab88ca3dd204ec5e71d5606fc7db409b813611b40e281c31d45026e7568ffb03823ee2037c06f06ba062a037c45b00dd01e66958c910366354a037c0030cea0edc1b7835d00de112c84e82d30456520c055807900f6427407980030cea0dbc1ae82d303de165c16e950f27e208f40b9826d191a17fc2748d2f1a8a322c04e809a80df4714007807900de578c11b8d572a162852136cd5704da003c05543b786960eda230c743288d0ede1cd835d076d116e08d8145000d09b66ab93892a3232bc64c826d19390f3e36f8326812314ec1e7400585b6048c1aa844f05b6202419f8005031e1444126809107920e0222bc7450dd210f4846444f85b6113c24e80de85b7))))) (q (q (q (ReplayFast.packedGroup 6 0x89c0cc818129c6048408f81e10ada077403095f7285609c421e86e904860b34827823904ea405a030c16f08ae1a4c1b2806083bb07842b6918b0b1606040cc81dd069642440b784570596189402682d883c3060409794e3023e04848c585810b16066411383a30ae205e406b82cb03c20cfc1a5824683c304bc0f08ecb0086012427c825d02de50ac10e827084bb097416c821d066d0b9e1739059074a4192173c3c907f6415211ecc1106262d72102c47108b90276195809c829b003c1f8410d821a05320e5c5470395058e0b1812683b306c405e80871d19074e0ff91e0821b105c4ef915481eb0d2c00fc11503b2106c07a801f0932109200fc41b01ea012410280b900ea04540e981df087e043400f4205894a045207ac115094a07640ef811508360f4411e80f505ce08121e8c59f26b2162c25985db25ca1afc08542e7890a51cc2c6953715ba32941228f28840b08f407a81df03b21ba41028b10847b04540e992fb047a0f4424f8e4684ff1a0ca33420585ce13320e4d07309163fc2085c1c920ca41b41bf905881eb081420d80f503a6077c08592e525ee007a102c41b01ea4b9408a81d303be042c102801f03920124086c49904860fba085c0f5083e045207ac0f5083607ec08a81d303be076419f84fd08421264252821528ce469435f842504fe042c5b38c4514b2070406e8f328217041c085810d142e22ec0e08fc920da3fbc9819058884b012422c441d87ae00a483140f5883607ec07a8147234907260e483ad07ee41520e4d0630716415a07ac41b083a4b9407a841b03a6077c19f84250dde090c9a581c9087e08140e08418884b04540e981df003e107e252843e883b106c08a81d303be126425282150842519c35f86bd083a14c40058075212e187c22482d51721107619f841c81eb106c0fd811503a6077c0ec833f025e107c8d280f50847519c210c5830d0650d443840f58b7e121424c84fd071e1afc040848901ea103c13f8107133a31c44e28036883f04bc21f841b067e077c0e992e5003e1076377854e8837127c08a44198a9e285a12bc04907da167c12b431b8b0a1252068c31b01a103d62df80f528d1105e28084ff200d105686f90e506fe43b2209d0dd075a436a1fccbef14b60c245b443d183a6045411e85c104160e8c9f592fa847b051c97d4115867e0d2c08a80af047a539c123c43f0816070e0e1819a847b0cfc1a58115015e0b3420580ed0336063c189838f048e0ea2102c4471fdd071e0e1843e822b1054a7381c705820d2c15f83c701da102c0ef825b07f2469408381151f15071e1a583c701da1054a7381d303be07640e091a5038e0f440f9c7dd22ee08f40c741c7877600340838f8b1f1a07cc20982050c2e071c3b8441586960f1c21f81df07ae105415f81c10dea41b497b800a882b102c19f81c38b6a1bd40e143c78696074c0ef833f082a0afc0e48123055a0afca7383c705811056091834b03be076420a87450382048c22b9081040b081420943c78a9e1eec22b86ef0fbe12cc1e3441586960592209c4f709664c4c66d43ff8e8a03e21e3c683078d0176210805c87f7108c02e43f7883e0172044c08900b90f661ec805c87c3151402e43d78a8601721e4c41d00b90ede20d805c875b106402e43a5882e01721c5c41500b90dfe209805c863b0fec02e42eb884a01720e0c65900b906f60e081bc855746fc0cd416f825e05ba079d3ed01e509b612f826c850306c4231427780de11a2138c39f0bd9092630c82b081eb167c2df808f096645fc32684f323e6003c07a42378aa201720f5c607087e52bc00441c1846e4004285914c803f007c43a414da28644cc7ff85310a0610fc0a68008837b3ff48978503227506ee2f4859c837316fc1db4087810e01720dbc0db01ba2e520dac3112ba106be0d78b3f06222d920d7c30f06262ec2077c071245606ba04ec1eb0ea6037a04dc09b01de02720a0c1e30381026e04d89a5036e06ec753410987c20172077c1b5037a06e4754402b80ba130c830402987ee0172000c27100020e2c077810902a60e5c0c780290d2a00aa014d42b06aa55440978379114a19d401486b723c104261ca800081df0004138839502a6042407782cc8213097c18e400183ee09c40008355070e1cfcaa182cd2bea0de406e81b102820e045a7942b050e054c9a881090612459a0a0d40b299100060a083810002054c1c18249031e07b40d881f70b720424351894f06f21a5465d82771136227c3c9875d19060a1c24b805d130a124c21b8366828300040a994c9060a0aac3c887c105d607da000c14104e209240c781f70b720abc1c281ed112e226c39d869b288a047c0004141870253243cb877d01b60a040a082cc85030e04a64879122e209c40fb85b90e761ce434d86ef05010c761c080db036204bc166830f27ad09260fb8271036237043cf87a30f262284124827da9920e02124c24906f24d449a78287169e0d52124d5f506aa348c069824904ef46740a94271825e102c0cd823b031e0b6cac081f6848f1f748bb823d9cda07da11dc19b1296539c1b341a9874647c418f8427254606a2111c6f514a106b6354865d0ca5069e0b385790dd205dc21e82871fb9068639e83c08327017418e920504ed022e045805c83070684a20880908d906061a6819282c707b42ce80cf041d) (ReplayFast.packedGroup 6 0x66c11e8061022603a408182af0b8201ac24f81a901d606ac26940eb825e021421f812f00c202f4075410380d60c3c1898b9e81ef51cc60b406b81ee040c090806b16dd048608180f7062204840358b48824303dc081947306f60184548812f29ce080a081c0f701d205bc14782ad055e061207bc061150e04bc174847f16b103c624c81ae81d3018409780e901e20dec10180f1062610a40978b9128e60c2c5ab806101d203dc95b812081e304bc07882e881ef06aca9885c10742167c2af9469011e12cc03d864d0df2074465d816281e310a40978b9128e603dc5b78b4d01e204dc9638d2281e310a42e083a1041a10a40978b9128e603dc5b7810101e22d9406e934f0f2e1df409d40f7885204bc5c8806101d251cc2e083a1061202145fa80f117da03749a787970f2a1df43c680f7087e04ec080820f02fe072a07bd531020204ea078c499085103ae1f0835105023ba42ec8eec81d356bc54483091545039e21980c18d6a0be2054c237015102e675d837f1df902a60638ef0813f0fdc75d4093a4120d5c8f0407d866a0abc17a406980d23e9c7d5838b1f5d01a60348fa507ee3eb2034c37f075a3ea2032cf031e120eb477e405980b2019402e83b705d63e948ff8fa880cb3e9c1fd83a51f5e47fc7d54059a7aa21642f091f300b23ebc1e48faa80b30edc1758fac809b01347b78f6b06fe3d8a026c04d1ec20e2c7b4404d875a0fdc7af40418082013401f8153297600fcafb8381061e0b32026c061031d0106182803f2bee0e0201fc333007e04bc16d801d01ae01948c2834d049a484402683290d220164034835b056a4cf402083bf080a0bf2034c6b70c1901661e0805906b61b8437181cf0c1900fe0cd803f003a461417884570346013615787cd07121a4c10d401d803a15bc0978567009a10fc20582db0385013600e856f2bee03ac00e856f2bee0e04187801d0ade36d4166401d80d2158c026801d2bee01841a5893f087a01f4713838080fb0c9c182830f07ca01f40a194bb055901a600e834b00d2002c097801d017e1bd43034069809a00742b8812f2bee524c1c3960b00d2090c10e934b047211f404981db03aa4bd432786fd096a499c12c8c8d07d202e2049c23900ae4a6442c8477145a0b0a034c01d29260d6c1ac80bf00d209345ff860d03aa1da2034c01d009a1bbcafb806107aa4f8c0a9404d803a48dc1a5801c80770a4401d403d8196081201dc2970fe5007601e85650ad6007401d834d009a0a941538cd327be015e1738056809b00f401d801d00c2013409785d90252558a026c65f069a093414e804d047e1ad4ab3404d825e0134034403d807a04bc00e803b05b60d3404940979f120f247c6409384623ae410381351f0a216482283a507f6411c219904a80af3aec760838b1d7900f600e803b025e057c09782db069a0934a7c8207053a197caa2401d80ca15942b5801d007600f402b80891d85015e097843f047a2d64035809316c500f602b803d00d72d641889473167100f602b8313061e51cc5cf401d825e0074134816f055e01ac374803d01cd01ae00e812f04d205bc15786d90a6e158c270806b025e10fc16d816f16f21bd4441835480d71d1401ec3890e52524200ec12f0ad600ec01e8b91073e0072034d5950261007609794e50dd24ab439e801d0e56126436084c703f1007639e85a10e3604bc0d091d3091203ec0ab81310d9a007419085d1019a06ea01ec56b28e61ba201dc0690ad600ec030812f007a1ba402b806b234a3e42035c12f02663cdc24c821480af03a41898684807b01a401d812f007a51cc5c8403d80d2168438d85650ad600ec0ef81d500c204bc01e95372a16469402b839f0172174424c801100260adc2ce94a7097a1b5419b403d825e00f2034c03b00cb066c01fc313059900f61c4839f0e9100ee097803b007a0b6c01f403d825e158c16d8069025e0b6c27e825f03be07540ed81b11fce3f040a78065012e1bec28f86f9208e01ac0ab818d209a1e143c492030f724b4480f828b201a00f427540978152027c09786c30672057c14583890d261fec169406983be067201fc1df03aa3f9c01d812f087e00fc19d9047005207da01fc00b0a164b9401d812f03be0b6c823403b8152027c0ef81d503b604bc2b58565087e00ec2ea85d90ba2060424c8489012e077412f80f1266e46f414c90231f8a3fac797901100d2053c07b80c1007d03c679d80f72ac2032c8358cd3081a1d944214097891204bc1c581c90266025c7998fef1b2203dcab0850b0196164400540978266097c09793370532025c7908fe31fc203ec15e8bea812f0c7435d81332036025c7e580f11f79025e0a7812f007e025c06081030f4e554c0958d151e4d07261c5825f1efa3e147c6933705323e047bf936110a6025a0c0c09f007617442ea812f0aca10fc2b580a903aa06042ec81c903bb04cc7ca41c98bb214dc24784791e7506060978489081e36147c38fe902663cb407b9561019616740f794a7144500ee03081d503be1594a9380310d8600ec5ff4061a8b60182090c12f07f20c2c1898b52823f3afc09b8f3080c3018408f95f70665047e03080eb87020c140a94061a8b606040ee819929c6048408f81c900c203ac0bc80f503c507260cc81dd044e57dca15834b04e24f0422080eb043a13b421e81c883bb)) (q (ReplayFast.packedGroup 6 0x4f5416a40c38276072c18380d8815b4ecc0c94035a40a056a010c0350d6e03fc25280350042113c34d819b06f618140fb4021815a00d435a94f7010a02b401a86b7094a127407580210ac605c2010c1230c96479c05680f3004217cc35585e30dca030a010c123004103ae2528164814f03ac1c5903320b6029c7c340eba0f63e3481c80a785c612341174035814e1cb401a82bd010a129407580a70e5a12940918745006a1274042833f034208c4042920510b218ac15340eb82461d1412f812f2422410c844906b1d8e0f244b486d72101036600686a30421029e252872d02461d1424e8035010a02b40a480a7089e03541f790610e8a4844835829b02ed030e21e81b0806b129404291e70186036401a82a508660be407c81528123084400683ab08ea0eea01ac34901b2030c04291e707ea097c15e84a5024612740978021069a054c075864329d6481404881a7097e3b1c8179043006a4182075c08523ce4a8c1ff40d9818602142528147029203641c28637017d036619291e702460ffc0a940c3894a048c35e80c302920b540ff8295236e1d12061c08523ce1afc1528349018502460488f08818712941284091825e456487b913d12d2479c867405b851e031c137402f805e016a01cc00101d900be01c83a1033200bc0768041199602441a489f5031640c405f81950d7e090c94680d8812300bc01c80ed0122016cafb80410696040c81880bf2946402c35f81910185016e1b8802f01d500e611d819b00b600e41b8405b805e0b6c0768391133a0de201cc02f05b6102c0488621038d00bea73818302320dbc0918745023a05942278183005e0f1412981f706f6016a017c44f0246252ca3880390766226c32a917d28c619d43608085268a15dc0068029005d047608c8165089e0ee44a1834e8233060c04883a1023204741b68136823b060c0a9811929ce0e840f6811d067e0d24166849d03ba0e0c0e8838506f20e341b381f70c0211542da8395035e1b7436d80391136228c32b917d1006518c25786750cee32ec26087510fb20aa41ba813905ad077609183c3072a00e404281c0823b060c0a994e7074246dc08e849d03a306bc44d917d03e906be1ca9377233a1ce437a83ca812306bc0e8872129ce02420d7c3a129be07440cc872103ba524c1a593c1032a13b4374843d0c9e07840768009008243a47fb8501035e02142b841e18332060c04c81e9094615c20eec165026907460e8812f026a0e844fa835483a30474076413581da04d4000c00106e104d6076840b008204d416d836f0336054c1d487dd22e246740fb413583360744076840b00820e4409a82db07521f7c3c98273056609f209ac39100820d54ae793c303ee476c3ee87df0b7245c410b879322fa525439d86c50269074620580ed05b60744020819b03b70e440f983a883a3102c1438b75033506be020843d0a6504f605c9121035e3c0a048c43d0ae6024409e40af815e02b41e341b58dbe0a3a048c21f0122142200ac0ed0252010400a8fa0829f10f4374814f008240fa0cec3b7075a0dfc75b903919b640ca016c1b5005905560e88155033a0eb488941d1a232451c1c59130839744ac8a083a51e15072623282c91745070e87090eb06fe43d20ddd119216644c47d88beb2191019e03384e283633c3489683a5228902e605c83b700ba44520d7c3a5226d06ae2eb8482816317842f280b083470ac426e85e1030a00648f941a19d8e41841d2906a833b0554891418d868a016a0c2c5e307ce11720c0cebf075a3af204fcec1013e3afa0bfd06120ee01747634177871642020b1c5810b06058a0b7c2c104b617bc1624169879a031c1d54163a4f614aa0afc3e511d6100a002c3a70009055e1eb81c10e3105561fb837f2271053e374828702ee10f47e6413d8dd20a1c0bb8fdc8277438487583a51dcd04de06f849906e104d631a869d2682518ca6485f082570e6c1578385250222cca139595235e0a241684121882a104c1c583f721c5044e1ab92f8820704bc07bc085094d03a61a680b385b640c2042c4a3093e125c04280b3093e57dc25180e901da125c1da40b3893e125c1bc84a3093e03a4059819b01da0cfc2058da88167127c24b8379093e128c07680dd016503c622d83008167127c25180ed07fa127c25180e9092e02cc07680f10efa054c9c681f681e31e5c07840b38946127c24b80e901da02cc09e877b0f2603c61558273075502ce24f80e9020202cc078839f23c21adcace819a81e30afc1c88266816703a4251849f01da125c1da872d016503ae00080ec8167125c05984a3093e0212059c0f1094602cc0758db5069a0664aba93eb02a903c624f84a301da102c05980eb0cc203a424b8db52a620d3421f82a506de0904078954b075d03ae251849f01d203ac82186b72acd03c61d5800d05da0842042c08501d903ae10080ec81d3125c251849f01da0104042c00101bd01ae1cf82af26a90186030812f15ba05bc035831106260e3c5a0837b239603c2035cb9f061e2d62030c06b01d201840758313061e021407b92b7177605a41a385532776329c3c583770f2606849a881ae81ef03ac18980e9020603da075c0eb16b1040e03592b700c103ae030842d00d501860748061022503a603080e9059e0c4c1dc40e980d612fc030849106a20862035c06b0626) (q (ReplayFast.packedGroup 6 0xbe422e82d50b3a2e4464a950b19ae2644508406580ca017a037c4a500bd019639e801e80bf007c02f81230dd2048c0cf85630e8a01bc1a592f503d2114c04c405f833e03b402080730ac6019416d903100be078c277809080cb01cc1a583990ac6007c0cf873f00fa06948f381e70c8a0584032407d8ac6067c03e853080e7007c374873f0269017e1a68114803f067c02f807306960d3400f8005026a158c0f184ef02fd024681b8eb700ba40ca039c07300be001409a89e30dd101ce02f819f0ac601cc8f3853128d21be437d8581000a03b4020807d098a0e1c059407380be067c2d483390df21bec2b1807328d21604262800500fb158c37c80ed00824a2ca54812080e7067c2b181a503d1019636c94a92b320a8c764846a80bf50ec02f86e880c7018c01b8a0480c703b43a18a4b116a539c0318a2701f603942398a5080c72e1cb0e405f8b42519a02dc55f0b7e067c1a59607257207a432681be80ab1594211403981ba036c5e14037806a00dc083810517c2009c3a18035006e04040428499006207ec0028039297603ec05e870a807309dc4c44037810a009c24c803101be00d404385a7004e0e6400284990876131a01ac035006e009c002849902a100de013874328d6021401384990062037c002805f00b6022c01b80550071017e013825f070a118402f4055893200140428740806f00c4002808500c6015405e825f00bd00d60188027000a02140698037017a097c01a83850e8618dc91b403781a600dc02ac06300aa017a031c385004e1d0c0fd800526b646bc358812a80bf009c24c8743000a03fc02dca1b143a284c3bc817a80ab021401384990062037c04580398e863b1a01bc027093200142634035804e12640028035021e286a01ac10f1a8100c667c802783ee001407680f72bea009c01895f70082041c8ca8380806357dc0208263064e041c06d850e804f001401c40178d424964125400d881e0a7a002c4a50246127400b800504c60f8c1f2802f0061001600684a5000a127400b802f004d0036252807d002e127401a800d0756075c1084035802e1294091849d000a00d40af8254806b129424e87af08be0f72018c4750285009e18a8319064611d42014023a3ce00d2010c0651e06486c05c4017806e005c0378005094a048c24e80850e8a009c0cf80230d761ad490d8031004201540b480c5061a0c5406382e480ab021424e921b0d760014252812321c244a402d830d00aa0eca02dc2e5079e11348964055861a19fc1d54023806e005c00284a502461274042802301460ab40da82c304b6016c137872708aa19fca3f402380de12940918745006e005c24e80850046051c192840f015e029c830834302d100de00b806f094a048c042857902ce0daa010c26f055a016c4b882c2802f129400b80210d6a531c01b846c804300840a4806f05ba1294091812f0e8a00dc236844f1e76420482192110bea0a5480d4037810a005c01083250292129406b80a5004e0e4c0cf85630e960342010c06f000a1294091849d010a00dc01094f908de008e3a2802280431ad401b839f0c3a005c17c825902f2008201bc017000a127404284a50296579430f803701fa013c02b86b5298e11b201bc017010a127400284a50296579430f839f0246187415a86b512aa018a00bc005094a048c24e8085028e046c08b803702f2005c35a86bf00be0934048401780aa018c8f3801680ab0e7c12682a1240a0144376805702b212b419e4037828e0e7c00284a502461274042809306d20aec17780ad00be01cc01b84ad25460a8419e84270bc2114c11f852100a9017e2528145028e0014091849d010a04bc35d86bf0122097c79d902f1d8e410c844908500be1002056c1470043129401040938236051c1cf8005094a048c24e8085063e01cc35a86bf0c1a0084048c0df08de022c7634073828e12740428073049a0a84902805680e7051c00284a502461274042802100c7037c2378057240a036201bc147000a1294091849d002d00860318026802f005c2374005804200140484021812201cc03e8085006e479c01084a5093a051c0a48115012648149ca80ad03a61adc0b680a7814e4422056c14900e6051c0498091014a0084a3640a7a2020e2c8824093aad2024a048c021094a11b4039c0370042024403988fb2432051c2528085015a479c06181f1044a029c80883db02dd030e2528085093a008401b80ad012258142f0807311f648640a391e7022a02941f780a702de411c81a828320c90246252849d004200dc03e80ad0186556c0a580d3000a037c048816f06821e62061c4a5010a127401080ad0186481400280df02de03660458eb31d8209e475b40c3810a00dc8f38056815b1294017407d894a1274037807d02a500de252849d006e01f6017837903ee11d40c74037894a00dc0a94005894a57dc0918745000900de01084a5030601f401b956b058101f60a3814900f900de00b86bb0d6a470417c814503fd008e0c991e704d5001625295f70042048c0118183015a0b7c15682c1057e410c0028036815b0abc010849d010a0e7c23d831f03261ad48f091c1028a18540564023894a00bc25295f706de12741bc80210046096c16081110589008e25295f70042127404281530186479c011826b0c365892061c08503261aec35a80c3240a) (ReplayFast.packedGroup 6 0x2bc0749137216a2fac86640af9f66043c7cb80a38cca00a443e4093802a00c4af986bf0279022607d82af01c21d8a018c089002a00c4a2a805f08624b9437a83d7229a447c1fd8f008113005400280888063042c02f8015006201241f78623048610aa018c0af000a00540188089800210fa018c3d7006200a408c912e8063024c1eb80890062017c0138015018a028a018c05f15d22dec01880cb16cd022604481c11dfd032e8df90bd2931024e00a800514a2024c051c6f5029e0472049c0cb002a0014528805f01461bbc013920504860ac41f580ff0dfa193c0498ecf11860eb428083b7026d032e00a802700be0316902824305620d3471181e6814700540028a51083a2872049c26502c1023e056852d267214ba00ac085002900760b58a268027023c0518093002603140a691f52be605442f5801902ba029c022805f02a5004e02a801d011e368c009401d80aa023c0d080cb012609ec051805f02560154002808f02c6017c02a8f3b20c242142329043003a292a0b1c6bb0055036602f824501b1032e04980a300be0114053805503be001404780fb2ac2554c065844b090612f4a5386cd02c61ad4383416382c6077c0538045011e017c0028093042a03ec22595530196120cab080a3294e075402a86c105260ce20b1c0a7008a023c02f8005012603ec22595530196120cab080a3097a1b34a53805503be1aec38340c9872e2964537837d068a467ca948a6d01921f7207fc4b50d9603fa0b0c2211d99057e0d983c9045505766c78d8307160fec6c3827b1921056e149822d05f104de7588f07065e3baa04cc0050146029404c815b026e002c111808701121bd45464137826e028c04c8005017a029497b8d0500ad056e0518099000a02f402a8ec6826f0154072c05f02b60e6404c9205014e056c051813709aa001404880e5077a03ec1ae8483008228b451384c703b1056e05184ce8027017c02280a70126028c1f583ed0bca178c008801308ba12f42414159808a029c2ce814b07e617941f54157808a029c1f683eb002217942f183f302a7117424140f3886202b40a980f50022003c8f987a90bc20fac26d80f282a7068c3a6414d8126028c06291f50bc205320a8d1f5080e006cae0412b888a103a020c12b12750026004804103d5053e0a78efb075a3c1a0a7c3b705d644ea091d5211e3e54841b08338807f00fc091414b8122029c26a8482829340d40ce9036828f44fc894837f22a105160ea851702ba03ba0a1c3ed026904ee7c4838b1f1900fe09d83b7007d04ee77083ad1dc9027e05680910966120a02ec09f00ba0fec17590568273165c2ca8138826b41ac09a838b07923bd209cc4d722c104d678483a5224d04be25b8574825700443354123a1da3b8c1e490e2823b3c048a683c92269017602e809e823702ec0a0405da0da017482c411983020bac1e49062822f05ac16a8ba2822b02b4048876c82233e1c7c583f71f1901b603681cf06a5043e7d792fd1f550436086837f07ee3f6a086cfd9075a3f5a083ca2d144d000667c8000820b10840004103821a0002080c257000103be07780008193032400040ff85c2000207ec31b000103e62c4800081ef06e400040f588b20002079c3b1000103c6130800081db043c00040eb916a0002074c48f0001039621d800081c7126c00040db890a000205ac0b5000103660fc800081af587400040d199ce0002063cd0300010316a978000818751cc00040b9a1460002059d43b000102bea2d8000815b16fc00040a78ba20002052c55f0001028e2b58000813315a400040938aca0002048c59f0001023e2b7800080df170400040658e86000202fc4990001016e2ed800080ab176400040458baa0002020c5a1000100ce000858f06e616642ca8587005e176c04281aa805f58b4000402788a2056a000c001000a03b2000c02f031e009c0198000807f0bac8724033825e00cc01f80e8806700fc09782db033600cc01781868067066c019840b007e04bc16d8135072239c41d485a50f6a1f8436c875b010a00540ab843e806700fc078802f025e0b6c20581da803f09340198196802b01540228015003e001407686bf00823adc81c82eb206d007e022801f00a900560228055002a007e2b1806f000a03b439f814e802b067c03281a5008a015400f876b0a621bec00a84b328d2160427a84f1000a21bc03284a707ce1adc03682b9277e05e41b483632c19005602a8045005e0194037801f033e34b4002873f25ea10f400a94b2808b0154040819f0b7e15942eb805b00ca0694696946910e20114048405b80aa175c2b28081003e067c0f186bf00b6568402f91f30df610aa02fc56503c616fc438815b0b261ab4071405b8aca067c0f4834b000a01cc19f81e302e216fca2d801f011e581c21a860f0dde1bec8f98499003202044dd805f2a1609b402d40918b26038a02ac00500aa50ec0768041208501560cf805501221594a33827f08ce07a40b186fb2b4247ca02ac19f00aa0246ac8813480fb4474899838b229501ce1968e68802b093400a406f84a204d2032c34d01e9017e3a683ef030a137202dc41913fd007e02f801f2962016c374401f80de017c2b285bf003e02040cf80650dd2167c259808f28d21be437d8409095a4a34345943523ce47cc35b95990bc612640b880191376)))) (q (q (ReplayFast.packedGroup 6 0x145425c80570d76009402f80df06a212a2012c1ad004900562c98045005e021404c84b5002a015c35d865d004b197c0364017897604ba00ac5970b26144c2134013800a001c001800b0012017c042927901f6187c02b86b50d7600ec044400d8012002c001800d0026017c0028077002a0494066839f013a0bda00ac00d0012002c001801300be027417c4013810a1ad4354807f004d0036005805f0281001e005805f000e05040008007000a565400780030016002402f80df0ea60cac042861f0029001e0029595001e0044004805f010a029c0228013001a145c1cf82b70906001c22580fa801b0034002959500160024000805f01be12a4000831706a1004e00680052b2a002400080850aea02ec18b8098801b0014aca801100160024000805f01be021400680a7008a004c2ba80bb0486026403c839f04260adc368848280270114053800100be037c04285150a4612a403c848308ba488c338839f065a0bfa006c0052b2a000c00580090002017c06f8085001a004c04d83310a520056060802680270014aca800f0006002c004832f010a023c29280270d6a01cc17c400d8016000402f811a8007002c02f8085001a19d492b828d0006004400a866b029500360028001010a017c00580df001a004c00b83ed07de024404c85e3005202b407a8081004a05ca014c43f08620f8408c906c802f002c0008005001a004c042805f01be003c029804f002a015402280991cee0fac25585e123e6005c0ab815f1d8d005e050925d1b350056002959500a60024000805f01be02140a0875301760cac19781cd015a03e407b805b0b0e03ca009c05f010a000435f921b04924d3407280b302350036002808500be4814005800d27aa4d3416a8a2d2b2a04c4513400d80120214005805f240a0934150400b8002017c04280050016012401883ef016210fa005c00d001601540048001000a02141168325005500360008005010a02f400486b502b5002e0048001000a0214116832500be0034024803107de02dc21f8623048601c4081800b0dfe06f2006c00900020014042822d017a0c9402f80df00d20484006843f07c2004c05b824f00e20cd4035952128460a5402681330039004e042800100be037c002800d087e0f8400480bd045a0c9409080690086011c0268133003a1ac4a63400d801200040028085017a08b4192812100d200343ab804d026609343e68a27066a0b1c0aa400d810a0014000802d017a0c9402f824f00e20cd417c8113020a14c435386b7024605f409686e90019002602f80050012004c01a8397002a001451b800100be037c0028a4b006a11d406440159496000406f80c3002e177c5134013801200140098a0706f6000402f8a0d1406063406f4013800a017c0318009810a000402f80df010e00240028015002600a402a8ec700120014000805f010a0054009802900aa1d0479d8009000a021400a801300520154099904280530214000805f01be021c0028ebf0e823cc4099814880270014042800100be037c0048015010e004c75f87411e6204cc81b40158002019a009c001010a017c06f808700aa3b1c017805f010a000400287410c764b9403a950b00220052004c0050252000402f80df010a004c00480871a12341c74c80f30c764b9403a92fd0022044400ac7a901a1002600980050252017c04280011a12341c0798f87002a3c3c4dd8741240200241fd8f8c802b0214683805f1a1203cc7c38005149611947c786bd1f29004e009801500be001403140158026005400281290002017c0428f89007229440148a5900be00040e240399f1200c474c8097076e486c0528f8a8063103c016c0a50229004e01880d3002a000402f80df010a00140438013017a01241f780d5048a00e40168397027d00c600a8005025200c4000805f01be021400280611e1e26ec0f2953f21fe178c01e814b013e016452883e11d39018602f8085000200143a08f0e80630014094800100be037c04280871e1e1d0474c4015802a0014094805f010a00047878f891f0e1d041d28e98802b0014094805f0062001409480850026005409d8f868063292c0428f8708ca04ec35d8f8e805b017c002802d048a292c01a87b30fd20c0c23a8a2e802b00040028085017a017c3a081290d761afc14c82d5002a3c6c016c05f000a091406e81b7006e00b200ac2d500be3c4c7cd8f9f0392402a009c0850002017c06f8087000a04a474c4009990e322402f808501e647cc8fa92011d3617ac74f803d07ee034474e4001810a004c002801500621aec00480310d76017c0028001240a4f5403083d700390186018805f00024d340088005243602d4007812527aa336c1eb8f168003005401895f300be05240558001014600c435d800500be01840498215272a0b52055c0a307ae005401895f30d761afc002805f1496001409e9121028e085405540a387ae005401895f30d761afc002805f04be028c52580af05ba04f4890814703860a641ec8443216902be05183d7002a00c4af986bf027a017c00280310d6a1aec14c8293003a08d47ce8a36803b0b5400e40a384be0f5c00a80312be61ad435d800500be024c14c8293015e03ec08b80dd08223d547b88f7301463d2a057c03101260a4c14c825f07ae0054af986b50d761afc32a805f057a0b5411a81c30376) (ReplayFast.packedGroup 5 0x404280110005004e0008085008a000c03781ed090600bc00286b50d76003c008c09929ce15d2007c001001a01bc32e865f001e0f4c33982b90dd5003625c800c801f01bc0f6800110c601b428e800d896a15d2004c005010a017c00180550012000c005c3a10171002603780cf0d0e1a2433585e30bd61b04331800907423732004c6870ce21a243064007800601bc02f8085000a019405f80c7073a0ef41ad835f000e002c00480cf0d0e1a246e6866b0bc617aca5c86c10522198a005ca4b073a01941de835f06b603ac07d952d018e02fc03781ed0002037c02d80fd0b060244078808d00164fac0d4800d017a040414d86e924ba043403e400d9d523a2c11b83de8017292c06f961307da3a2c05483de800f000c1ce8065077a0d7c1ad806f2622017c00280c701ae02fc0008085000e1ad49e2832b2972049c33493eb019e4d3408480098006035c0f680850002011428e857501da0262003c003073a01941de835f06b6017c00280eb018e035c0428001000e3c44004805701da02f2004c003073a01941de835f018e035c0f6805f010a056402086890d81001e07d806f03da037c02d80fd0b0602440788009000e12c411b811f1dc5002633481010352042a003ce951d2632141d683f71d2203cc74740038012000c1cd803700ca000402f80df010a0014a35944701f6091406c806306b6021c17d822d1d2d000e00380030016003401386bf010a000c0058007027a0036003800300160024042805d010a479c0734007800e001401780a7001a004400984d9238a003a009c011000a000402280a7005e001c001800b0012017c042857500961ae40ba959500a2004c02b86b50d760092009c001010a15d402a802f1b460342008c0050002003400380030016002402f808523ee003c025801300ae1ea400895ec8027001435a86bb05f218bc012400f80aa000c0058009010a026400980570d6a531a006c055000e002404280010036003c0068175002702cc213400d80aa000c00580850341001e001800b0012000402f80df010a003402a80a7008a005401480790906001c00c92230342479c03d82f8800f00340538015010a0114005800100be037c01480790906002400291f7000e479c68293332365001e002800d014e005404280450016000402f80df005201e424191f70952004c00380030012015c35a86bb05f24f340124029802a00140068045014e001c001800b0012017c0428f1100ae1ad435d80772132120c8fb82f9279a4cfc012c13103a6041a00ac001001a000c0058009010a00542ba84b924c200242c9800d005e165c00080850016000c00a857501a2)) (q (ReplayFast.packedGroup 4 0x1c04381ed000a002402d80fd01e20244374808d0509002600180850002017c06f8007010e022c041800500ca1afc00580091429002e1a8800900de0e84a73820b283e0cac01392050541002615380230549001e004805f010a002c006800725ca10c402e4007810a000402f80df000a001c006843f07c2002c004800300de003c048805b0d7a004400a8049021500560379613016e082400d80ee8023000c02f8085000a009c01f92050022013c0714011823e0072007c0df07c23afc207810a801b539c001400b8006539c042800100be037c0028007087e0f84af98009000601bc35f805b01221aec0058021046a08a408b801d01ba3cc2004c00300de07b402f80850002001401780450012120c006801104120514788815924c2026400a86b50d76003a00ac08500ad00460228003010a07b40048055005e001c00080050026004400a80170cd24fac49d80190a2604d200cc015000a001c0048013010a004400b93eb12760004334805511de04d200bc00300020214022806f03da00bc00288630a3a10fc04a801e802b0114001806f010a07b400484830022004c000800d002e015401786c1002a218c0c481fd05e6147409c8232802b021402a800900261b04a038001008a000c03781ed0906017c002866927d6050c26a81348023) (q (ReplayFast.packedGroup 2 0x2c3c0800100060154002808500de082c788803300be001c04181ed0011002e00280850002000c037820b1e2202e402a803300be001c04181ed0d821a24004c159026900160428001000601bc98880b900be001435a80130d0e033c2f185eb0ce2049c30686628003000c03780db00660214000805f01be) (ReplayFast.packedGroup 0 0x60e84001805f0172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33447 : (runProg 6 (evenMask 217) (s33447,get4 s33447 0) p33447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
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
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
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
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h26 h46 h60 h63 h64 h78 h80 h88 h90 h91 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33447 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,Z7377,(R u1 Z3 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z4769,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1788,(R Z5560 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2523 49),(R Z6484 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3854,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1006,Z4931,Z1006,Z1006⟩,⟨Z1975,Z5855,Z1975,Z1975⟩,⟨(R Z2755 u56 56),Z6696,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z300,(R (R Z4204 u26 26) u90 90),(R Z7696 u64 64),Z300⟩,⟨Z1202,Z5225,Z1202,Z1202⟩,⟨Z2198,(R Z6100 u64 64),Z2198,Z2198⟩,⟨(R u60 Z3055 60),Z6867,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z513,(R (R Z4435 u26 26) u90 90),Z513,Z513⟩,⟨(R u29 Z1509 29),(R Z5392 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2313 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,(R (R Z7069 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3706,(R (R Z7413 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4794,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R (R Z5612 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z6536,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z176,Z3885,(R Z7505 u88 88),Z176⟩,⟨(R Z1038 u88 88),(R (R Z4966 u26 26) u90 90),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z2074 104),Z5986,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 Z2805 63),(R Z6747 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z343,(R (R Z4261 u26 26) u90 90),(R Z7753 u64 64),Z343⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5263,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2224,Z6150,Z2224,Z2224⟩,⟨Z3158,(R (R Z6917 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4464 u26 26) u90 90),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5433 u26 26) u90 90),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u109 Z2358 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3464,(R Z7115 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u1 Z45 1)⟩,⟨Z936,Z4820,Z936,Z936⟩,⟨(R u104 Z1857 104),(R (R Z5645 u26 26) u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2603 113),Z6580,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z4011,Z7582,Z194⟩,⟨Z1102,(R Z5004 u103 103),Z1102,Z1102⟩,⟨Z2144,Z6030,Z2144,Z2144⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6787 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4319 u26 26) u90 90),(R Z7793 u64 64),(R (R Z379 u16 16) u40 40)⟩,⟨Z1430,(R Z5319 u103 103),Z1430,Z1430⟩,⟨Z2249,Z6206,Z2249,Z2249⟩,⟨Z3306,Z6952,Z3306,Z3306⟩⟩,⟨⟨Z580,Z4583,Z580,Z580⟩,⟨(R (R Z1658 u80 80) u88 88),Z5471,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2412 109),Z6394,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3536,(R (R Z7191 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨Z990,(R Z4860 u103 103),Z990,Z990⟩,⟨Z1930,Z5759,Z1930,Z1930⟩,⟨(R u120 Z2673 120),Z6648,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u14 Z264 14),Z4080,(R (R Z7651 u64 64) u88 88),(R u14 Z264 14)⟩,⟨Z1155,(R (R Z5195 u26 26) u90 90),Z1155,Z1155⟩,⟨Z2174,Z6064,Z2174,Z2174⟩,⟨Z2978,(R Z6820 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z459,Z4378,Z459,Z459⟩,⟨(R u93 Z1489 93),(R (R Z5347 u26 26) u90 90),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2270,Z6256,Z2270,Z2270⟩,⟨Z3339,Z6994,Z3339,Z3339⟩⟩,⟨⟨(R Z612 u80 80),Z4667,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1737,(R (R (R Z5513 u26 26) u90 90) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2506 113),Z6440,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3616,(R (R Z7293 u16 16) u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3674,(R (R Z7398 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z772 u80 80),Z4774,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1813 u103 103),Z5579,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2527 49),Z6496,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z160,Z3868,(R (R (R Z7485 u16 16) u64 64) u80 80),Z160⟩,⟨Z1017,Z4941,Z1017,Z1017⟩,⟨Z1994,Z5960,Z1994,Z1994⟩,⟨(R u120 Z2764 120),(R Z6712 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z310,Z4215,(R Z7722 u64 64),Z310⟩,⟨Z1207,(R (R Z5236 u26 26) u90 90),Z1207,Z1207⟩,⟨Z2207,(R (R Z6112 u16 16) u80 80),Z2207,Z2207⟩,⟨(R u60 Z3062 60),(R Z6873 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z533 u27 27),(R (R Z4442 u26 26) u90 90),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u93 Z1535 93),Z5403,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2317 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3428,(R (R Z7073 u16 16) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R (R Z7419 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z906,Z4802,Z906,Z906⟩,⟨(R u104 Z1845 104),(R (R Z5619 u26 26) u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2574,Z6548,Z2574,Z2574⟩⟩,⟨⟨Z181,Z3976,Z7516,Z181⟩,⟨Z1042,(R Z4971 u103 103),Z1042,Z1042⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R u120 Z2820 120),Z6757,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z350 u103 103),Z4272,(R Z7762 u64 64),(R Z350 u103 103)⟩,⟨(R u91 Z1391 91),(R Z5277 u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2235,Z6170,Z2235,Z2235⟩,⟨Z3195,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z556,Z4520,Z556,Z556⟩,⟨(R Z1627 u16 16),(R (R Z5437 u26 26) u90 90),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2382,(R Z6354 u88 88),Z2382,Z2382⟩,⟨Z3489,Z7131,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R (R Z7437 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z960 u27 27),(R (R Z4828 u26 26) u90 90),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u104 Z1861 104),Z5720,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2613 113),Z6588,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4023,Z7613,(R u65 Z221 65)⟩,⟨Z1114,Z5014,Z1114,Z1114⟩,⟨Z2151,Z6040,Z2151,Z2151⟩,⟨(R u49 Z2907 49),Z6793,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u104 Z392 104),Z4331,Z7819,(R u104 Z392 104)⟩,⟨(R u91 Z1444 91),Z5325,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2253,Z6216,Z2253,Z2253⟩,⟨Z3318,Z6962,Z3318,Z3318⟩⟩,⟨⟨(R Z588 u16 16),Z4595,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5476,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u46 46),Z6410,(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,⟨Z3546,(R (R Z7196 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3810,(R (R Z7459 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z994,Z4871,Z994,Z994⟩,⟨(R (R Z1946 u40 40) u46 46),Z5769,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u113 Z2708 113),Z6658,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z276,Z4088,(R Z7657 u88 88),Z276⟩,⟨Z1169,(R Z5200 u103 103),Z1169,Z1169⟩,⟨Z2178,Z6076,Z2178,Z2178⟩,⟨(R (R Z2995 u90 90) u124 124),Z6832,(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨(R u14 Z472 14),Z4388,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u93 Z1493 93),Z5366,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2279,Z6272,Z2279,Z2279⟩,⟨Z3353,Z7002,Z3353,Z3353⟩⟩,⟨⟨(R Z616 u80 80),Z4734,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1756,(R (R Z5519 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R Z6454 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3632,(R (R Z7297 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R (R Z7402 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z830,Z4784,Z830,Z830⟩,⟨Z1818,(R (R Z5601 u26 26) u90 90),Z1818,Z1818⟩,⟨(R u49 Z2531 49),Z6512,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z164,Z3876,(R Z7489 u88 88),Z164⟩,⟨Z1024,Z4950,Z1024,Z1024⟩,⟨(R Z1999 u40 40),(R (R Z5970 u16 16) u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u120 Z2774 120),Z6722,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z320,Z4227,Z7735,Z320⟩,⟨Z1215,(R (R Z5240 u26 26) u90 90),Z1215,Z1215⟩,⟨Z2215,(R Z6122 u88 88),Z2215,Z2215⟩,⟨(R u60 Z3072 60),Z6887,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z538 u27 27),(R (R Z4446 u26 26) u90 90),(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5420,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2321 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3451,(R (R Z7079 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z37 1)⟩,⟨Z922,Z4806,Z922,Z922⟩,⟨(R u104 Z1849 104),(R (R (R Z5626 u26 26) u90 90) u103 103),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2578 49),Z6556,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z186,Z3991,Z7546,Z186⟩,⟨(R u93 Z1076 93),(R (R Z4981 u26 26) u90 90),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2107,Z6008,Z2107,Z2107⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6773,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z354,Z4286,Z7777,Z354⟩,⟨(R u91 Z1406 91),(R Z5287 u103 103),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2239,Z6184,Z2239,Z2239⟩,⟨Z3207,(R (R Z6939 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z565,Z4532,Z565,Z565⟩,⟨(R (R Z1631 u16 16) u64 64),Z5455,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2386 45),Z6364,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3498,Z7153,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R (R Z7442 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z969,(R (R Z4832 u26 26) u90 90),Z969,Z969⟩,⟨Z1868,Z5732,Z1868,Z1868⟩,⟨(R u113 Z2617 113),Z6596,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z4043,(R Z7629 u64 64),Z244⟩,⟨(R Z1142 u88 88),(R Z5030 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2158 u46 46),Z6048,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u113 Z2933 113),Z6800,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4336,(R Z7826 u64 64),(R u1 Z415 1)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5332 u103 103),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2257,(R Z6232 u64 64),Z2257,Z2257⟩,⟨Z3323,(R Z6971 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z594,Z4604,Z594,Z594⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5486 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u104 Z2466 104),Z6422,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3555,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R (R Z7470 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z998,Z4921,Z998,Z998⟩,⟨(R u104 Z1954 104),(R Z5794 u103 103),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2726 113),Z6666,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z289,Z4099,(R Z7669 u88 88),Z289⟩,⟨Z1190,(R (R Z5209 u26 26) u90 90),Z1190,Z1190⟩,⟨Z2183,Z6084,Z2183,Z2183⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6841,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z500,Z4400,Z500,Z500⟩,⟨(R u93 Z1497 93),Z5373,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2289 u124 124),Z6284,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3373,Z7017,Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4738 u26 26) u90 90),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1762,Z5536,Z1762,Z1762⟩,⟨(R u113 Z2514 113),(R Z6466 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3639,(R (R Z7304 u16 16) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R (R Z7409 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4789,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1826,(R (R Z5608 u26 26) u90 90),Z1826,Z1826⟩,⟨(R u113 Z2551 113),Z6524,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z172,Z3881,Z7495,Z172⟩,⟨Z1031,Z4957,Z1031,Z1031⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5978,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z2785,(R (R Z6733 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z331,Z4248,Z7749,Z331⟩,⟨(R Z1225 u56 56),Z5258,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2220,Z6142,Z2220,Z2220⟩,⟨(R (R u60 Z3078 60) u64 64),Z6896,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4450 u26 26) u90 90),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5424,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u109 Z2325 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3456,(R Z7106 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u1 Z41 1)⟩,⟨(R Z931 u90 90),Z4815,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1853,(R (R Z5633 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R Z6568 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z190,(R (R Z4000 u26 26) u90 90),(R Z7567 u88 88),Z190⟩,⟨(R u93 Z1088 93),(R (R Z4985 u26 26) u90 90),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2877 120),(R (R Z6782 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4314,Z7782,(R Z374 u16 16)⟩,⟨(R u91 Z1410 91),(R (R Z5314 u26 26) u90 90),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2243,Z6192,Z2243,Z2243⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6944 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z573,Z4563,Z573,Z573⟩,⟨(R Z1654 u88 88),Z5459,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6378,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3505,Z7177,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3771,(R (R Z7447 u16 16) u80 80),Z88⟩,⟨(R u91 Z979 91),(R Z4851 u103 103),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u109 Z1905 109),Z5745,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u60 Z2648 60),Z6636,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4070 u26 26) u90 90),(R (R Z7642 u64 64) u88 88),(R u14 Z256 14)⟩,⟨Z1146,Z5042,Z1146,Z1146⟩,⟨Z2166,(R Z6056 u88 88),Z2166,Z2166⟩,⟨Z2946,Z6811,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),Z4364,(R Z7839 u64 64),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),(R (R Z5341 u26 26) u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2261 60),Z6242,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3331,(R Z6979 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z605,(R Z4628 u103 103),Z605,Z605⟩,⟨Z1725,Z5501,Z1725,Z1725⟩,⟨(R u104 Z2478 104),Z6430,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3596,Z7251,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R (R Z7474 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1002,Z4927,Z1002,Z1002⟩,⟨(R u104 Z1963 104),(R Z5823 u103 103),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2743,Z6676,Z2743,Z2743⟩⟩,⟨⟨Z296,Z4116,(R (R Z7684 u64 64) u88 88),Z296⟩,⟨(R Z1197 u88 88),(R Z5214 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2187,Z6092,Z2187,Z2187⟩,⟨(R u91 Z3041 91),Z6850,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4428 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u29 Z1502 29),Z5380,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2294 u124 124),(R (R Z6300 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3392,(R Z7030 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R Z4743 u103 103),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1772,(R Z5543 u103 103),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R Z6474 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3645,(R (R Z7342 u64 64) u88 88),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,Z7380,(R u1 Z4 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z4770,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1789,(R Z5561 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2524 49),(R Z6488 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z141,Z3860,(R (R Z7481 u16 16) u80 80),Z141⟩,⟨Z1007,Z4935,Z1007,Z1007⟩,⟨Z1989,Z5954,Z1989,Z1989⟩,⟨(R Z2756 u56 56),(R Z6700 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z303,Z4210,Z7699,Z303⟩,⟨Z1203,(R Z5227 u103 103),Z1203,Z1203⟩,⟨Z2199,Z6102,Z2199,Z2199⟩,⟨(R u60 Z3056 60),(R Z6868 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z517,(R (R Z4436 u26 26) u90 90),Z517,Z517⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5395 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2314 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3422,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R (R Z7414 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z883,Z4797,Z883,Z883⟩,⟨Z1834,(R (R Z5615 u26 26) u90 90),Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6542,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z177,Z3886,(R Z7506 u88 88),Z177⟩,⟨Z1039,Z4968,Z1039,Z1039⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5988,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u63 Z2807 63),Z6748,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z347,(R (R Z4262 u26 26) u90 90),Z7754,Z347⟩,⟨(R u93 Z1299 93),Z5266,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2225,Z6154,Z2225,Z2225⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z6931 u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z551,Z4515,Z551,Z551⟩,⟨(R u93 Z1593 93),(R (R Z5434 u26 26) u90 90),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3465,(R (R Z7117 u64 64) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z62 65)⟩,⟨(R Z957 u27 27),Z4821,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1858,Z5712,Z1858,Z1858⟩,⟨(R u113 Z2604 113),Z6582,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4012,Z7590,(R u1 Z195 1)⟩,⟨Z1107,Z5006,Z1107,Z1107⟩,⟨Z2145,Z6034,Z2145,Z2145⟩,⟨Z2893,(R (R Z6790 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z380,(R (R Z4320 u26 26) u90 90),Z7794,Z380⟩,⟨(R u60 Z1431 60),Z5320,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2250 60),Z6208,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u120 Z3310 120),Z6954,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z581,Z4584,Z581,Z581⟩,⟨Z1659,(R Z5473 u103 103),Z1659,Z1659⟩,⟨(R u109 Z2421 109),(R Z6402 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3540,(R (R Z7192 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3795,(R (R Z7454 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z991,Z4862,Z991,Z991⟩,⟨Z1934,(R Z5762 u103 103),Z1934,Z1934⟩,⟨(R Z2678 u124 124),(R Z6652 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u14 Z265 14),Z4083,(R Z7653 u88 88),(R u14 Z265 14)⟩,⟨Z1158,Z5197,Z1158,Z1158⟩,⟨Z2175,Z6066,Z2175,Z2175⟩,⟨Z2989,(R Z6822 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u14 Z460 14),Z4379,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u93 Z1490 93),(R (R Z5350 u26 26) u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2272,Z6258,Z2272,Z2272⟩,⟨Z3341,Z6995,Z3341,Z3341⟩⟩,⟨⟨(R Z613 u80 80),Z4668,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1749,(R (R Z5514 u26 26) u90 90),Z1749,Z1749⟩,⟨(R u113 Z2507 113),Z6444,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3618,(R (R Z7294 u16 16) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z11 1)⟩,⟨(R Z773 u80 80),Z4775,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1814 u103 103),(R (R Z5598 u26 26) u90 90),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2528 49),Z6498,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z161,Z3873,(R (R Z7486 u16 16) u80 80),Z161⟩,⟨Z1018,Z4942,Z1018,Z1018⟩,⟨Z1995,Z5962,Z1995,Z1995⟩,⟨Z2770,Z6714,Z2770,Z2770⟩⟩,⟨⟨Z315,Z4216,(R Z7731 u64 64),Z315⟩,⟨Z1209,(R (R Z5237 u26 26) u90 90),Z1209,Z1209⟩,⟨Z2209,Z6114,Z2209,Z2209⟩,⟨(R u60 Z3066 60),(R Z6880 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z535 u27 27),(R (R Z4443 u26 26) u90 90),(R Z535 u27 27),(R Z535 u27 27)⟩,⟨Z1553,Z5406,Z1553,Z1553⟩,⟨(R u109 Z2318 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3433,(R (R Z7075 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R (R Z7420 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z907 u26 26),Z4803,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1846,(R (R Z5620 u26 26) u90 90),Z1846,Z1846⟩,⟨Z2575,Z6550,Z2575,Z2575⟩⟩,⟨⟨Z182,Z3983,Z7517,Z182⟩,⟨(R u29 Z1044 29),Z4972,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2084 45),Z5996,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6764 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),Z4276,(R Z7765 u64 64),(R Z351 u103 103)⟩,⟨(R u91 Z1394 91),Z5280,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2236,(R (R Z6174 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3202,(R (R Z6935 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨(R u91 Z557 91),(R Z4523 u103 103),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1628 u64 64),(R (R Z5438 u26 26) u90 90),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2383 45),(R Z6356 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3491,Z7138,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R (R Z7438 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z962 u27 27),(R (R Z4829 u26 26) u90 90),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u104 Z1862 104),(R Z5725 u103 103),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2614 113),Z6590,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4024,Z7614,(R u65 Z227 65)⟩,⟨Z1119,Z5016,Z1119,Z1119⟩,⟨Z2152,(R (R Z6042 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u113 Z2921 113),Z6795,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4332,Z7820,(R (R Z400 u80 80) u88 88)⟩,⟨(R u91 Z1445 91),(R (R Z5327 u26 26) u90 90),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u60 Z2254 60),Z6218,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3319,Z6964,Z3319,Z3319⟩⟩,⟨⟨(R Z590 u16 16),Z4596,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5481 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6412,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3547,(R (R Z7197 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3811,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z995,Z4874,Z995,Z995⟩,⟨(R (R Z1948 u40 40) u46 46),Z5774,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u113 Z2713 113),Z6660,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,(R Z4092 u103 103),(R (R Z7659 u64 64) u88 88),Z283⟩,⟨Z1172,Z5202,Z1172,Z1172⟩,⟨Z2179,Z6078,Z2179,Z2179⟩,⟨(R (R Z2996 u90 90) u124 124),Z6833,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u14 Z477 14),Z4395,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1494 93),Z5367,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2281,Z6278,Z2281,Z2281⟩,⟨Z3357,Z7003,Z3357,Z3357⟩⟩,⟨⟨(R Z617 u80 80),Z4735,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1759,Z5532,Z1759,Z1759⟩,⟨(R u113 Z2511 113),(R Z6456 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3633,(R (R Z7298 u16 16) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R (R Z7405 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4785,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1820,(R (R Z5602 u26 26) u90 90),Z1820,Z1820⟩,⟨(R u49 Z2532 49),Z6516,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z165,Z3878,Z7490,Z165⟩,⟨Z1025,Z4952,Z1025,Z1025⟩,⟨(R Z2001 u40 40),(R (R Z5972 u16 16) u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u120 Z2775 120),Z6724,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z323,Z4231,Z7736,Z323⟩,⟨Z1218,(R (R Z5241 u26 26) u90 90),Z1218,Z1218⟩,⟨Z2217,Z6130,Z2217,Z2217⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6889 u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z539,(R (R Z4447 u26 26) u90 90),Z539,Z539⟩,⟨(R u29 Z1567 29),Z5421,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2322 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,(R (R Z7080 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u1 Z38 1)⟩,⟨Z925,Z4808,Z925,Z925⟩,⟨(R u104 Z1850 104),(R (R (R Z5627 u26 26) u90 90) u103 103),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2579 49),Z6560,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z187,Z3992,Z7547,Z187⟩,⟨(R u93 Z1077 93),(R (R Z4982 u26 26) u90 90),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2110 109),Z6010,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2871 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z356,Z4288,Z7779,Z356⟩,⟨(R u91 Z1407 91),Z5301,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2240,(R Z6186 u88 88),Z2240,Z2240⟩,⟨Z3208,(R (R Z6940 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z567,Z4555,Z567,Z567⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5456 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u45 Z2393 45),Z6366,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3500,Z7154,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨(R u91 Z970 91),(R (R Z4833 u26 26) u90 90),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨Z2626,(R Z6600 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z247,Z4044,(R Z7633 u88 88),Z247⟩,⟨(R Z1143 u88 88),(R Z5034 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2159 u46 46),Z6050,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u113 Z2934 113),(R Z6805 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4338 u103 103),(R Z7829 u64 64),(R u1 Z420 1)⟩,⟨(R u29 Z1468 29),Z5333,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2258 60),(R (R Z6234 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3325,(R Z6973 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z599,Z4616,Z599,Z599⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5489,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u104 Z2469 104),Z6424,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3561,(R (R Z7237 u64 64) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,(R (R Z7471 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z999,Z4922,Z999,Z999⟩,⟨Z1957,Z5805,Z1957,Z1957⟩,⟨Z2731,Z6668,Z2731,Z2731⟩⟩,⟨⟨Z292,Z4104,(R Z7670 u88 88),Z292⟩,⟨Z1193,Z5211,Z1193,Z1193⟩,⟨Z2184,Z6086,Z2184,Z2184⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6842,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4416,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u93 Z1498 93),(R Z5374 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2291 u124 124),(R (R Z6294 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3375,Z7018,Z3375,Z3375⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4740,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1763,Z5537,Z1763,Z1763⟩,⟨(R u113 Z2515 113),(R Z6468 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3641,(R (R Z7305 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4790,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,(R (R (R Z5609 u26 26) u90 90) u103 103),Z1827,Z1827⟩,⟨(R u113 Z2552 113),Z6528,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z173,Z3882,(R Z7500 u64 64),Z173⟩,⟨Z1035,(R Z4958 u103 103),Z1035,Z1035⟩,⟨(R u104 Z2071 104),Z5980,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2787,Z6738,Z2787,Z2787⟩⟩,⟨⟨Z332,Z4254,Z7750,Z332⟩,⟨Z1254,Z5259,Z1254,Z1254⟩,⟨Z2221,Z6144,Z2221,Z2221⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6900 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z545,(R (R Z4451 u26 26) u90 90),Z545,Z545⟩,⟨(R u93 Z1581 93),Z5425,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2326 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3458,(R Z7108 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z42 1)⟩,⟨Z932,Z4816,Z932,Z932⟩,⟨Z1854,(R (R Z5636 u26 26) u90 90),Z1854,Z1854⟩,⟨(R u49 Z2589 49),Z6574,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z191,Z4005,(R Z7571 u88 88),Z191⟩,⟨Z1091,(R (R Z4986 u26 26) u90 90),Z1091,Z1091⟩,⟨(R u109 Z2122 109),Z6020,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R (R Z6783 u16 16) u80 80),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4316,Z7785,(R (R Z375 u16 16) u40 40)⟩,⟨(R u91 Z1411 91),Z5316,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u60 Z2245 60),Z6194,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z574,Z4564,Z574,Z574⟩,⟨(R Z1655 u80 80),Z5462,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2397 45),Z6382,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3506,Z7181,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R (R Z7449 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u91 Z980 91),Z4852,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u109 Z1917 109),(R Z5753 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2651 u56 56),Z6638,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4072 u26 26) u90 90),(R Z7643 u88 88),(R u14 Z261 14)⟩,⟨(R Z1147 u88 88),Z5045,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2170,Z6058,Z2170,Z2170⟩,⟨(R u60 Z2947 60),Z6812,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4369 u26 26) u90 90),(R Z7841 u64 64),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),(R (R Z5342 u26 26) u90 90),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2262 60),(R Z6246 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3333,(R (R Z6981 u64 64) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z606,(R Z4644 u103 103),Z606,Z606⟩,⟨Z1733,(R (R Z5510 u26 26) u90 90),Z1733,Z1733⟩,⟨(R Z2484 u80 80),Z6432,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3613,Z7259,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3824,(R (R Z7475 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1003,Z4928,Z1003,Z1003⟩,⟨(R u104 Z1966 104),(R Z5826 u103 103),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2751,Z6680,Z2751,Z2751⟩⟩,⟨⟨(R Z297 u78 78),Z4194,(R (R Z7686 u64 64) u88 88),(R Z297 u78 78)⟩,⟨(R Z1198 u88 88),Z5216,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2188,Z6094,Z2188,Z2188⟩,⟨(R u91 Z3045 91),Z6854,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4430 u26 26) u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5382 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2302 45),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3393,(R Z7036 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z724,Z4744,Z724,Z724⟩,⟨Z1774,Z5553,Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R Z6476 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3649,Z7346,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,Z7386,(R u1 Z5 1)⟩,⟨(R Z750 u13 13),(R (R Z4771 u26 26) u90 90),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1791,Z5572,Z1791,Z1791⟩,⟨(R u49 Z2525 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z158,Z3861,(R (R (R Z7482 u16 16) u64 64) u80 80),Z158⟩,⟨Z1008,Z4938,Z1008,Z1008⟩,⟨Z1990,Z5956,Z1990,Z1990⟩,⟨(R Z2757 u56 56),Z6704,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z308,Z4211,(R Z7704 u64 64),Z308⟩,⟨Z1204,Z5229,Z1204,Z1204⟩,⟨Z2204,Z6106,Z2204,Z2204⟩,⟨(R u60 Z3060 60),Z6871,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z519,(R (R (R Z4440 u26 26) u90 90) u103 103),Z519,Z519⟩,⟨(R u93 Z1528 93),Z5398,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2315 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3424,(R (R Z7071 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R (R Z7416 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z904 u26 26),Z4799,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1838,(R (R (R Z5617 u26 26) u90 90) u103 103),Z1838,Z1838⟩,⟨(R u113 Z2557 113),Z6544,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z178,(R (R Z3923 u26 26) u90 90),(R Z7509 u88 88),Z178⟩,⟨(R Z1040 u88 88),Z4969,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5990,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R Z2810 u56 56),(R (R Z6749 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4263 u26 26) u90 90),Z7757,(R Z348 u103 103)⟩,⟨(R u91 Z1388 91),(R Z5269 u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2229,Z6156,Z2229,Z2229⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z6932 u16 16) u80 80),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u91 Z554 91),Z4516,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1606,(R (R (R Z5435 u26 26) u90 90) u103 103),Z1606,Z1606⟩,⟨(R u109 Z2361 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3467,Z7128,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R (R Z7434 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z958 u27 27),Z4824,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1859,(R Z5717 u103 103),Z1859,Z1859⟩,⟨(R u113 Z2605 113),Z6584,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4015,Z7599,(R u1 Z201 1)⟩,⟨Z1108,Z5007,Z1108,Z1108⟩,⟨Z2146,Z6036,Z2146,Z2146⟩,⟨(R u49 Z2895 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u104 Z383 104),Z4326,(R Z7795 u64 64),(R u104 Z383 104)⟩,⟨(R u60 Z1432 60),Z5321,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2251,Z6210,Z2251,Z2251⟩,⟨(R (R Z3313 u124 124) u127 127),Z6956,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z585,(R Z4589 u103 103),Z585,Z585⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5474,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,(R Z6404 u88 88),Z2435,Z2435⟩,⟨Z3543,(R (R Z7193 u16 16) u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,(R (R Z7455 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z992,Z4866,Z992,Z992⟩,⟨Z1943,(R Z5766 u103 103),Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6654,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z267 14),Z4084,(R Z7654 u88 88),(R u14 Z267 14)⟩,⟨Z1164,Z5198,Z1164,Z1164⟩,⟨Z2176,Z6068,Z2176,Z2176⟩,⟨(R Z2993 u124 124),(R Z6823 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u14 Z466 14),Z4383,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1491 93),Z5364,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2275,Z6266,Z2275,Z2275⟩,⟨Z3351,Z6996,Z3351,Z3351⟩⟩,⟨⟨(R Z614 u80 80),Z4687,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1753,(R (R Z5515 u26 26) u90 90),Z1753,Z1753⟩,⟨(R u113 Z2508 113),(R Z6448 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3619,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R (R Z7400 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z774 u80 80),(R Z4776 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1815,(R (R Z5599 u26 26) u90 90),Z1815,Z1815⟩,⟨(R u49 Z2529 49),Z6500,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z162,Z3874,(R (R (R Z7487 u16 16) u64 64) u80 80),Z162⟩,⟨Z1019,Z4946,Z1019,Z1019⟩,⟨Z1996,Z5964,Z1996,Z1996⟩,⟨(R u120 Z2771 120),(R (R Z6716 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z318,Z4220,(R Z7732 u64 64),Z318⟩,⟨Z1212,(R (R Z5238 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2210,Z6118,Z2210,Z2210⟩,⟨(R u60 Z3067 60),(R Z6882 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4444 u26 26) u90 90),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1555 29),Z5410,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,(R (R Z7076 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R (R Z7421 u16 16) u80 80),Z35⟩,⟨(R Z908 u26 26),Z4804,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1847,(R (R Z5623 u26 26) u90 90),Z1847,Z1847⟩,⟨(R u49 Z2576 49),Z6552,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z184,Z3988,Z7524,Z184⟩,⟨Z1065,Z4973,Z1065,Z1065⟩,⟨(R u45 Z2089 45),Z6004,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2867 120),Z6768,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4280,(R Z7767 u64 64),(R Z352 u103 103)⟩,⟨(R u91 Z1395 91),(R Z5285 u103 103),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2237,Z6178,Z2237,Z2237⟩,⟨Z3205,(R (R Z6936 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨(R u91 Z558 91),Z4529,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5441 u26 26) u90 90),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2384 45),Z6358,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3495,Z7139,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R (R Z7439 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u91 Z967 91),(R (R (R Z4830 u26 26) u90 90) u103 103),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 Z1863 104),(R Z5726 u103 103),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2615 113),Z6592,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4027,(R Z7617 u64 64),(R u65 Z232 65)⟩,⟨Z1138,Z5023,Z1138,Z1138⟩,⟨Z2156,(R (R Z6044 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z6797,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z406,Z4333,Z7821,Z406⟩,⟨(R u91 Z1447 91),Z5329,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨Z2255,Z6220,Z2255,Z2255⟩,⟨Z3320,Z6966,Z3320,Z3320⟩⟩,⟨⟨(R Z591 u16 16),Z4599,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z6414,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3550,(R (R Z7199 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R (R Z7468 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z996,(R Z4876 u103 103),Z996,Z996⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5790 u103 103),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u113 Z2719 113),Z6662,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z285,Z4095,(R Z7667 u88 88),Z285⟩,⟨Z1173,Z5203,Z1173,Z1173⟩,⟨Z2180,Z6080,Z2180,Z2180⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z6838 u64 64),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R Z483 u26 26),Z4396,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u93 Z1495 93),Z5368,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2283,Z6280,Z2283,Z2283⟩,⟨Z3359,(R Z7008 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4736,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1760,Z5533,Z1760,Z1760⟩,⟨(R u113 Z2512 113),(R Z6458 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3635,(R (R Z7300 u16 16) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R (R Z7406 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4786 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,(R (R Z5603 u26 26) u90 90),Z1821,Z1821⟩,⟨(R u113 Z2549 113),Z6518,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z166,Z3879,Z7492,Z166⟩,⟨Z1029,(R (R Z4953 u26 26) u90 90),Z1029,Z1029⟩,⟨(R Z2002 u40 40),Z5974,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u120 Z2776 120),Z6725,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z328,Z4232,(R Z7740 u64 64),Z328⟩,⟨(R Z1223 u56 56),(R (R Z5242 u26 26) u90 90),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2218,Z6134,Z2218,Z2218⟩,⟨(R (R u60 Z3075 60) u64 64),Z6892,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4448 u26 26) u90 90),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5422,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2323 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3454,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u1 Z39 1)⟩,⟨Z928,Z4811,Z928,Z928⟩,⟨(R u104 Z1851 104),(R (R (R Z5630 u26 26) u90 90) u103 103),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2586 49),Z6564,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z188,(R (R Z3998 u26 26) u90 90),(R Z7551 u64 64),Z188⟩,⟨(R u93 Z1082 93),(R (R (R Z4983 u26 26) u90 90) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2115 109),Z6012,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (R Z6780 u16 16) u80 80),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z359,Z4293,Z7780,Z359⟩,⟨(R u91 Z1408 91),Z5305,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2241,(R Z6188 u88 88),Z2241,Z2241⟩,⟨Z3209,(R (R Z6941 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z568,Z4556,Z568,Z568⟩,⟨Z1645,Z5457,Z1645,Z1645⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6368,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3501,(R Z7169 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R (R Z7444 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u91 Z971 91),(R (R Z4836 u26 26) u90 90),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u45 Z1873 45),Z5738,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2628,Z6630,Z2628,Z2628⟩⟩,⟨⟨(R u14 Z249 14),Z4064,(R Z7637 u88 88),(R u14 Z249 14)⟩,⟨(R Z1144 u88 88),Z5036,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2164,Z6052,Z2164,Z2164⟩,⟨(R u113 Z2939 113),Z6807,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4340 u103 103),Z7830,(R u1 Z421 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5335,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u60 Z2259 60),(R (R Z6236 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3327,(R Z6975 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z600,(R Z4623 u103 103),Z600,Z600⟩,⟨Z1712,Z5494,Z1712,Z1712⟩,⟨(R u104 Z2472 104),Z6426,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3589,Z7241,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,(R (R Z7472 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1000,Z4923,Z1000,Z1000⟩,⟨(R u104 Z1961 104),Z5809,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2734,(R Z6672 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z294 u78 78),Z4114,(R (R Z7672 u64 64) u88 88),(R Z294 u78 78)⟩,⟨(R Z1195 u88 88),Z5212,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2185,Z6088,Z2185,Z2185⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6847 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4425 u26 26) u90 90),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1499 93),Z5375,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2292 u124 124),(R (R Z6296 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3378,(R Z7021 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4741,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1765,Z5540,Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R Z6470 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3642,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4791 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,(R (R Z5610 u26 26) u90 90),Z1828,Z1828⟩,⟨(R u113 Z2553 113),(R Z6532 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z174,Z3883,(R Z7501 u88 88),Z174⟩,⟨(R Z1036 u88 88),Z4960,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5982 u88 88),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u63 Z2801 63),Z6741,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z334,Z4256,Z7751,Z334⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5260 u103 103),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2222,Z6146,Z2222,Z2222⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6903,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4452 u26 26) u90 90),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1582 93),Z5426,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2328 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3460,(R Z7111 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z43 1)⟩,⟨(R Z933 u90 90),Z4817,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u104 Z1855 104),(R (R Z5638 u26 26) u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2591 49),Z6576,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z192,Z4006,(R Z7572 u88 88),Z192⟩,⟨Z1095,(R (R Z4989 u26 26) u90 90),Z1095,Z1095⟩,⟨Z2133,Z6024,Z2133,Z2133⟩,⟨(R u120 (R u104 Z2880 104) 120),(R (R Z6784 u16 16) u80 80),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4317 u26 26) u90 90),(R Z7786 u64 64),(R (R Z377 u16 16) u40 40)⟩,⟨(R u91 Z1412 91),Z5317,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2247,Z6196,Z2247,Z2247⟩,⟨(R u120 Z3304 120),Z6948,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z575,Z4567,Z575,Z575⟩,⟨(R (R Z1656 u80 80) u88 88),Z5464,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6384,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3521,(R (R Z7189 u16 16) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,(R (R Z7450 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z985,Z4854,Z985,Z985⟩,⟨(R Z1920 u103 103),Z5754,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2661 120),Z6640,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u14 Z262 14),Z4077,(R Z7645 u88 88),(R u14 Z262 14)⟩,⟨Z1148,Z5193,Z1148,Z1148⟩,⟨Z2171,Z6060,Z2171,Z2171⟩,⟨(R u60 Z2957 60),(R Z6817 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4370 u26 26) u90 90),(R Z7842 u64 64),(R u65 Z447 65)⟩,⟨(R u93 Z1487 93),(R (R Z5345 u26 26) u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2264,Z6252,Z2264,Z2264⟩,⟨Z3335,Z6987,Z3335,Z3335⟩⟩,⟨⟨Z607,Z4651,Z607,Z607⟩,⟨Z1735,(R (R Z5511 u26 26) u90 90),Z1735,Z1735⟩,⟨(R u49 Z2495 49),Z6434,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3614,Z7275,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R (R Z7476 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1004,(R Z4929 u103 103),Z1004,Z1004⟩,⟨Z1968,(R Z5830 u103 103),Z1968,Z1968⟩,⟨Z2752,(R Z6688 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R Z298 u78 78),Z4196,(R (R Z7687 u64 64) u88 88),(R Z298 u78 78)⟩,⟨(R Z1199 u88 88),Z5217,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2189,Z6096,Z2189,Z2189⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6855 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4432 u26 26) u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u29 Z1504 29),Z5384,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2303 45),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3395,(R (R Z7038 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4749,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1782,Z5554,Z1782,Z1782⟩,⟨(R u113 Z2521 113),(R Z6478 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3651,Z7364,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,Z7395,(R u1 Z8 1)⟩,⟨(R Z771 u80 80),Z4773,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1812 u103 103),Z5575,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2526 49),Z6494,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z159,Z3866,(R (R Z7484 u16 16) u80 80),Z159⟩,⟨Z1009,(R (R Z4939 u26 26) u90 90),Z1009,Z1009⟩,⟨Z1993,Z5958,Z1993,Z1993⟩,⟨(R u120 Z2762 120),(R Z6708 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z309,Z4212,Z7712,Z309⟩,⟨Z1206,Z5230,Z1206,Z1206⟩,⟨Z2205,(R (R Z6110 u16 16) u80 80),Z2205,Z2205⟩,⟨(R u60 Z3061 60),Z6872,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z525,(R (R Z4441 u26 26) u90 90),Z525,Z525⟩,⟨(R u93 Z1530 93),Z5401,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2316 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3427,(R (R Z7072 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R (R Z7417 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z905 u26 26),(R (R Z4800 u26 26) u90 90),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R Z1840 u40 40),(R (R Z5618 u26 26) u90 90),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2558 113),Z6546,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z179,Z3975,(R (R Z7511 u64 64) u88 88),Z179⟩,⟨(R Z1041 u88 88),Z4970,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 (R Z2078 u103 103) 104),Z5992,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u120 Z2817 120),Z6753,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4264 u26 26) u90 90),(R Z7758 u64 64),(R Z349 u103 103)⟩,⟨(R u91 Z1389 91),Z5275,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2232,(R Z6166 u64 64),Z2232,Z2232⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z6933 u16 16) u80 80),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u91 Z555 91),Z4519,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1611,(R (R Z5436 u26 26) u90 90),Z1611,Z1611⟩,⟨(R u109 Z2363 109),Z6350,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3488,Z7130,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R (R Z7435 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z959,(R (R Z4827 u26 26) u90 90),Z959,Z959⟩,⟨Z1860,Z5719,Z1860,Z1860⟩,⟨(R u113 Z2612 113),Z6586,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4016,Z7612,(R u1 Z207 1)⟩,⟨Z1111,Z5010,Z1111,Z1111⟩,⟨Z2150,Z6038,Z2150,Z2150⟩,⟨(R u49 Z2901 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u104 Z386 104),Z4328,Z7818,(R u104 Z386 104)⟩,⟨(R u60 Z1433 60),Z5322,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2252 60),Z6212,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3317,(R Z6958 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z587 u16 16),(R Z4591 u103 103),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5475,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2456 u40 40) u46 46) u64 64),Z6408,(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,⟨Z3545,(R (R Z7195 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3800,(R (R Z7458 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z993,(R Z4868 u103 103),Z993,Z993⟩,⟨(R (R Z1945 u40 40) u46 46),Z5768,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u49 Z2693 49),Z6656,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z270,Z4087,(R Z7655 u88 88),Z270⟩,⟨Z1167,Z5199,Z1167,Z1167⟩,⟨Z2177,Z6074,Z2177,Z2177⟩,⟨(R (R Z2994 u90 90) u124 124),(R (R Z6828 u64 64) u88 88),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R u14 Z470 14),Z4384,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u93 Z1492 93),(R Z5365 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2277,Z6270,Z2277,Z2277⟩,⟨Z3352,(R Z7000 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z615,Z4688,Z615,Z615⟩,⟨Z1755,(R (R Z5516 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z6452 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3620,(R (R Z7296 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3679,(R (R Z7401 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z776,Z4777,Z776,Z776⟩,⟨(R Z1817 u103 103),(R (R (R Z5600 u26 26) u90 90) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),Z6508,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z163,Z3875,(R (R (R Z7488 u16 16) u64 64) u80 80),Z163⟩,⟨Z1023,Z4947,Z1023,Z1023⟩,⟨(R Z1998 u40 40),Z5968,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u120 Z2773 120),Z6721,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z319,(R Z4224 u103 103),Z7734,Z319⟩,⟨Z1213,(R (R (R Z5239 u26 26) u90 90) u103 103),Z1213,Z1213⟩,⟨Z2211,Z6120,Z2211,Z2211⟩,⟨(R u60 Z3068 60),(R (R Z6886 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z537 u27 27),(R (R Z4445 u26 26) u90 90),(R Z537 u27 27),(R Z537 u27 27)⟩,⟨(R u29 Z1556 29),(R (R Z5418 u26 26) u90 90),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2320 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3439,(R (R Z7077 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z921,(R Z4805 u103 103),Z921,Z921⟩,⟨Z1848,(R (R (R Z5625 u26 26) u90 90) u103 103),Z1848,Z1848⟩,⟨(R u49 Z2577 49),Z6554,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z185,Z3990,Z7533,Z185⟩,⟨(R u93 Z1070 93),(R (R Z4980 u26 26) u90 90),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2096 45),Z6006,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 Z2868 120),Z6772,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z353,(R Z4281 u103 103),Z7776,Z353⟩,⟨(R u91 Z1396 91),(R Z5286 u103 103),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2238,Z6182,Z2238,Z2238⟩,⟨Z3206,(R (R Z6937 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z560,Z4531,Z560,Z560⟩,⟨(R (R Z1630 u16 16) u64 64),Z5454,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6362,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3496,Z7152,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R (R Z7441 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z968,(R (R Z4831 u26 26) u90 90),Z968,Z968⟩,⟨Z1864,(R Z5727 u103 103),Z1864,Z1864⟩,⟨(R u113 Z2616 113),Z6594,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4028,(R Z7622 u64 64),(R u65 Z233 65)⟩,⟨Z1140,(R Z5029 u103 103),Z1140,Z1140⟩,⟨(R Z2157 u46 46),Z6046,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u113 Z2928 113),Z6799,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4334,(R Z7822 u64 64),(R u1 Z408 1)⟩,⟨Z1456,Z5330,Z1456,Z1456⟩,⟨(R u60 Z2256 60),Z6224,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3321,(R Z6970 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z593,Z4602,Z593,Z593⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5483 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),Z6416,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3551,(R (R Z7200 u16 16) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R (R Z7469 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z997,(R Z4881 u103 103),Z997,Z997⟩,⟨(R u104 Z1951 104),(R Z5791 u103 103),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2720 113),Z6664,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z286,Z4096,(R Z7668 u88 88),Z286⟩,⟨Z1186,Z5208,Z1186,Z1186⟩,⟨Z2182,Z6082,Z2182,Z2182⟩,⟨Z2999,Z6839,Z2999,Z2999⟩⟩,⟨⟨Z489,Z4399,Z489,Z489⟩,⟨(R u93 Z1496 93),Z5371,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2286,Z6282,Z2286,Z2286⟩,⟨Z3372,Z7016,Z3372,Z3372⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4737,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1761,Z5535,Z1761,Z1761⟩,⟨(R u113 Z2513 113),(R Z6460 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3637,(R (R Z7301 u16 16) u80 80),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,(R (R Z7408 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4788,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1822,(R (R Z5606 u26 26) u90 90),Z1822,Z1822⟩,⟨(R u113 Z2550 113),Z6520,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z167,Z3880,Z7494,Z167⟩,⟨Z1030,Z4955,Z1030,Z1030⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5976,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z2780,(R Z6730 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z329,Z4247,Z7748,Z329⟩,⟨(R Z1224 u56 56),(R (R Z5245 u26 26) u90 90),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2219,Z6136,Z2219,Z2219⟩,⟨(R (R u60 Z3077 60) u64 64),Z6894,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z543,(R (R Z4449 u26 26) u90 90),Z543,Z543⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5423 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2324 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3455,Z7100,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u1 Z40 1)⟩,⟨(R Z930 u90 90),(R (R Z4813 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1852,(R (R Z5632 u26 26) u90 90),Z1852,Z1852⟩,⟨(R u49 Z2587 49),(R Z6566 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z189,(R (R Z3999 u26 26) u90 90),(R Z7556 u64 64),Z189⟩,⟨(R u93 Z1083 93),(R (R Z4984 u26 26) u90 90),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2116 109),Z6014,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 (R u104 Z2874 104) 120),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z365,Z4308,(R Z7781 u64 64),Z365⟩,⟨(R u91 Z1409 91),Z5313,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2242,Z6190,Z2242,Z2242⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6943 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z569,(R Z4559 u103 103),Z569,Z569⟩,⟨(R (R Z1653 u80 80) u88 88),Z5458,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2395 45),Z6374,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3503,(R (R Z7173 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z87,Z3769,(R (R Z7446 u16 16) u80 80),Z87⟩,⟨Z972,Z4850,Z972,Z972⟩,⟨Z1894,Z5741,Z1894,Z1894⟩,⟨(R u60 Z2637 60),Z6632,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u14 Z255 14),Z4065,(R Z7638 u88 88),(R u14 Z255 14)⟩,⟨(R Z1145 u88 88),Z5037,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2165,(R Z6054 u88 88),Z2165,Z2165⟩,⟨Z2942,Z6809,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),Z4347,(R Z7831 u64 64),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),Z5338,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2260,Z6238,Z2260,Z2260⟩,⟨Z3328,(R Z6976 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z601,(R Z4627 u103 103),Z601,Z601⟩,⟨Z1723,Z5497,Z1723,Z1723⟩,⟨(R u104 Z2475 104),Z6428,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3591,Z7248,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z1001,(R (R Z4924 u26 26) u90 90),Z1001,Z1001⟩,⟨(R u104 Z1962 104),(R Z5817 u103 103),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2742,Z6674,Z2742,Z2742⟩⟩,⟨⟨(R Z295 u78 78),Z4115,(R (R Z7677 u64 64) u88 88),(R Z295 u78 78)⟩,⟨(R Z1196 u88 88),Z5213,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2186,Z6090,Z2186,Z2186⟩,⟨(R u63 Z3016 63),Z6849,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4426 u26 26) u90 90),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1500,Z5376,Z1500,Z1500⟩,⟨(R Z2293 u124 124),(R (R Z6298 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3385,(R Z7026 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4742,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1770,Z5542,Z1770,Z1770⟩,⟨(R u113 Z2517 113),(R Z6472 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3644,(R Z7340 u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3704,(R (R Z7412 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4793,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1832,(R (R Z5611 u26 26) u90 90),Z1832,Z1832⟩,⟨(R u113 Z2554 113),Z6534,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z175,Z3884,(R Z7503 u88 88),Z175⟩,⟨(R Z1037 u88 88),Z4964,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5984 u88 88),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u63 Z2804 63),Z6742,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z340,Z4260,Z7752,Z340⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5262,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2223,Z6148,Z2223,Z2223⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6916 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4462 u26 26) u90 90),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5432 u26 26) u90 90),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u109 Z2356 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3462,(R Z7113 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u1 Z44 1)⟩,⟨(R Z934 u90 90),(R Z4818 u103 103),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u104 Z1856 104),(R (R Z5641 u26 26) u90 90),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2602 113),Z6578,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z193,Z4007,(R (R Z7577 u64 64) u88 88),Z193⟩,⟨Z1098,Z5003,Z1098,Z1098⟩,⟨Z2136,(R Z6028 u64 64),Z2136,Z2136⟩,⟨(R u120 (R u104 Z2883 104) 120),(R (R Z6786 u16 16) u80 80),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4318 u26 26) u90 90),(R Z7790 u64 64),(R (R Z378 u16 16) u40 40)⟩,⟨Z1413,Z5318,Z1413,Z1413⟩,⟨(R u60 Z2248 60),Z6198,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u120 Z3305 120),Z6949,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z579,Z4568,Z579,Z579⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5465 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2409 109),Z6386,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3533,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R (R Z7451 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z989,Z4859,Z989,Z989⟩,⟨Z1924,Z5756,Z1924,Z1924⟩,⟨(R u120 Z2667 120),Z6644,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z263,Z4079,(R Z7646 u88 88),Z263⟩,⟨Z1154,Z5194,Z1154,Z1154⟩,⟨Z2173,Z6062,Z2173,Z2173⟩,⟨(R u60 Z2958 60),(R Z6819 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z455,(R (R Z4372 u26 26) u90 90),(R Z7852 u64 64),Z455⟩,⟨(R u93 Z1488 93),(R (R Z5346 u26 26) u90 90),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2269,Z6254,Z2269,Z2269⟩,⟨Z3337,Z6992,Z3337,Z3337⟩⟩,⟨⟨Z611,Z4652,Z611,Z611⟩,⟨Z1736,(R (R Z5512 u26 26) u90 90),Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z6436,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3615,(R Z7277 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R (R Z7477 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1005,Z4930,Z1005,Z1005⟩,⟨Z1969,Z5838,Z1969,Z1969⟩,⟨Z2754,Z6692,Z2754,Z2754⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4202 u26 26) u90 90),Z7691,(R Z299 u78 78)⟩,⟨Z1200,(R (R Z5222 u26 26) u90 90),Z1200,Z1200⟩,⟨Z2197,(R Z6098 u64 64),Z2197,Z2197⟩,⟨(R u60 Z3054 60),Z6863,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z512,(R (R Z4434 u26 26) u90 90),Z512,Z512⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5385,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z6306 u16 16) u80 80),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3412,(R (R Z7068 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4768,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1783,(R Z5559 u103 103),Z1783,Z1783⟩,⟨Z2522,(R Z6480 u88 88),Z2522,Z2522⟩,⟨Z3653,Z7367,Z3653,Z3653⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33447 ok33447)
