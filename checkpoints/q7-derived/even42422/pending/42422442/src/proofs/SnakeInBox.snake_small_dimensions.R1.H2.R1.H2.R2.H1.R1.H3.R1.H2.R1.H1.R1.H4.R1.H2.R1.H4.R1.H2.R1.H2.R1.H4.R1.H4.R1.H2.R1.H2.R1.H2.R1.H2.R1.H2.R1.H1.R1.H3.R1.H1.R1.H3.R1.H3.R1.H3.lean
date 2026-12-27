import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s25358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117653516156995) (lf 57349) (lf 57349)) (node (lf 11611234443) (lf 9298059827641410191404) (lf 11611234443) (lf 11611234443)) (node (lf 16309182611) (lf 1153029265873731592) (lf 16309182611) (lf 16309182611)) (lf 2056427)) (node (node (lf 84122371432581) (lf 7379508356586416799760) (lf 84122371432581) (lf 84122371432581)) (node (lf 16308936883) (lf 1008916274136842312) (lf 16308936883) (lf 16308936883)) (node (lf 1826971) (lf 14497022040) (lf 1826971) (lf 1826971)) (lf 3457325)) (node (node (lf 9731948684) (lf 1008889885857775640) (lf 9731948684) (lf 9731948684)) (node (lf 12953559213) (lf 1130531059751780372) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 891820483728162884) (lf 7047258181) (lf 7047258181)) (lf 3449251)) (node (node (lf 972878684850667656) (lf 864785690750451742) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 57730333810761) (lf 1130522266879852612) (lf 57730333810761) (lf 57730333810761)) (lf 1135037413930598572) (lf 85767007789084))) (node (node (node (lf 1597587) (lf 1135030259721961539) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 864786791067549742) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269854576788) (lf 1153011673955860492) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 25636487262)) (node (node (lf 13624270987) (lf 9298167898639304491024) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 16845438984) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101304989) (lf 127556637229126) (lf 15101304989) (lf 15101304989)) (lf 3408193)) (node (node (lf 10182836929063844724740) (lf 1008892084880654364) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 140750441922748) (lf 655387) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 1071984262045827152) (lf 7047274567) (lf 7047274567)) (lf 3539327)) (node (node (lf 8117414155484147122316) (lf 98961147199518) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8560262138234951729288) (lf 138004279394384) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7584211049) (lf 117660831105054))) (node (node (node (lf 11074117765) (lf 6346382602065745772560) (lf 11074117765) (lf 11074117765)) (node (lf 105015105872015) (lf 7379562419573154644020) (lf 105015105872015) (lf 105015105872015)) (node (lf 53332287348809) (lf 1071934784022380558) (lf 53332287348809) (lf 53332287348809)) (lf 3260675)) (node (node (lf 95118293049477) (lf 1008889885857398808) (lf 95118293049477) (lf 95118293049477)) (node (lf 105565532881048) (lf 1130537656016338952) (lf 105565532881048) (lf 105565532881048)) (node (lf 12986944728738600517712) (lf 134156257230956) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490125)) (node (node (lf 6641530511650192507012) (lf 7895990175650529263644) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11953940559313576148996) (lf 891802896575283236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 860233) (lf 1008913528579162128)) (node (node (lf 125906229502117) (lf 131948912148510) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114897932) (lf 76974940848136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7852679251) (lf 1080958476085461027))) (node (node (node (lf 11208302727) (lf 1134986279256309776) (lf 11208302727) (lf 11208302727)) (node (lf 7583834159) (lf 900825483691229248) (lf 7583834159) (lf 7583834159)) (node (lf 123709622395033) (lf 118758262374436) (lf 123709622395033) (lf 123709622395033)) (lf 3408153)) (node (node (lf 11745222791) (lf 9297942723055982067736) (lf 11745222791) (lf 11745222791)) (node (lf 1400987) (lf 1130531059214909452) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 140753998479396) (lf 1892581) (lf 1892581)) (lf 3490145)) (node (node (lf 48929945329673) (lf 900805692481929244) (lf 48929945329673) (lf 48929945329673)) (node (lf 8486466154191170060422) (lf 1062940781927301158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68727060930605) (lf 107212584878104)) (node (node (lf 1035923583015338118) (lf 7379508371979579588652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192781) (lf 7969732104954111623176) (lf 62128917192781) (lf 62128917192781)) (lf 16980549813) (lf 1008913530995081268)))) (node (node (node (node (lf 1106053) (lf 123158389325900) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 1135001672419475500) (lf 1417261) (lf 1417261)) (node (lf 16443482329) (lf 8560262102494514708488) (lf 16443482329) (lf 16443482329)) (lf 1711436585662906428)) (node (node (lf 684626317392527492) (lf 864770298393133072) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11363464594523139899412) (lf 8855401035659521736776) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 2056395) (lf 16376070260) (lf 2056395) (lf 2056395)) (lf 3506485)) (node (node (lf 5570207763) (lf 8855401009271242670104) (lf 5570207763) (lf 5570207763)) (node (lf 12685058205) (lf 1044920335768289302) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 1062957271447371844) (lf 6778560549) (lf 6778560549)) (lf 3375485)) (node (node (lf 1286299) (lf 1008900880973791262) (lf 1286299) (lf 1286299)) (node (lf 128106595147973) (lf 1071964473856475204) (lf 128106595147973) (lf 128106595147973)) (lf 13503521126143666995246) (lf 1008892084880957468))) (node (node (node (lf 1409359877) (lf 684626310210977808) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763674252) (lf 900815588086579246) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103366625961301253300994070) (lf 9002893890470824935436) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 141304224555201)) (node (node (lf 24740957921293) (lf 6641530511643681980440) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002839869819446395028) (lf 101165472743432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826911) (lf 15570108496) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 10268876947) (lf 6641602571436743295004) (lf 10268876947) (lf 10268876947)) (node (lf 565315) (lf 15570526312) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 140753999036520) (lf 16577798375) (lf 16577798375)) (lf 878287698908119056)) (node (node (lf 1288081172555055118) (lf 1135006070465789982) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1925323) (lf 16846340176) (lf 1925323) (lf 1925323)) (lf 7584194641) (lf 131954482479134))) (node (node (node (lf 13221798021) (lf 7379400270195359711248) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260774) (lf 900818886621462580) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510288969) (lf 17181081620) (lf 6510288969) (lf 6510288969)) (lf 3449251)) (node (node (lf 774704907479523466) (lf 6641602569237720039448) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1564861) (lf 1130481581190922252) (lf 1564861) (lf 1564861)) (node (lf 1585320401323098192) (lf 17181818990) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3244369)) (node (node (lf 5838675991) (lf 7379508363183486566428) (lf 5838675991) (lf 5838675991)) (node (lf 1026930679425286276) (lf 1071946881670430756) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 131957033582820) (lf 83567380250648)) (node (node (lf 1026919682161262724) (lf 1135024762163740702) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14966907023) (lf 82472499068936) (lf 14966907023) (lf 14966907023)) (lf 16577880243) (lf 900827139535339566))) (node (node (node (lf 13355835527) (lf 7379472327789397770256) (lf 13355835527) (lf 13355835527)) (node (lf 925741) (lf 9298059838636526469184) (lf 925741) (lf 925741)) (node (lf 761931) (lf 17181212708) (lf 761931) (lf 761931)) (lf 3391773)) (node (node (lf 1140973581) (lf 8855247886883911794712) (lf 1140973581) (lf 1140973581)) (node (lf 1548349) (lf 10403037198) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 135252279607334) (lf 1876131) (lf 1876131)) (lf 3342691)) (node (node (lf 84122774184073) (lf 963856087936237596) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729259987013) (lf 138005219426342) (lf 57729259987013) (lf 57729259987013)) (lf 110016824881924623630630988) (lf 1008889885857701912)) (node (node (lf 319497) (lf 8855247897879028072492) (lf 319497) (lf 319497)) (node (lf 53331750363153) (lf 7305658325498614562824) (lf 53331750363153) (lf 53331750363153)) (lf 16577872102) (lf 963877535526600768)))) (node (node (node (node (lf 1597573) (lf 1008923970718318659) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 9298167914032467279916) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443449493) (lf 78074720927756) (lf 16443449493) (lf 16443449493)) (lf 141304224653533)) (node (node (lf 900803498022609030) (lf 900799095412162576) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 101716973740197) (lf 1080981565829988428) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510321741) (lf 13153992772) (lf 6510321741) (lf 6510321741)) (lf 3506487)) (node (node (lf 12013723795) (lf 9298239960631389061144) (lf 12013723795) (lf 12013723795)) (node (lf 16980091037) (lf 16845684774) (lf 16980091037) (lf 16980091037)) (node (lf 15638241445) (lf 1044943972181082182) (lf 15638241445) (lf 15638241445)) (lf 3473789)) (node (node (lf 10478020865789331144716) (lf 864786790262095902) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 128106595147913) (lf 1130522267014070342) (lf 128106595147913) (lf 128106595147913)) (lf 16040943791) (lf 94562496643102))) (node (node (node (lf 4630618117) (lf 7084234350616960499728) (lf 4630618117) (lf 4630618117)) (node (lf 7449468971) (lf 963865983540887598) (lf 7449468971) (lf 7449468971)) (node (lf 135804250415303) (lf 140746884251660) (lf 135804250415303) (lf 135804250415303)) (lf 141304157438144)) (node (node (lf 42333143932933) (lf 8855139800492854706200) (lf 42333143932933) (lf 42333143932933)) (node (lf 20804157478) (lf 1130512367248523272) (lf 20804157478) (lf 20804157478)) (node (lf 778327) (lf 2097232) (lf 778327) (lf 778327)) (lf 3293509)) (node (node (lf 99516339658901) (lf 7895981168451274506268) (lf 99516339658901) (lf 99516339658901)) (node (lf 1614019) (lf 15973179502) (lf 1614019) (lf 1614019)) (lf 16040911047) (lf 878300893047848976)) (node (node (lf 1351843) (lf 1008911876090232862) (lf 1351843) (lf 1351843)) (node (lf 44535388872717) (lf 1130533264412213352) (lf 44535388872717) (lf 44535388872717)) (lf 141303419363561) (lf 810742494416699427))) (node (node (node (lf 4764803079) (lf 9297861653864642740240) (lf 4764803079) (lf 4764803079)) (node (lf 385069) (lf 1008905279020564532) (lf 385069) (lf 385069)) (node (lf 15101272279) (lf 12349259798) (lf 15101272279) (lf 15101272279)) (lf 3211529)) (node (node (lf 25840603766799) (lf 8264916047727113371672) (lf 25840603766799) (lf 25840603766799)) (node (lf 2056381) (lf 1130494775330652172) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942040) (lf 828753601907441700) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490135)) (node (node (lf 118207768879239) (lf 8855247889082935050268) (lf 118207768879239) (lf 118207768879239)) (node (lf 12027736542807803314182) (lf 882796796832153638) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7449976939) (lf 878296495538143256)) (node (node (lf 319495) (lf 6641611587432091074604) (lf 319495) (lf 319495)) (node (lf 122059348295822) (lf 91268592222216) (lf 122059348295822) (lf 122059348295822)) (lf 7852679221) (lf 1008913530592428078))) (node (node (node (lf 1122313) (lf 9297933711458680799248) (lf 1122313) (lf 1122313)) (node (lf 532497) (lf 1135012667535753280) (lf 532497) (lf 532497)) (node (lf 1827037) (lf 127554489745446) (lf 1827037) (lf 1827037)) (lf 3359007)) (node (node (lf 5435957263) (lf 8265006119719660945432) (lf 5435957263) (lf 5435957263)) (node (lf 8389140541) (lf 1044920335231418382) (lf 8389140541) (lf 8389140541)) (node (lf 1892515) (lf 1108013062822887462) (lf 1892515) (lf 1892515)) (lf 3342701)) (node (node (lf 119309428007063) (lf 8265105201110486532124) (lf 119309428007063) (lf 119309428007063)) (node (lf 44535120453641) (lf 127555698122856) (lf 44535120453641) (lf 44535120453641)) (lf 139104127639725) (lf 1135014318682636312)) (node (node (lf 860197) (lf 7896071249239915102252) (lf 860197) (lf 860197)) (node (lf 12396716465226405969936) (lf 9002758780282980319240) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 7852597337) (lf 1135012667535679552)))) (node (node (node (node (lf 1597575) (lf 1135024766928781398) (lf 1597575) (lf 1597575)) (node (lf 90673421238057828838834188) (lf 810743595539005486) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990910679371776148) (lf 118756651761676) (lf 990910679371776148) (lf 990910679371776148)) (lf 9335178535360133824700)) (node (node (lf 9597722763) (lf 1008885487811264528) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447573) (lf 9298167937122211463254) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241755165) (lf 16510386244) (lf 6241755165) (lf 6241755165)) (lf 3506491)) (node (node (lf 29139004465171) (lf 864776894657314844) (lf 29139004465171) (lf 29139004465171)) (node (lf 21475369020) (lf 16845930564) (lf 21475369020) (lf 21475369020)) (node (lf 16443547845) (lf 1062968266563715152) (lf 16443547845) (lf 16443547845)) (lf 3383707)) (node (node (lf 846763051944411276) (lf 1008901980485435422) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 128107668906121) (lf 140754334302278) (lf 128107668906121) (lf 128107668906121)) (lf 62129856946281) (lf 107215269134366))) (node (node (node (lf 10000343173) (lf 8264825971336519286800) (lf 10000343173) (lf 10000343173)) (node (lf 25841409253391) (lf 8265105211006091182126) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076770979996205891734) (lf 9530114062) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162371)) (node (node (lf 95118293049483) (lf 864774695634059288) (lf 95118293049483) (lf 95118293049483)) (node (lf 12886417588) (lf 1044920334828765192) (lf 12886417588) (lf 12886417588)) (node (lf 1843423) (lf 129757942218856) (lf 1843423) (lf 1843423)) (lf 3227975)) (node (node (lf 12147957909) (lf 6641611578635998052380) (lf 12147957909) (lf 12147957909)) (node (lf 1613893) (lf 2097307) (lf 1613893) (lf 1613893)) (lf 15503777959) (lf 89619861962768)) (node (node (lf 1351717) (lf 1008916274136809502) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 138005219967080) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507124990184) (lf 107213927055404))) (node (node (node (lf 4764917767) (lf 864770297587548176) (lf 4764917767) (lf 4764917767)) (node (lf 532527) (lf 8855401024664405458996) (lf 532527) (lf 532527)) (node (lf 119311441666201) (lf 135252279476246) (lf 119311441666201) (lf 119311441666201)) (lf 3244303)) (node (node (lf 96216999387271) (lf 7379481339386699038744) (lf 96216999387271) (lf 96216999387271)) (node (lf 2056383) (lf 891797947766325260) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 1044936279626416164) (lf 843877) (lf 843877)) (lf 3318163)) (node (node (lf 117657878806662) (lf 7896071240443822080028) (lf 117657878806662) (lf 117657878806662)) (node (lf 13490512007) (lf 137999850012710) (lf 13490512007) (lf 13490512007)) (lf 9224444023324234301610) (lf 900803493190197272)) (node (node (lf 95668720124038) (lf 7895990184446622285868) (lf 95668720124038) (lf 95668720124038)) (node (lf 1071978770662473870) (lf 127552476479496) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 139104664576181) (lf 900818886352863267))) (node (node (node (lf 79791760533807327459983364) (lf 783705505100316688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1466419) (lf 8855446067257749012544) (lf 1466419) (lf 1466419)) (node (lf 1810587) (lf 17181229094) (lf 1810587) (lf 1810587)) (lf 3522847)) (node (node (lf 5435957257) (lf 7896107267041817853976) (lf 5435957257) (lf 5435957257)) (node (lf 4094009373) (lf 747682760227078164) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 1044942878038360132) (lf 1990819) (lf 1990819)) (lf 3252619)) (node (node (lf 119309428007049) (lf 9298167905236374257692) (lf 119309428007049) (lf 119309428007049)) (node (lf 57729796874309) (lf 891820488761327684) (lf 57729796874309) (lf 57729796874309)) (lf 139104127590573) (lf 878297595318222876)) (node (node (lf 3154485291) (lf 900814488574951468) (lf 3154485291) (lf 3154485291)) (node (lf 1990867) (lf 891813890416492552) (lf 1990867) (lf 1990867)) (lf 25233784920) (lf 1008916280780783688))))) (node (node (node (node (node (lf 90117) (lf 117660831105100) (lf 90117) (lf 90117)) (node (lf 15772000427) (lf 963864884029259820) (lf 15772000427) (lf 15772000427)) (node (lf 16443449555) (lf 891787498379329544) (lf 16443449555) (lf 16443449555)) (lf 2072701)) (node (node (lf 110510650499205) (lf 810727102864588816) (lf 110510650499205) (lf 110510650499205)) (node (lf 16308920467) (lf 1080973869248512072) (lf 16308920467) (lf 16308920467)) (node (lf 1728715) (lf 15570763880) (lf 1728715) (lf 1728715)) (lf 3375413)) (node (node (lf 9731948680) (lf 1080947480969445400) (lf 9731948680) (lf 9731948680)) (node (lf 12953559197) (lf 10403102742) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 1153030369411907652) (lf 7315693637) (lf 7315693637)) (lf 3539321)) (node (node (lf 972878684850651272) (lf 900814488306286622) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57729796874249) (lf 1044942876092203076) (lf 57729796874249) (lf 57729796874249)) (lf 1135039063399366828) (lf 107212853313564))) (node (node (node (lf 7158066364012550996100) (lf 1135030264486920288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 7896071250339426730030) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 8560036924712169029644) (lf 1761367) (lf 1761367)) (lf 25636487262)) (node (node (lf 7453250302387237781643) (lf 702645106767003672) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 738675560167014408) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2072797) (lf 16510402630) (lf 2072797) (lf 2072797)) (lf 3440961)) (node (node (lf 10182836931263069331460) (lf 1080949679992324124) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 140750441922744) (lf 1269840) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927751) (lf 140753058463824) (lf 7449927751) (lf 7449927751)) (lf 109964249595939)) (node (node (lf 1288046537603203086) (lf 963869282075574302) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1044953874296258696) (lf 129752774836304) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7584211025) (lf 123151745310750))) (node (node (node (lf 13221601413) (lf 6420169578360718196752) (lf 13221601413) (lf 13221601413)) (node (lf 131404458746023) (lf 864790089602433076) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510288983) (lf 12349243412) (lf 6510288983) (lf 6510288983)) (lf 3326211)) (node (node (lf 6346382602072256233604) (lf 1080947480969068568) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 499763) (lf 138005219180552) (lf 499763) (lf 499763)) (node (lf 1585320401457348696) (lf 16510713964) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3539277)) (node (node (lf 1237015) (lf 8264925057125391384604) (lf 1237015) (lf 1237015)) (node (lf 11953940561512599404548) (lf 1130512369127571492) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 132506789404873) (lf 1080971122617221136)) (node (node (lf 810742502000967812) (lf 138546787221534) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16040681671) (lf 6124949611188743929864) (lf 16040681671) (lf 16040681671)) (lf 16577896691) (lf 1080971124496269356))) (node (node (node (lf 13355786375) (lf 6420241635954756255760) (lf 13355786375) (lf 13355786375)) (node (lf 7583686673) (lf 7896107289032050409536) (lf 7583686673) (lf 7583686673)) (node (lf 1008925627905540248) (lf 127554355527716) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3424537)) (node (node (lf 783705509597364358) (lf 7379508360984463310872) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 2056363) (lf 1062934733606715404) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 882806693175001126) (lf 1925349) (lf 1925349)) (lf 3514795)) (node (node (lf 1261021641035644936) (lf 8265042150715703230492) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1646665) (lf 1130533259983028262) (lf 1646665) (lf 1646665)) (lf 62129722466349) (lf 963853888912908312)) (node (node (lf 319525) (lf 810742496027377708) (lf 319525) (lf 319525)) (node (lf 53331750395921) (lf 9002749773083725561864) (lf 53331750395921) (lf 53331750395921)) (lf 16443547829) (lf 900827140743299136)))) (node (node (node (node (lf 1138821) (lf 131954482479180) (lf 1138821) (lf 1138821)) (node (lf 3020251173) (lf 8265105209906579554348) (lf 3020251173) (lf 3020251173)) (node (lf 14832836757) (lf 1153049057083326472) (lf 14832836757) (lf 14832836757)) (lf 1711436585126035516)) (node (node (lf 7379382255801213173892) (lf 8265006115321614434320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11363716799950764785700) (lf 8855446071655795523656) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1663131) (lf 2015416) (lf 1663131) (lf 1663131)) (lf 3359031)) (node (node (lf 5570224147) (lf 9298122867041077215256) (lf 5570224147) (lf 5570224147)) (node (lf 16980091061) (lf 11007123492) (lf 16980091061) (lf 16980091061)) (node (lf 15906709733) (lf 140750642348100) (lf 15906709733) (lf 15906709733)) (lf 3391869)) (node (node (lf 1269907) (lf 1080958476085461022) (lf 1269907) (lf 1269907)) (node (lf 110514274869385) (lf 135253084823620) (lf 110514274869385) (lf 110514274869385)) (lf 16175194347) (lf 1008913529384468508))) (node (node (node (lf 2483101701) (lf 6346364587667236257808) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763625100) (lf 8265042160611307880494) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12617996333166656897046) (lf 972854491232206860) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 141303419248833)) (node (node (lf 42333143965709) (lf 7379400274593406222360) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857884217955877012) (lf 138001058430984) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338135) (lf 15838576720) (lf 6510338135) (lf 6510338135)) (lf 3178821)) (node (node (lf 10537312403) (lf 7084324429206577840156) (lf 10537312403) (lf 10537312403)) (node (lf 581699) (lf 16846225512) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 140753999134836) (lf 15638257863) (lf 15638257863)) (lf 107212047630352)) (node (node (lf 303139) (lf 900825483422728222) (lf 303139) (lf 303139)) (node (lf 1663115) (lf 1044953871208480856) (lf 1663115) (lf 1663115)) (lf 7584161873) (lf 138546787147806))) (node (node (node (lf 7231862348606289805445) (lf 702640711807500304) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071952929991475342) (lf 8265042163909842763828) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287234073) (lf 9002758786880050085908) (lf 53332287234073) (lf 53332287234073)) (lf 3514795)) (node (node (lf 774704907278172292) (lf 7084324427007554584600) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1548467) (lf 10403020812) (lf 1548467) (lf 1548467)) (node (lf 141302345490649) (lf 16510779508) (lf 141302345490649) (lf 141302345490649)) (lf 3277139)) (node (node (lf 2080563219) (lf 810733699934355484) (lf 2080563219) (lf 2080563219)) (node (lf 1630279) (lf 140748495478820) (lf 1630279) (lf 1630279)) (lf 128108541542600) (lf 107212584501272)) (node (node (lf 8412526040113556504708) (lf 1080987063388209182) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040648847) (lf 6124994647185017716744) (lf 16040648847) (lf 16040648847)) (lf 16309182643) (lf 107214061273134))) (node (node (node (lf 11208417415) (lf 774698305845559312) (lf 11208417415) (lf 11208417415)) (node (lf 4362444817) (lf 963875879145537600) (lf 4362444817) (lf 4362444817)) (node (lf 778315) (lf 12349390886) (lf 778315) (lf 778315)) (lf 3440925)) (node (node (lf 44531361898509) (lf 7379562404179991855128) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362575925) (lf 1130494775464869902) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 1071947978161913894) (lf 1925351) (lf 1925351)) (lf 3195245)) (node (node (lf 101715094462613) (lf 1008892084881031196) (lf 101715094462613) (lf 101715094462613)) (node (lf 40136939708425) (lf 140754334040102) (lf 40136939708425) (lf 40136939708425)) (lf 110016382146554406048989228) (lf 1008913529116033048)) (node (node (lf 860199) (lf 9297969755648862617644) (lf 860199) (lf 860199)) (node (lf 62127843385361) (lf 747672310303211528) (lf 62127843385361) (lf 62127843385361)) (lf 16577872086) (lf 1008911876090257472)))) (node (node (node (node (lf 1138823) (lf 1008923977362178134) (lf 1138823) (lf 1138823)) (node (lf 3020201997) (lf 9298239971626505338924) (lf 3020201997) (lf 3020201997)) (node (lf 14832672917) (lf 90169349013516) (lf 14832672917) (lf 14832672917)) (lf 9445872513900345131196)) (node (node (lf 900803498022609028) (lf 8265042144118633463824) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 101716973740181) (lf 1080987063388209228) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389402717) (lf 118760409858116) (lf 8389402717) (lf 8389402717)) (lf 3359035)) (node (node (lf 14161207443) (lf 774704900767727644) (lf 14161207443) (lf 14161207443)) (node (lf 12953575599) (lf 1507483) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 1062958370958999622) (lf 16443613413) (lf 16443613413)) (lf 3506557)) (node (node (lf 10478164998020038606868) (lf 900815587817930782) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 128107668906181) (lf 1044943975603830854) (lf 128107668906181) (lf 128107668906181)) (lf 16040911023) (lf 107213926793246))) (node (node (node (lf 4630683653) (lf 7379382255796850196496) (lf 4630683653) (lf 4630683653)) (node (lf 3154436111) (lf 1008901980485681198) (lf 3154436111) (lf 3154436111)) (node (lf 9076798002144061571270) (lf 8707836057283482812428) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1157563658807279808)) (node (node (lf 42334217805837) (lf 774702701744472088) (lf 42334217805837) (lf 42334217805837)) (node (lf 20804157462) (lf 85221278613512) (lf 20804157462) (lf 20804157462)) (node (lf 6376054815) (lf 127557845188696) (lf 6376054815) (lf 6376054815)) (lf 3342661)) (node (node (lf 10537345173) (lf 8264916049926136627228) (lf 10537345173) (lf 10537345173)) (node (lf 1630403) (lf 16846274670) (lf 1630403) (lf 1630403)) (lf 16040911015) (lf 878307490117713936)) (node (node (lf 1368227) (lf 1080969471201902622) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 1071984265065775208) (lf 59928820162573) (lf 59928820162573)) (lf 141303419347177) (lf 878307491996762156))) (node (node (node (lf 1543626759) (lf 774698303697960976) (lf 1543626759) (lf 1543626759)) (node (lf 4362461229) (lf 1080962874132234292) (lf 4362461229) (lf 4362461229)) (node (lf 14564384969) (lf 16510009366) (lf 14564384969) (lf 14564384969)) (lf 3227913)) (node (node (lf 25840603750407) (lf 8855211858086892765208) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564851) (lf 101165472776204) (lf 1564851) (lf 1564851)) (node (lf 140752589668572) (lf 7969741127546529169444) (lf 140752589668572) (lf 140752589668572)) (lf 3359067)) (node (node (lf 83573018345606) (lf 9297969746852769595420) (lf 83573018345606) (lf 83573018345606)) (node (lf 98531217821732469624815622) (lf 1130511269750145062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040960235) (lf 783709901133471768)) (node (node (lf 843815) (lf 7084333445201925619756) (lf 843815) (lf 843815)) (node (lf 130855441318030) (lf 12349145096) (lf 130855441318030) (lf 130855441318030)) (lf 8389566517) (lf 1080971124630487086))) (node (node (node (lf 1677795335) (lf 6641611572038928285712) (lf 1677795335) (lf 1677795335)) (node (lf 925761) (lf 8265105220901695832128) (lf 925761) (lf 925761)) (node (lf 1810643) (lf 129753513033766) (lf 1810643) (lf 1810643)) (lf 3408159)) (node (node (lf 1140957193) (lf 8855301930079440338968) (lf 1140957193) (lf 1140957193)) (node (lf 4094074925) (lf 1130531059349127182) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 1153049059096592422) (lf 1990891) (lf 1990891)) (lf 3244399)) (node (node (lf 101715094446217) (lf 8855401011470265925660) (lf 101715094446217) (lf 101715094446217)) (node (lf 57730333745223) (lf 138004280049768) (lf 57730333745223) (lf 57730333745223)) (lf 139104396091621) (lf 85766403506204)) (node (node (lf 7046733833) (lf 8265006130714777223212) (lf 7046733833) (lf 7046733833)) (node (lf 5839151123) (lf 1107976776925364232) (lf 5839151123) (lf 5839151123)) (lf 206715971502168) (lf 1135014321366990912)))) (node (node (node (node (lf 1204363) (lf 1080987066810892384) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 8264952088618760306734) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269854691476) (lf 129751768203276) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 25636487262)) (node (node (lf 11476770955) (lf 1080943082922934288) (lf 11476770955) (lf 11476770955)) (node (lf 101716973625493) (lf 9298240000213807661152) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369885) (lf 17181474884) (lf 8389369885) (lf 8389369885)) (lf 3522875)) (node (node (lf 29139004497941) (lf 900805692213149724) (lf 29139004497941) (lf 29139004497941)) (node (lf 141300197744825) (lf 13288128539) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547813) (lf 1071975465952673872) (lf 16443547813) (lf 16443547813)) (lf 3408255)) (node (node (lf 990878240020267148) (lf 1135002771930857502) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1044953874296258756) (lf 118757658394704) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 62129856946257) (lf 109964249595934))) (node (node (node (lf 11074084997) (lf 8855121781696298680336) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 9298122879135705120814) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061472918) (lf 130851414065166) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195139)) (node (node (lf 86321394720901) (lf 900803493189894168) (lf 86321394720901) (lf 86321394720901)) (node (lf 105565532881048) (lf 1130531058946473992) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827031) (lf 16510681192) (lf 1827031) (lf 1827031)) (lf 3375437)) (node (node (lf 10537312389) (lf 7084333436405832597532) (lf 10537312389) (lf 10537312389)) (node (lf 11953940561512800755778) (lf 2097403) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 1908841) (lf 107212048007184)) (node (node (lf 3557138469) (lf 1080973869248479262) (lf 3557138469) (lf 3557138469)) (node (lf 100344827885064449117683724) (lf 1130537662727225452) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 140753663541484) (lf 963864884029186092))) (node (node (node (lf 4765048839) (lf 900799095143383056) (lf 4765048839) (lf 4765048839)) (node (lf 385041) (lf 8855446060660679245876) (lf 385041) (lf 385041)) (node (lf 15101272265) (lf 91270471270436) (lf 15101272265) (lf 15101272265)) (lf 3178773)) (node (node (lf 9731956871) (lf 783709903146827800) (lf 9731956871) (lf 9731956871)) (node (lf 1466539) (lf 85221547048972) (lf 1466539) (lf 1466539)) (node (lf 876647) (lf 8560262117887677497380) (lf 876647) (lf 876647)) (lf 3375457)) (node (node (lf 1253401) (lf 8265006121918684200988) (lf 1253401) (lf 1253401)) (node (lf 118210990497927) (lf 1130522264866586662) (lf 118210990497927) (lf 118210990497927)) (lf 1941613) (lf 900827138058944536)) (node (node (lf 126455515504802) (lf 8264925065921484406828) (lf 126455515504802) (lf 126455515504802)) (node (lf 53331750395977) (lf 129751499767816) (lf 53331750395977) (lf 53331750395977)) (lf 16443662517) (lf 900827139937992756))) (node (node (node (lf 84122371432583) (lf 8264925050528321617936) (lf 84122371432583) (lf 84122371432583)) (node (lf 434227) (lf 9298167925027583557696) (lf 434227) (lf 434227)) (node (lf 1827027) (lf 13154844740) (lf 1827027) (lf 1827027)) (lf 3195173)) (node (node (lf 79724190736521) (lf 8265042148516679974936) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107757) (lf 1130494775867523092) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 129754720993360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375481)) (node (node (lf 828746454143238280) (lf 9298239962830412316700) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 44535120437257) (lf 1130512371275055172) (lf 44535120437257) (lf 44535120437257)) (lf 1135039063399416036) (lf 878307490923020316)) (node (node (lf 3020251147) (lf 7896107278036934131756) (lf 3020251147) (lf 3020251147)) (node (lf 1728659) (lf 101164197216264) (lf 1728659) (lf 1728659)) (lf 206715971502168) (lf 1080973874818842696))))) (node (node (node (node (node (lf 155653) (lf 123156241842252) (lf 155653) (lf 155653)) (node (lf 11745452171) (lf 1008900880974053420) (lf 11745452171) (lf 11745452171)) (node (lf 14564352149) (lf 1153030365385375752) (lf 14564352149) (lf 14564352149)) (lf 1711436585663037532)) (node (node (lf 110511187370117) (lf 8264952072126085890064) (lf 110511187370117) (lf 110511187370117)) (node (lf 1089970077883973778) (lf 1135017065582264392) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2056403) (lf 15839199340) (lf 2056403) (lf 2056403)) (lf 3391797)) (node (node (lf 9731932296) (lf 1134990677303197720) (lf 9731932296) (lf 9731932296)) (node (lf 16980123837) (lf 16845553686) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 972885277557784644) (lf 7315693605) (lf 7315693605)) (lf 3187075)) (node (node (lf 237595) (lf 94563100622878) (lf 237595) (lf 237595)) (node (lf 57730333745161) (lf 1130531062973005892) (lf 57730333745161) (lf 57730333745161)) (lf 1957999) (lf 963856087936163868))) (node (node (node (lf 1089541) (lf 1135039060579942512) (lf 1089541) (lf 1089541)) (node (lf 1062952877763674276) (lf 8265006131814288850990) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48934106488855) (lf 101164465651724) (lf 48934106488855) (lf 48934106488855)) (lf 141304224686305)) (node (node (lf 1155085) (lf 6346382606463792283672) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 747682759421771784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810589) (lf 17181491270) (lf 1810589) (lf 1810589)) (lf 3506497)) (node (node (lf 86321931657363) (lf 1134992876326076444) (lf 86321931657363) (lf 86321931657363)) (node (lf 140750441906360) (lf 2056272) (lf 140750441906360) (lf 140750441906360)) (node (lf 6912794663) (lf 1071986461069115472) (lf 6912794663) (lf 6912794663)) (lf 684626312694005776)) (node (node (lf 10551960965571011592206) (lf 1008905279020367902) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1044953874296242312) (lf 138005084799056) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 62129722695761) (lf 123158389325854))) (node (node (node (lf 11074183301) (lf 6641530507245635469328) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 7896071253637961613364) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287348761) (lf 129752305074196) (lf 53332287348761) (lf 53332287348761)) (lf 3350935)) (node (node (lf 702640716170477700) (lf 1134990677302820888) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 417835) (lf 140747891343368) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 17181802604) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178833)) (node (node (lf 2080579607) (lf 8855220867485170778140) (lf 2080579607) (lf 2080579607)) (node (lf 15369576645) (lf 1044925283906158628) (lf 15369576645) (lf 15369576645)) (lf 132506789388489) (lf 1135014318145765392)) (node (node (lf 1026919682631049378) (lf 1008923970718318622) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13624729743) (lf 8559919828922833928200) (lf 13624729743) (lf 13624729743)) (lf 16443662515) (lf 1135014320024813612))) (node (node (node (lf 10134610055) (lf 6641602564839673528336) (lf 10134610055) (lf 10134610055)) (node (lf 532525) (lf 8265042170506912530496) (lf 532525) (lf 532525)) (node (lf 778333) (lf 129753378816036) (lf 778333) (lf 778333)) (lf 3522841)) (node (node (lf 1187857) (lf 810731500911099928) (lf 1187857) (lf 1187857)) (node (lf 2056347) (lf 1130537656284774412) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 101166210482214) (lf 1990885) (lf 1990885)) (lf 3539297)) (node (node (lf 1261056275853262868) (lf 8855337961075482624028) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 44535120453701) (lf 1130534359494672422) (lf 44535120453701) (lf 44535120453701)) (lf 68726792429645) (lf 963877532842246168)) (node (node (lf 2617548809) (lf 7896017206044386557996) (lf 2617548809) (lf 2617548809)) (node (lf 62127843418129) (lf 1107975677413720072) (lf 62127843418129) (lf 62127843418129)) (lf 1135041812513980596) (lf 105558217064483)))) (node (node (node (node (lf 1204357) (lf 138546787221571) (lf 1204357) (lf 1204357)) (node (lf 3020251149) (lf 8855401020266358947884) (lf 3020251149) (lf 3020251149)) (node (lf 16443449541) (lf 1108019657879486472) (lf 16443449541) (lf 16443449541)) (lf 14020088509751603462204)) (node (node (lf 900799099506311300) (lf 8855301925681393827856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11363716799950764785684) (lf 9298167929425630068808) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9224371956932425629850) (lf 2097336) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408183)) (node (node (lf 10134659219) (lf 8855446045267516456984) (lf 10134659219) (lf 10134659219)) (node (lf 12684992669) (lf 16845668388) (lf 12684992669) (lf 12684992669)) (node (lf 16443580645) (lf 8707836088069808390212) (lf 16443580645) (lf 16443580645)) (lf 3416479)) (node (node (lf 1269899) (lf 1135001672419213342) (lf 1269899) (lf 1269899)) (node (lf 128107668906183) (lf 138005219672132) (lf 128107668906183) (lf 128107668906183)) (lf 16175194343) (lf 1080971123422527516))) (node (node (node (lf 4630585349) (lf 6420151563962208682000) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 8855337970971087274030) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 1044912086343876620) (lf 119311441748167) (lf 119311441748167)) (lf 141304157569248)) (node (node (lf 42334217707533) (lf 702645109854011416) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424645268) (lf 882790748243132424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794719) (lf 15972810832) (lf 794719) (lf 794719)) (lf 3195205)) (node (node (lf 12147925139) (lf 7379472334386467536924) (lf 12147925139) (lf 12147925139)) (node (lf 614467) (lf 15838576667) (lf 614467) (lf 614467)) (lf 15638257831) (lf 878296495001272336)) (node (node (lf 352291) (lf 105558217064478) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 1130533263338471512) (lf 59928551710733) (lf 59928551710733)) (lf 132507192107241) (lf 138551552344094))) (node (node (node (lf 1543577607) (lf 8264843985735028801552) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260750) (lf 8855337974269622157364) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510288921) (lf 90170020102166) (lf 6510288921) (lf 6510288921)) (lf 3547567)) (node (node (lf 774704907479523460) (lf 7379472332187444281368) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1548459) (lf 738675560435449868) (lf 1548459) (lf 1548459)) (node (lf 141302345474265) (lf 17181868148) (lf 141302345474265) (lf 141302345474265)) (lf 3408215)) (node (node (lf 5838725143) (lf 7896017197248293535772) (lf 5838725143) (lf 5838725143)) (node (lf 12027736550504451858498) (lf 101166211096614) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 131957033582792) (lf 774702701744513048)) (node (node (lf 1368103) (lf 1135030259721961502) (lf 1368103) (lf 1368103)) (node (lf 16040845455) (lf 7305586267904576503816) (lf 16040845455) (lf 16040845455)) (lf 9224480056519836713138) (lf 963877534318641198))) (node (node (node (lf 13356032135) (lf 8264916043329066860560) (lf 13356032135) (lf 13356032135)) (node (lf 7583834157) (lf 1008911876090331200) (lf 7583834157) (lf 7583834157)) (node (lf 778267) (lf 11140726822) (lf 778267) (lf 778267)) (lf 3490077)) (node (node (lf 1140973577) (lf 864774696439644184) (lf 1140973577) (lf 1140973577)) (node (lf 4362575917) (lf 882790748645785614) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 8560262118987189125158) (lf 1990887) (lf 1990887)) (lf 3244397)) (node (node (lf 101715094462601) (lf 1080949679992700956) (lf 101715094462601) (lf 101715094462601)) (node (lf 48933703852103) (lf 138001998348358) (lf 48933703852103) (lf 48933703852103)) (lf 139104396091627) (lf 1080971123154092056)) (node (node (lf 7046750217) (lf 7379562415175108132908) (lf 7046750217) (lf 7046750217)) (node (lf 62128917192721) (lf 7969741112153366380552) (lf 62128917192721) (lf 62128917192721)) (lf 135805928259798) (lf 1008913531800387648)))) (node (node (node (node (lf 1204359) (lf 1080981571400237142) (lf 1204359) (lf 1204359)) (node (lf 7315234853) (lf 7084360467899201519662) (lf 7315234853) (lf 7315234853)) (node (lf 16443285653) (lf 12349177868) (lf 16443285653) (lf 16443285653)) (lf 9445872513900345000124)) (node (node (lf 1138699) (lf 8855337954478412857360) (lf 1138699) (lf 1138699)) (node (lf 134702591025331) (lf 1135030259721961548) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510321693) (lf 127556503011396) (lf 6510321693) (lf 6510321693)) (lf 3391803)) (node (node (lf 7748434236364146507923) (lf 783712100156686364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886466734) (lf 2056376) (lf 12886466734) (lf 12886466734)) (node (lf 15906676933) (lf 140750776565830) (lf 15906676933) (lf 15906676933)) (lf 3539325)) (node (node (lf 10478164998020038606860) (lf 95662612267038) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 119310502109321) (lf 1130531063107223622) (lf 119310502109321) (lf 119310502109321)) (lf 1080995317913796782) (lf 107214061027358))) (node (node (node (lf 4630814725) (lf 684626313297985552) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 1080959575597350958) (lf 7449468967) (lf 7449468967)) (node (lf 8191327264458147414166) (lf 91268994875406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141303352131776)) (node (node (lf 86321394720907) (lf 783709901133430808) (lf 86321394720907) (lf 86321394720907)) (node (lf 20804059158) (lf 137997836746760) (lf 20804059158) (lf 20804059158)) (node (lf 778271) (lf 16510550104) (lf 778271) (lf 778271)) (lf 3162439)) (node (node (lf 99516071190661) (lf 8855211860285916020764) (lf 99516071190661) (lf 99516071190661)) (node (lf 1663171) (lf 2015387) (lf 1663171) (lf 1663171)) (lf 16577781959) (lf 900827137522073616)) (node (node (lf 1400995) (lf 1135012667535654942) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 1130534363923857512) (lf 59928551661581) (lf 59928551661581)) (lf 1153054011731837160) (lf 900827139401121836))) (node (node (node (lf 4764852231) (lf 783705503086919696) (lf 4764852231) (lf 4764852231)) (node (lf 3154485265) (lf 1135006070465986612) (lf 3154485265) (lf 3154485265)) (node (lf 14564384921) (lf 7305658333195195957270) (lf 14564384921) (lf 14564384921)) (lf 3162383)) (node (node (lf 9961448974183116652550) (lf 9297933715856727310360) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1564843) (lf 882790748511567884) (lf 1564843) (lf 1564843)) (node (lf 140752589668568) (lf 9002758795676143108132) (lf 140752589668568) (lf 140752589668568)) (lf 3391835)) (node (node (lf 117657945956498) (lf 7379562406379015110684) (lf 117657945956498) (lf 117657945956498)) (node (lf 14430052551) (lf 1130512369261789222) (lf 14430052551) (lf 14430052551)) (lf 15906726091) (lf 878300893584719896)) (node (node (lf 6912532487) (lf 7379481350381815316524) (lf 6912532487) (lf 6912532487)) (node (lf 130856783528078) (lf 9127460872) (lf 130856783528078) (lf 130856783528078)) (lf 7852564533) (lf 1135014320159031342))) (node (node (node (lf 1677860873) (lf 7084333429808762830864) (lf 1677860873) (lf 1677860873)) (node (lf 925713) (lf 8855401031261475225664) (lf 925713) (lf 925713)) (node (lf 1810635) (lf 130853024677926) (lf 1810635) (lf 1810635)) (lf 3440927)) (node (node (lf 44531361882121) (lf 9298023787849274884120) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094074909) (lf 140754333843470) (lf 4094074909) (lf 4094074909)) (node (lf 1925315) (lf 140753998495782) (lf 1925315) (lf 1925315)) (lf 3285391)) (node (node (lf 119307280490633) (lf 9298122869240100470812) (lf 119307280490633) (lf 119307280490633)) (node (lf 57729259986953) (lf 130854233006190) (lf 57729259986953) (lf 57729259986953)) (lf 132507057823917) (lf 107212852936732)) (node (node (lf 860169) (lf 8855301941074556616748) (lf 860169) (lf 860169)) (node (lf 12470512451469747699730) (lf 1153012773199069192) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 25233883240) (lf 109964249628744)))) (node (node (node (node (lf 1335435) (lf 1080987068958376032) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 9297969756748374245422) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098997070428668052) (lf 16509927436) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3129454)) (node (node (lf 13624254603) (lf 1134986279256686608) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 698134917183275016) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843421) (lf 13288210502) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 29139004465157) (lf 85767007485980) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115624304824) (lf 13288824902) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 140751984590928) (lf 15369543845) (lf 15369543845)) (lf 3441023)) (node (node (lf 990895282651873428) (lf 864790088797028382) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 972888033719779464) (lf 138003205521488) (lf 972888033719779464) (lf 972888033719779464)) (lf 7584211053) (lf 5100822558))) (node (node (node (lf 13221568645) (lf 9297843639466133225488) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 8855446057362144362542) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798001593970114710) (lf 16509943822) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3219847)) (node (node (lf 95117487743109) (lf 83567984230424) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416614552) (lf 1130533257969762312) (lf 12416614552) (lf 12416614552)) (node (lf 1843297) (lf 17181769832) (lf 1843297) (lf 1843297)) (lf 3391821)) (node (node (lf 12147990677) (lf 7379481341585722294300) (lf 12147990677) (lf 12147990677)) (node (lf 11953832472922519257092) (lf 747687708499165220) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7584161865) (lf 963877532305375248)) (node (node (lf 88255274414894044026257412) (lf 1135017065582231582) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 100344827939109294114947084) (lf 138005220065396) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140753663541480) (lf 1008900885470511148))) (node (node (node (lf 9597689991) (lf 79169937719312) (lf 9597689991) (lf 9597689991)) (node (lf 925743) (lf 9298167918430513791028) (lf 925743) (lf 925743)) (node (lf 15101272217) (lf 12349374500) (lf 15101272217) (lf 15101272217)) (lf 3195157)) (node (node (lf 11745239183) (lf 8264925054926368129048) (lf 11745239183) (lf 11745239183)) (node (lf 1466523) (lf 1130522263121756172) (lf 1466523) (lf 1466523)) (node (lf 843811) (lf 8781695104366632828964) (lf 843811) (lf 843811)) (lf 3408225)) (node (node (lf 13745439023113) (lf 8855301932278463594524) (lf 13745439023113) (lf 13745439023113)) (node (lf 15503909063) (lf 1044926383417786406) (lf 15503909063) (lf 15503909063)) (lf 68726792478797) (lf 83567984271384)) (node (node (lf 1035923583015338118) (lf 8855220876281263800364) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843418185) (lf 16509894664) (lf 62127843418185) (lf 62127843418185)) (lf 16980549861) (lf 1008905279020367907))) (node (node (node (lf 110510650499207) (lf 8855220860888101011472) (lf 110510650499207) (lf 110510650499207)) (node (lf 7717953587) (lf 9298239982621621616704) (lf 7717953587) (lf 7717953587)) (node (lf 1827019) (lf 13289062470) (lf 1827019) (lf 1827019)) (lf 3309861)) (node (node (lf 79724123619464) (lf 8855337958876459368472) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389107741) (lf 85222083919892) (lf 8389107741) (lf 8389107741)) (node (lf 1876069) (lf 130854232637520) (lf 1876069) (lf 1876069)) (lf 3408249)) (node (node (lf 972861642219094152) (lf 783720896249823262) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57730333745221) (lf 107762542051396) (lf 57730333745221) (lf 57730333745221)) (lf 1080994218402152620) (lf 900805692213452828)) (node (node (lf 7181017131) (lf 8265042159511796252716) (lf 7181017131) (lf 7181017131)) (node (lf 16309215443) (lf 135252279361544) (lf 16309215443) (lf 16309215443)) (lf 2072827) (lf 1135017065582231619))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123151745384515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 1080958476085723180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14161584277) (lf 1044909887320621064) (lf 14161584277) (lf 14161584277)) (lf 1711436585663037500)) (node (node (lf 110511187435657) (lf 7379562399781945344016) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482805) (lf 8265105225299742343240) (lf 1482805) (lf 1482805)) (node (lf 1728667) (lf 15973417070) (lf 1728667) (lf 1728667)) (lf 3424565)) (node (node (lf 1543675923) (lf 8265105198911463276568) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 738675561106538518) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 1044942872669454404) (lf 7852564549) (lf 7852564549)) (lf 3219847)) (node (node (lf 253979) (lf 963864884028997662) (lf 253979) (lf 253979)) (node (lf 119310502125765) (lf 1062957274601717828) (lf 119310502125765) (lf 119310502125765)) (lf 7584210991) (lf 963877533110681628))) (node (node (node (lf 872488965) (lf 5756068777307456864272) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 8855301942174068244526) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12617996333166656897094) (lf 7969876222341210996748) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 141304224686273)) (node (node (lf 42333143932939) (lf 6420169582758764707864) (lf 42333143932939) (lf 42333143932939)) (node (lf 9002857885867424759956) (lf 1130494775062216712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980353181) (lf 14496235600) (lf 16980353181) (lf 16980353181)) (lf 3522881)) (node (node (lf 99516071190675) (lf 6420241642551826022428) (lf 99516071190675) (lf 99516071190675)) (node (lf 1597507) (lf 14496784472) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 140753326932048) (lf 16040927463) (lf 16040927463)) (lf 878285499884830736)) (node (node (lf 1288081172555055126) (lf 1080962874132037662) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1663051) (lf 16510050384) (lf 1663051) (lf 1663051)) (lf 7584194665) (lf 131948911812638))) (node (node (node (lf 13221666949) (lf 7084252365015470014480) (lf 13221666949) (lf 13221666949)) (node (lf 855780147877691534) (lf 8265006135112823734324) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5973401625) (lf 16509992980) (lf 5973401625) (lf 5973401625)) (lf 3416479)) (node (node (lf 774698310208405636) (lf 6420241640352802766872) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1414163271698956314) (lf 140754333794312) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1585320401457315920) (lf 16510730350) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211601)) (node (node (lf 47830836387863) (lf 9297942725255005323292) (lf 47830836387863) (lf 47830836387863)) (node (lf 13490495621) (lf 1062939682415673380) (lf 13490495621) (lf 13490495621)) (lf 1080992019110461640) (lf 878287699444989976)) (node (node (lf 1026915284114751620) (lf 1080981565829988382) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040681615) (lf 78074452492296) (lf 16040681615) (lf 16040681615)) (lf 16577880275) (lf 864786790262095907))) (node (node (node (lf 11208351879) (lf 7084324422609508073488) (lf 11208351879) (lf 11208351879)) (node (lf 368657) (lf 8855337980866691924032) (lf 368657) (lf 368657)) (node (lf 761939) (lf 16510124068) (lf 761939) (lf 761939)) (lf 3375389)) (node (node (lf 9346855575561) (lf 8264952076524132401176) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227824150015983770) (lf 138005219213324) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 1044936279760633894) (lf 1876163) (lf 1876163)) (lf 3260771)) (node (node (lf 1261056275853246472) (lf 9298059818845317169180) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 48933166964805) (lf 1130537658029604902) (lf 48933166964805) (lf 48933166964805)) (lf 68726792233005) (lf 1008889885857439768)) (node (node (lf 7046750245) (lf 8264952087519248678956) (lf 7046750245) (lf 7046750245)) (node (lf 62128917192777) (lf 7231871349203642138632) (lf 62128917192777) (lf 62128917192777)) (lf 135805928259798) (lf 107215269232704)))) (node (node (node (node (lf 1335429) (lf 138551552344140) (lf 1335429) (lf 1335429)) (node (lf 7315234859) (lf 8855446056262632734764) (lf 7315234859) (lf 7315234859)) (node (lf 14564237461) (lf 140753998249992) (lf 14564237461) (lf 14564237461)) (lf 141304224719085)) (node (node (lf 900803497552822404) (lf 9298023783451228373008) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11363716799950764670996) (lf 9298239987019668127816) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1810525) (lf 108864805060676) (lf 1810525) (lf 1810525)) (lf 3424567)) (node (node (lf 12013707411) (lf 9298167903037351002136) (lf 12013707411) (lf 12013707411)) (node (lf 16980091053) (lf 11141341222) (lf 16980091053) (lf 16980091053)) (node (lf 15638241477) (lf 1153049061109858372) (lf 15638241477) (lf 15638241477)) (lf 3441021)) (node (node (lf 1286173) (lf 810743593928343582) (lf 1286173) (lf 1286173)) (node (lf 119310502125705) (lf 138001997496390) (lf 119310502125705) (lf 119310502125705)) (lf 16175194287) (lf 1135014318951071772))) (node (node (node (lf 1409392645) (lf 6641512492847125954576) (lf 1409392645) (lf 1409392645)) (node (lf 3154468903) (lf 9298059828740921819182) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881991) (lf 1062926485121794060) (lf 122610110881991) (lf 122610110881991)) (lf 141304157569216)) (node (node (lf 24740957888517) (lf 8264843990133075312664) (lf 24740957888517) (lf 24740957888517)) (node (lf 170427658059798) (lf 1130511267736879112) (lf 170427658059798) (lf 170427658059798)) (node (lf 6510338079) (lf 2015312) (lf 6510338079) (lf 6510338079)) (lf 3227973)) (node (node (lf 86321931657349) (lf 774704902915325980) (lf 86321931657349) (lf 86321931657349)) (node (lf 680003) (lf 15838961772) (lf 680003) (lf 680003)) (lf 16577847527) (lf 878297594512916496)) (node (node (lf 417827) (lf 963875879145439262) (lf 417827) (lf 417827)) (node (lf 59928820162629) (lf 138005219835992) (lf 59928820162629) (lf 59928820162629)) (lf 141303419363565) (lf 878297596391964716))) (node (node (node (lf 2617319431) (lf 8855139796094808195088) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 9298059832039456702516) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973286937) (lf 91269531746326) (lf 5973286937) (lf 5973286937)) (lf 3178761)) (node (node (lf 1171471) (lf 774702703892070424) (lf 1171471) (lf 1171471)) (node (lf 1548443) (lf 747682759690207244) (lf 1548443) (lf 1548443)) (node (lf 123709958095064) (lf 2097398) (lf 123709958095064) (lf 123709958095064)) (lf 3424599)) (node (node (lf 118207768879251) (lf 8264952078723155656732) (lf 118207768879251) (lf 118207768879251)) (node (lf 12027664485213765386246) (lf 138001058676774) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 131957033566408) (lf 774702703288090648)) (node (node (lf 385063) (lf 1135039055815114782) (lf 385063) (lf 385063)) (node (lf 130856783528134) (lf 90169080578056) (lf 130856783528134) (lf 130856783528134)) (lf 2007157) (lf 1008901980485435427))) (node (node (node (lf 7305658333200028598407) (lf 8855211853688846254096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583670289) (lf 1080969471202000960) (lf 7583670289) (lf 7583670289)) (node (lf 12765570287955020955674) (lf 118758396592166) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3522845)) (node (node (lf 44531361898505) (lf 7896071238244798824472) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362575901) (lf 85221681266702) (lf 4362575901) (lf 4362575901)) (node (lf 1892547) (lf 1108004266729734182) (lf 1892547) (lf 1892547)) (lf 3309933)) (node (node (lf 119307280507017) (lf 1134992876326453276) (lf 119307280507017) (lf 119307280507017)) (node (lf 57729796874311) (lf 16845832272) (lf 57729796874311) (lf 57729796874311)) (lf 132507057873069) (lf 1134990677303123992)) (node (node (lf 303113) (lf 864785691555921964) (lf 303113) (lf 303113)) (node (lf 12396716473473078755400) (lf 8560036922513145774088) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16577773782) (lf 1080969471201902627)))) (node (node (node (node (lf 1335431) (lf 1135024762163740739) (lf 1335431) (lf 1335431)) (node (lf 7315234829) (lf 7379508373079091216430) (lf 7315234829) (lf 7315234829)) (node (lf 1098999269854691524) (lf 9395896332) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 9445872513899808129212)) (node (node (lf 1006739467) (lf 9298059812248247402512) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 8855446079352376918102) (lf 103916265447589) (lf 103916265447589)) (node (lf 8389369933) (lf 129755526299716) (lf 8389369933) (lf 8389369933)) (lf 3440955)) (node (node (lf 1220629) (lf 810733698323562524) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 13154607172) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1153049061244076102) (lf 15906676901) (lf 15906676901)) (lf 3359103)) (node (node (lf 85837127663780156267462668) (lf 963865983540641822) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128106595131529) (lf 1130533262130511942) (lf 128106595131529) (lf 128106595131529)) (lf 1974385) (lf 107214463729694))) (node (node (node (lf 9463472261) (lf 7895891089861657165840) (lf 9463472261) (lf 9463472261)) (node (lf 7449468943) (lf 1135002771931103278) (lf 7449468943) (lf 7449468943)) (node (lf 9076798002144061571222) (lf 12349194254) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1157563658807279808)) (node (node (lf 95117487743115) (lf 810731499300306968) (lf 95117487743115) (lf 95117487743115)) (node (lf 106115288703129) (lf 1130522262853320712) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321431) (lf 17181638744) (lf 15101321431) (lf 15101321431)) (lf 3211591)) (node (node (lf 10268876933) (lf 9297933718055750565916) (lf 10268876933) (lf 10268876933)) (node (lf 1728707) (lf 2056438) (lf 1728707) (lf 1728707)) (lf 16577781927) (lf 79169937760272)) (node (node (lf 1466531) (lf 109956263641118) (lf 1466531) (lf 1466531)) (node (lf 100344827939109294114947140) (lf 1130537662458789992) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1153054011731837160) (lf 94568939356204))) (node (node (node (lf 2617434119) (lf 810727101253795856) (lf 2617434119) (lf 2617434119)) (node (lf 7583686701) (lf 8265105214304626065460) (lf 7583686701) (lf 7583686701)) (node (lf 123709622509769) (lf 1107976777864888342) (lf 123709622509769) (lf 123709622509769)) (lf 3211535)) (node (node (lf 9731956875) (lf 6641611576436974796824) (lf 9731956875) (lf 9731956875)) (node (lf 1564827) (lf 1130511268005314572) (lf 1564827) (lf 1564827)) (node (lf 140752589652184) (lf 1107976778804412452) (lf 140752589652184) (lf 140752589652184)) (lf 3539291)) (node (node (lf 117657945956486) (lf 864776895462899740) (lf 117657945956486) (lf 117657945956486)) (node (lf 15503794375) (lf 91269867634726) (lf 15503794375) (lf 15503794375)) (lf 16040943787) (lf 878307490654584856)) (node (node (lf 127005338427527) (lf 783720898263105580) (lf 127005338427527) (lf 127005338427527)) (node (lf 130856783495310) (lf 118756383326216) (lf 130856783495310) (lf 130856783495310)) (lf 16980549875) (lf 878307492533633076))) (node (node (node (lf 40133852274697) (lf 7379481334988652527632) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583834129) (lf 9298122889031309770816) (lf 7583834129) (lf 7583834129)) (node (lf 2056413) (lf 16510140454) (lf 2056413) (lf 2056413)) (lf 3490079)) (node (node (lf 5435957261) (lf 900803493458673688) (lf 5435957261) (lf 5435957261)) (node (lf 8389107765) (lf 738675560972320788) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 107764488208452) (lf 1990851) (lf 1990851)) (lf 3482023)) (node (node (lf 119309428007061) (lf 8855446047466539712540) (lf 119309428007061) (lf 119309428007061)) (node (lf 48933703852101) (lf 16846340280) (lf 48933703852101) (lf 48933703852101)) (lf 139104396091565) (lf 878296495806578716)) (node (node (lf 1400875) (lf 9298023798844391161900) (lf 1400875) (lf 1400875)) (node (lf 1761491) (lf 882806691161735176) (lf 1761491) (lf 1761491)) (lf 25233883224) (lf 963880284506996808)))) (node (node (node (node (lf 1597579) (lf 1135030259721961507) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 7379562416274619760686) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098999269451923604) (lf 17181016076) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3129438)) (node (node (lf 11476787339) (lf 8855446040869469945872) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 10402988040) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980386013) (lf 118760544075846) (lf 16980386013) (lf 16980386013)) (lf 3375425)) (node (node (lf 10182836931263069331474) (lf 963856087935860764) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1153027620231151800) (lf 16845946950) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 1062977062656868432) (lf 7449944167) (lf 7449944167)) (lf 3506559)) (node (node (lf 990895282651873420) (lf 900818886352863262) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1044945627757707400) (lf 127553751547984) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856913489) (lf 13086851102))) (node (node (node (lf 10000375941) (lf 702640708720492560) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 9298167915131978907694) (lf 131403384971407) (lf 131403384971407)) (node (lf 1777753) (lf 17181032462) (lf 1777753) (lf 1777753)) (lf 3227907)) (node (node (lf 95118293082253) (lf 963853888912605208) (lf 95118293082253) (lf 95118293082253)) (node (lf 12886417560) (lf 1130534357481406472) (lf 12886417560) (lf 12886417560)) (node (lf 53332555800657) (lf 130857722298476) (lf 53332555800657) (lf 53332555800657)) (lf 3457357)) (node (node (lf 12147925125) (lf 783712102170083356) (lf 12147925125) (lf 12147925125)) (node (lf 97926681079912863791333380) (lf 882795697320525860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 925801) (lf 1008885487810928656)) (node (node (lf 99517413499013) (lf 123151745384478) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344827939107644646129676) (lf 17181884571) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140753663525096) (lf 1008913530458210348))) (node (node (node (lf 10134560903) (lf 1008885487810887696) (lf 10134560903) (lf 10134560903)) (node (lf 4362461201) (lf 9298239976024551850036) (lf 4362461201) (lf 4362461201)) (node (lf 14564270233) (lf 11006509092) (lf 14564270233) (lf 14564270233)) (lf 3277077)) (node (node (lf 11745222795) (lf 8855220865286147522584) (lf 11745222795) (lf 11745222795)) (node (lf 2056371) (lf 1044920335097200652) (lf 2056371) (lf 2056371)) (node (lf 106994141370981130044981282) (lf 1108013062688669732) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440993)) (node (node (lf 48929945346069) (lf 9298023790048298139676) (lf 48929945346069) (lf 48929945346069)) (node (lf 14430036103) (lf 1130531060959739942) (lf 14430036103) (lf 14430036103)) (lf 68727060930637) (lf 83567984533528)) (node (node (lf 126455045701766) (lf 7084360466799689891884) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535388905489) (lf 17180983304) (lf 44535388905489) (lf 44535388905489)) (lf 139104664461493) (lf 1008905279020490804))) (node (node (node (lf 110511187370119) (lf 9297942718657935556624) (lf 110511187370119) (lf 110511187370119)) (node (lf 12148170899) (lf 963880277192048712) (lf 12148170899) (lf 12148170899)) (node (lf 2056415) (lf 1507408) (lf 2056415) (lf 2056415)) (lf 3326245)) (node (node (lf 79724123619464) (lf 9298059816646293913624) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953559221) (lf 1044920335634071572) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 135256306286708) (lf 7315726437) (lf 7315726437)) (lf 3424633)) (node (node (lf 972878684850667668) (lf 810742494416699422) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 57729259970569) (lf 138001863278660) (lf 57729259970569) (lf 57729259970569)) (lf 1135039063399415980) (lf 900827138327379996)) (node (node (lf 11745468587) (lf 8855337969871575646252) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 882780299124572168) (lf 14430134419) (lf 14430134419)) (lf 2056435) (lf 1135017070347386952))))))
set_option maxRecDepth 524288 in
private def p25358 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x137e37484de8d971b9c26f446f8dae11ba34cc6d308dd1a5e36a846e87eb1b2c1fa42c78d320b1a34ac697058d190634a82c6800f1904003463f8c7e001a31cc639000d190e3218006833706240cd4e1f80aa387a267c451099d38060d88e009baf17fc6eb4dd380b6374a6b2c3131ac904560c581148b9b17fc2e64207836a081a0edc1b303b506660c48198834306240d041cb8362072a0e4c1b1039107160d881c4838f06c40e341d9836607622acc6010ab118562fe86148c2717f4309436186660d82142c1b70509070e0d881c28c3317f430c4d4b85fa352a1a4c331069139060358e148db301b46c9422b86621b620eec02309de0772113c227059a08aa71fc47507a938f62c785b89c1f0e3c19984311c1d38ee238847507a1389628a8e248cdb19b416386e30d31077e03081b30a66077a71cc061082538de29785e69c6b12b46d94e33890610f26d1c1b30a6e076a209c1b31b45101e209840686830ca41a04e2f80d60782383c52106a11bae06f80228aab1554246447d82e638ba202c40509190f261e4848c87af1c1c37543d387a611f41eb46558e0a1952379c6f90de5388e10b8503076a388a718c1751c5f00e404746938e321a4c1634d898a16154c2d6857c89b313641a8434f86560d3a210c1b31b11107620e8473084138b61a88e2b81aa196435c4e298a521522713c48308fa10ca70dc52d072e386a712c33100860d2214cc29905260b9a711c5510ad538862e485e89c3f148c1a84e1d8a560e2470dc50f0a95386606e81029c2f19a43394e158a5a36b2709c3f7087938462978d6b0a0f13cc2ca443b8652141c1a04439887211ec21d4dab88aa36aa707c53500c60d82706c03701f637c2705c50d0a95196637c8658855b0034004815285530ab416582a89c13061c256861f1a7a069a703c4bb06aa10ca267c49d096e133a6c4c06d1b11134e09984a50835055e25c84d282ab0bc417582ed13d500560ab801502a938165e98c8303e63172701c1b10082070a2c1c10d028115fe24e845b099d138e2c184e30afd1a0638886f70d0102861eb83cf0142038a700c51d0395066e252819a880f101c24640c38132030a6ffc5c30bc937f62e185190bc937ee2708df989c616526fbc47f07a1067e0c484a5033d37d604c80e29be712ec2464df18132031a2f7c5fd0c6117ae2f584ed0bdd04ae0958de883c306cc29b81e09bdf0c4c6cb4ded88e211d41e744d7893a36ea26ac4d708e2135234dc721058e1aa434d4deb8e3a1a3e380868e9bd312946984de7844a08ac10080c49bcb06240cf4de3813203126f0c18d031203126efc293028137760da82010045376e189831c9bb3036c0814dd787f217326eac01709f5374e292835186560d421a9c32b00b60d4a6e8c1b30a6613ea6e7c05d1b711ad635a87050c9d37360ff82469b9713ec2ff85c709191c2e29385488cfb06ac33e81bc8c8f1c2c32386dd0985372617783188dff1c3c2fb86498c921bfa19fc329067d0d36195834c9b8f1c1435a4dc59b8a31c40f18c629b8b07c40f58c5a8807100c2464dc380ba018c1e84dc185ee181a6dfc1b30a6613ec00c81de9b7b0ca42808379067d36ee25c84ce9b7307fc04f80e29b6f36dc07b80e9187136de60880f1182d03362f086148193032400580cc8c7b061c0a281a68c2f17742eb84fa88d30bec2b3860a87831b8437186a487770eec23483c0885710ac3678674864b17f430a86170b86144c27d4323836200ec28d829d0391024e19282c9064502460498009012118ee003863d0c7536d604e80c69b6713146d8c6211b5f34ec36d46638e02198a6d6c1b303bd36ae1fb84369b530cc40d880490045369e0ff82228cbb1c1c32e46d98a3a01241a446b18db21ac233dc7070cf5360e08782e68cff10c42f646458c8a19fa051c18d014519c66c186708c9b19e4262864d0dc936666cc86709b4b16141264da38a6e077a6d0c1b303c1367e08881529b3b04340a94d9b861a06726ccc7190db504de09d812b004504a609481370045365e0ff824c833b12940ce4d959b0a13126c9c1b30a7207826c8c3030641363e1fb841e9b1b0c141904d818312360232fc6f50cbd1bb637c86ec9b1717f430b46ad8e0e1ab26c4c53903bd361e33486dc9b0b350c36e4d838e321c22368c6e30da11b3e32486ce9af706246bd4d818606067a33ec6b10db219f26bfc3011ac135f634387010cd535ee2538311033d35e62e982f70c111c5e38b87190d0535de0ff82489aeb174c6654d7389c217a22a7cc830be232022a6c54d09c2153a6b8c279051535be32587129adb02942ad8d609ad714bc2f44d699a761c226b3cd431abd3596180831c9abf0bd46af4d37856e34da6b1c1b5036e0b9a6b0c1ff0451357e24d85d30c1135466a883189abb1a84334c70d0cd1356e35086858e1a1a126acc335066e12326abc2911aab07fc18382e69aa7061424d81929aa3350c3504d4f861204c46984d4d84f60aca6a5c49b0c11352609c81828d4f19343534d47821a008a6a2c3f70835350e386870a9a831a7c69fc7190ce134f638f86778dc619da69dc7190e2d34e605282289a6f0bfc18e4d358e2e1c6434f464b8c9619b2699c311094e06760c48133033934c60c4819c9a5f061424a82ef032513260c384af034d131e2648465098d34b62ac82e10919) (q (ReplayFast.packedGroup 6 0x78c5ae4b61859e0b841148f6f031606345b08b87004606c40f18b46970f0b3c170822915c60cc45c38f7117462d1a7b8c4e7038d3dbe0c5818d0366008c2738f6f15c63dc40e38b469ee30cc45c38ba384261ee41d88ba29edf3dbc19882150f723dc456a83af15b53dc61988f709edf139c1988f6f042e1ee47b8c3b507662df27b7c1c715993db610a8acc9ed7051c0d240cd89460c2c0664f69853a07127b3c0b30329145619b83330869144e28a8513082d3d9624a8ea49ec735ec01f8f309ec312b40c284950d2d3d7e1fb845308313cce1508f329ebb08141264f5b8ae615b427d4f598bb2177c27d4f57895a3d5677a8daf09853d4e24a8f409ea312547a08d8709853d3e24a8f411e9b361c2624f4b83523d266cc84c29e8f115479a4e33897638cc1ec4f4587ee12ec1aa8453086a3d0e0a18e089e830be40548194980f341c603836b1a212fe61b2837b17f13cfe06d835f07a53cf605280cf02013cee18886149e0b129c7824f31894e3cc2799c51b0395093e2538f328497093c16a824a9e7304cc0cd4f1d86123c72758c0dd0b1e0932234c4911d6211a279bc0cf03493cd6099841888df1a9c2374f3382623cc61888d309d6b128475a4f2f8b0a073418982489e5b124c6bc4f2b87fe0452794c3051b153c9e181819c9e4b019c0ec4f2388420f4a790c5871e3f12d4310428f85e606ec14740a38756028a78ec13103313c6e08b8ebe9e330c4c69b450789da141a78bc4970c153c562508dba8d3709ec34d861e821f17240874f13893e18a40ab46ff8dfe352a695c5d31a5536960678da49e23145c0e24f0f8942055a268c49d09a137a61818de89b83174c6e04f0d8a5e1652785c62701253c260e2851b0a2e1862783c4a30c2918362b384970c193c161888d8a9e07125c2344f0181b2040a77fc58f01ba0f52776c3ab1dd93bf62ba856f09f53bee258861e9df3174c7744ef79a763bd6256861e9de70c3405f8199024a04bc03d8ddd1da93bbe05e8eee9de3161c3104eef816e008a776c0d701453aa60fb8ea88d3b12d430f43b78d3a0eda775c14302f93ba613d8ecc9dcf07341584ecd85ee3b32772c68f0ce93b8e28c83489dc314cc0ed4edf8c3e3a4c2fa4ed9861a3b6276ec49f1d693b6e31284d49db312845e64ed5817e3b5276bc7091af13b560cc8229044604bc7674ed384523b461118ecf8a2e0722766c28d0d0e1c3c3044ecb85fa126c2ad860a9d930c047474ec787ee10d2762cdeb05613b0e05f8d7a9d830d7427d4ebf8b9e0a9a75ec1cf05613aee13d81cf05621a3c38e861e9d7311cc6dd4eb7893a3ad622e8dba9d67019c011422f845e0ac2758c7130d821302744c05d1d113abe1828e8e9d5b110c2634eab8c3e34f40d44ea98372088a753cd3b0c3d3a9608d81929d471c6c750cd431af13a7e1558e9d85b6089274dc46b07793a6609e8d309d2f35a43044e958bee3a4e324871c9d2335a430f4e8f86260c82746c4a119b13a2e13d869289a312dc22884d09d1300ec04746d18da21c7a34ec69d0e25315628d81c497d31c4435f83bc979b02fc6f24bcb808a070a02dc511038901662508d80809f013c5e6805b00b22f2a5e6c04f17d2015c5e6404f809a013c0288c549d0f1444742c03b038d377e1c88dde9a8f01946a3410d821a10da087c10f05093a0e28885488817019c2054e818d261a0c1464e7f8082071a73dc0451cf50d0628483409cfb00240e4455780d636b2217c0450a360a840e442078aae081a216c42f085a123273ac50f1ce90f261e283c89cf7144473cc29b039139de2868546871314ac1c48e0a871b14ac1c6854a9ceb0e241a446b58a46014401380f506a21ad403c4e738a360722738c3071ac139be28883911cdb14ac2a54e6b82723512734c14f0229399e0308e149ccb14440e34df387ee37ca731c51d03913986180831d05aa08a272fc51d038d397602f816d0111396e01d81c2868300d41a04e59897a18d219ec0330679102e12286e8880b102c2024e5780620ec426c4e2b89861a5c36e44d987e21b1c36286ad1b8e136270fc0551c3e08dc7154e558902122c1e84e5386960f4a728c7050762388a727c5270a1616b42a44dbd9b7a388e71183f09c9b0a7c20b431f86260c7a725c4b90afd20de2268443106d392609681148e0b00c4382463f8c7e0352723c58f07a53916294854a9c87163c6d04cd9860634c221dc0330875334666c81eb19a118fe32c863e9c471b2435746798cf211ba6efc0630dc1337601e8cdc96872d045a1848c9a5b1ab419e44d989b20cfa66ec50f069123e6221844d11f11c6669f81a68e1b16ac2d18cdc8e0b0ec46de470187620cf237cc51506911bde23d848307a11bd605a80228dd314cc6d046e7893a055a371c65f000d1b8629583608daf14dc2f446d58c0234b22a7c54f19111b4e2ce8e228d53043c6ef40cd8bfa03320dec4b10c35064e0c281928347061c0d141a9830e06a20d5c1ab037906560c28194832f06140cb4191830a064219dc32906750cf6194833c86870ca41a141a7830e069a0d2c187034919e635486788cdf1aa433746658d521992360c6e30dc11a7637186c08c871a7432146bf8dee1afa343c7010d0d1a5e38686968c831c3432046bd8e1a1af234cc7190d311a2e38c868a87eb1bd41fa46c98df21b2231cc7050c71) (ReplayFast.packedGroup 6 0xe340d9818b031a0ccc011803b03e22c2a33ec03b15a90d0e00786f1071a06cc5a080251c9e102c56582e103160b3c0c68b83076200c472a8333004600ec01c8223168a2bfc10985090cfa0d0c4fc8377175519167b78022804b2bb41c686f10366062c0c68025173e2acc1998023007607c462f4025871a1bc40d9848b031612040c6802500761c32012c38d0de22bb401281b316820b8416782d704462acc6c9824d159a2b5406e864495ab2e0c0f88b3e8e1b008c359c333079d009610486b3004a2b6a359c03b16c100960d98b4115aa00941bc8adf04262d12012c1b316822b540c5818d0d662b641998023004a2b3407b821307622d143868dbc959b2b340f88ade95db122c1c686f1001e1204285852d160e0f3a56dcadb0426317a56acafd15a92b4e2d985488de30e340078ad315da2acc5c3850b0de22c1e1c8854a95db2cf45698aed160e2d1a56cc48b090211e42438ad904262d0a5a3c48b090211e424383cb168607c45c94b4183160634198803d00452cf617082cf15a6088c007848b09022e1c6c483d49663224442480b310d12c1e00782cf05c22b4c1118d8895db0b3c1708ad304462bb40074afd84262cfa576c34b091612041e78d89170d2b4e591818d031606c41c6803b00462b4c565818d031606c401d80231b522c5c23c848707620d943fa8b0f03d62ca458983991cf61062569c33316391ace1a58ab2871b2b4c1c686b315f2003a55ccb8915722bb257cc48b0902393c1e74ab988162d42446c52d0a911ace0c5818d15be2ae45cf8b93004e2c1c1b8805115f21acc1098b45036236a41cf8b830fea008c0228aff1a5a194403c815b02ba2232359cadf15722e7c5c98b0715f201441b88027031606240c681ef168a06c46d4839f170625844fc87f5004601140df8aff1492046c3594af9831606341d88b831b5207bc5a246b38d6601e21c6c42107192bde25a8eaa9553391421b438d95f22bdc007850b031611e4243818d17460e345544af9801e2bdc285818b08f2121c0c681e917462d341c6cda91cf60e3420c4af795a62ae40f48b5c911b0ab4584487d90fa21bc4338257111921be129826110dd21f6431887d04da21d2577c0451e652b8e04b8e2c95a707d454f4ab3891612041e74aa5812e03a470f4aa38aa637421d0c33106660e8254ec479090e10640c5818908f2121c72681408f6f06fc11146f18916120436ac5270a560f3a275c4eb0b011ace69686508cfb0ce41b186f10cfa0cfa322c0f7076221aa007cb2f0f6e1914007848708f20e2601e80390831003e3db800f07122a7410b82cf05c208a455983b301ee2a92322c2cf05c208a43db800f07122a7c54e803d162e00e401d82170a060ed41a18af715fa16a450381e315f214cc721434380760d0c041839910d62e1c07480f708162bba1a1c6d513f200ec0c4892f004a2e1c2058aa3119e046c1a186b30c8a15040d58b44954702046db886a8dab00f401c86d50a4e382a54eca9d007a00ec01c8acd03e22b7c29386d515460e647054aa388f2121c20c438995960e24079821700e20b3c170822915462a96082886a95470ecc0fa8b9e8de306244978479090e046c467845f08311b5623c8487083d0e261c4807117461edc16782e10452062c23c8487031a36a402285110daa3da420f46d583d22d321c4c00f0a4e36b2007c7b7001e004416782e10452122c24082d708f20b7424386d50de2092455181ef03ea2b4c1c48b4917662a945ba4ad385ba121c5668adf15a62a96288852d08262a921c4c47909161edc24084870daa0b8416b86f104922a8c0f781f507120934167822901e62df410b80dd10d52ab637786b1067d2a9627d8f690b990e26007801105ba121c0248047159a2d1457b852d0a1e104c55284fb0b9a382c1c4836316821ad462f4aa385c20b5c378824908f2120424584870daa1edc007801105ba2b8c5568339154607c455c852d0a1e104c27d85cd07120f3a556cae3153a085c16782e104520b5c378824d155a0ed406e8b3d10d52b8e3db803d05c20b5c378824916622b8c71c8b8a95c71edc01d8ae3007a00942ce8b7d0a0615445a3856a967b2a7407b8ab295472cf4024803d15452cf6556803b167d2c1e07c80f315b52a960c5815b02ba054c58346f1954a2c2c3788aa5174607bc0f88da10a5a2ae2567c4af1e951bc656587b7059e0b841148aa516622b8c01e859d0de22cfc1da89d7140e08d47b98b3c8de300f40f881e30de20ed45c18acf16a11bc60f18505007216742a880250312275c497856b140e096c378886b0c8a02047b981ab119e046c57c4aa5954a2cc2567c52d1b412a960c6818b1b521edc01d8025059e0b841148aa5153a07a45678da10a5a07d456f4aa58b3a085c7b683b50a061b4c4eb8a070dde08d4358833f1ee62a941bd8b569ee7368429685b89edb2ab40f48b511b4214b40fa8b82968f1bbc358834283bb06cc0ee4ae3968e3db45714b478426085c5a34f6f86660f425b0c18b031a3dca3dbcb61059e0b841148f6f0f6e2b3c0f181eb159a399456f47b78316063410b87b716fa0ecc6d48b5703c6317a7b9c1c70362139c01147b7831606343db87b900452df65be83b3075e2b525becadb076a2df27b8cb87072e2e8e5d181e303de2a925d1cb3d03d22a8a5c3cb8703e207ac59e4b87968a))) (q (q (ReplayFast.packedGroup 6 0x7347164fc78d1e0ad27e2c03704450e36245838d15b3156c56c4fb783fe091c6bb80cf0b0a3edc3714adf83822b7a7e1c25b147d3f0612681df048d3ef60308dac9f7727341388a7b1f7a3eea7dfcd3d1de13ef63168af7019e034451f83130b1e365a7ddc271012629ea374c0610dd13ee62c38f751f6f34f478f4fb589623bc27d9c6770e3e1a725cfc575173d3ec60a282b29b2712946c94fa79dc23e9a7d7c4970766182a7d6cda31dc21b640ec8f2500d638ca7d5c6f708693ea66d186d903b201ac21c4fa78db23c941e94fa5857e32327d1c4b50c793e8617886089f3f17bc59d4f9d88da187a7cdc9891eea276a7ccc29d04493e5e17782ed12653e5617782211f2719a47c8c6a106313e3e25186189f1b18d4646423b84761872597c2d3165d3e2e1358a109f1318c46464e999d3210d27c3c35507393e1631a80cc9f07128c18585e10c313e0622a841c9eff0174032817c9b133624390412386aa0f4a08fc15106b610e2002c123000a047a7becd3d034d3a965938666836f06dc7524da59e3e36943714f7b9ade2b6a7bccd430cd2126c56d860b014a156c7384f778d3a26227bac4b51c3d3dce59387089ee301740464f6f93b62ecc4a144d388aa0fdc269423b858a08ec15846eb81c21baa7b6c18b04fe35527b5c49b05fa064c7b4cd6f1a953d9e0df8de29e972ae457f4f4785523cee5b0841c9e6b04e41544f3382920592483c907029a230278dc12700453c5e15282a7008a071a3dec7bd0f7e13ea40dc81b103a13ea779c56114093ace24b849b12d515661d485589d4b09fc0114e9d96e2256a74cc483079d397e1248e4d049939166988e451bc9395e12f826b13b539560208e649ca3019c2094e4d80ce36b2722c03f018d390e6f28d31007e37c271cc25b144938b677282b49c470a041734e1f81a206a2700c14d0345358e1738d63040613ea359c3350d6536a61838da89bc307041134dd58b8e13ea6e1c06103b1355e0ff83070916355c1114dbd87f2107a6d4c2251b2b0a441734d93827a06826c6c29b044d2d0e2528b429b131a9c18c4d5d822e173c20e4d2d88be3cd25b8c30916e133760a684b3034d2f362af8f169767126c7a04bab96c2071c01d83a4974f162c2c684fa974712ec1ea4b9f860e07045c9c1ff04492e2e5858ef297130d9472b486f84be21ba5c3c3f71e8d2e0e2598f6a96fb0bd475246b586e21ad247cc44911f10fd619783f496970be45a54adb85fa2b6a2e6c52f0b992de628d8f688c1b0bec3064b75861a2f325b8c4a51d3116262ce8523046e15442c441cb8a2e072a5b0c0491cbd2d762538f3a96af0e5c66e4b51809238025a6c49107c213125a5c4991ecd2d2624c83191aba3d9a5a3c22b1c4a088a5a2cde51ec6031a5a1cd311bca026409b413b827606825a0c4b50e1234fc69d81a9167f08dc78f4b3d85fa126c3348d4303263c6c6a54b2f861604e42f082a6964f12d4753422189320882587c4ad09852c2e05f8f1c96131b6c261442b8856069a583c3090339148604b802f0a412bfe2598147034d2bf625784c51c6a1b6c2c28d3f1bde2be606781a895e3189c6c64aed9b5e187a571c249049a02647594adf860e3a741524adb8936065256ac64d0351088605581948397010411081ca87230e4466e4645831606343224ad38086032a378cb17164e0d9c58e467d9bc2003a32bc1451605194e00c8dd48c8b06c402080228c77010406545cd8aa616bc2ca44dd9b2a182a245cb2f05bb191457186f115b62a74007806d004f19145718adb153a003c378806715c6122c24083d90aa6191416e84870de214cc33e855703ea07bc5c98af116122d14195805101da145c54e800f15be00640048027012e37440e4829b053a2bfc2e6815d020e368c11680d50cae196431d86b90ca6137456a807917061b561b1822a8cfb07d45b846458daa142c3228a9d0cfa38a236ac48b09021b5416e84870c8a2a7400780091cca142c0e48019036215242b784fb158b176c2e64a9d80822a72322c645174614b45768ad315892bb63228ba303de14b45a58ad38a162b4a574c04508392b8e3228a9e95b72c2c0f98b28955305a40444a9d8a2e08840e3464596262a74322841316691916322816d02f212042438adb0e1a142c1c88aa91bbd2b6e57c870c953b017403080630e1a12042458e4f07b119163228009006e003a322cae315d22b6c0478089001e03ec3228b8707322a72322c48b031612040c681b30c892ba656d8ae3011e2d040d98f7095c7122c2408dc295b7122c2408517038e08846e1800e95b30b841678189031a0314064804104492b561b583509567033c1e846e3896a06a233ec67d0dc62aca565c49b05fa182a55ccd4106312ace0078069156519f6371867c8e1b2ca40f58b0e8de307a40fa8b5c8dc716bc59c467d891612041ea45ab896a1a7469e863c8a431b8c090438d801e2b2c07480f315d2017454f43438b421fea012ca2d04d22752007c6f1001e104c5d3400f871a1bc40d98b4106861c34007836f06f22de2007c70d06861bc401285331b4208b456580f70b0a0e340d98b41039a003c5bc8ab90a420154571400f831a062c37881b3001e008c012840b159603dc1d881010e75003e1a185ab001e1bc41c681b3168200947278acb01ee394433e4acd9c461c12386c3430de2) (ReplayFast.packedGroup 6 0x172480e4d679ace3e4211fc3fb07f20a1204fc23f013d19b633681908c87046408e8642a06b161430d42c784160b1a817c517205d06f62c281bca06714440e450319a7e1b8a817c03b039140b60ff8d6d0e3619cc6d2502b9fd6357a338c6711af136ae25d8daaa05314b47264d6d85fa126c3348d431ad917de13d871b0e3a1a143478649051a0acc0af85f6a04f3f9c6b78bcc9adb2b6c6b6860aa04b07dc114502392862664810c49b1d473a8c34e4e638092398a80fc66b0d0e0a22772c14d09660acc77281a6a03b0034142501b83ee1a4a766c49b1d99406611482251ce701047395017866e0cc420b4ffd808200fc15141d783ae3ff27c5c9b1028a23c272bcb270d3d0a7e1898af083af075c14f827113622bdc0678db6853f3c6472b41d783ae093c14f4f89802600240634bb3896a069a0ebcbb31f1229ec0eb8f8aa02b1a0401d82a2a02704c473f8f1c97672dc47c48bb2a01f16ac4d84bb383ae2eca7c4cf89056e3ff60eb8ffc9f13403c7c4501185e2350618c8d411f45403e72b900d85fe376a805cf731e054026319900789c633125d9c27113e626c44ad8ea51765354e2b38a928a430bf46a9852115b540161aa8fab89763eaa801c149028a2712800c1cd1fff1614067824a9e473c8c1254ffd84ce3fda6c4cd890c41081610280a29ff706d40d9824882a70ffc0a94d3d9a7a187a7fcc3a91be50abe77282ae8d030a8c78b81c684331a0410c4ff791a23fd62d589888b2316442c984fa9c4717fc7114ff1807e01041544f9b84ce09d45074dbf9b7e09327b7c3ab1c890a7e0eb8f6e840f0a7c5ae409f813e081a7b7c0e501913b061fb841f0836114c71246d18da2109a0b2c6750cc605921eac3d507a60ea47604805900a20240114e7f9e2e39fc1514f178546146c1534e5796e2395a152c2a50a2e3c5a72bcf6f1cae075c12f8ff09caf3dbc0eb8e5714493dbe0eb8f6f1f36075c7b78a3d04de276a7bbc71f0cee2bfa7b7cda31eee3dba11dcd3b0d1608ec3494ff3825a0a9a7f8c25513e53dbe0eb8a3f1ede199c69d869d1331030e6fa800901853fbe1ae83ce9fdb192c38f4f9b84c609545074f699ed22eca7bbc1d704aa3e6c33b871f1eed3e3e2428477083115c65e98c6b03da320a14fc29f1e61075e2b881d71f1e15dc7c2442b896610aa7eccdf50012378a7e1c4a71e620a7c30c4f8f83ae0c1c2f08f8e9f3312d476f4ea9814a3aa271cc0d115ed38b602e8061048d36fe2c98dad048d355618382270542068254fc2711c7115c60eb8a9f1f320c4c0ff8fbb0ae215e42ad8ec90c4e17f42458d5516060a04716870b1b7e3712716c1d7153e3e6418981ff1f76156c24585fd1aae3b2431382b701ca09246f78e2d00ce3f947ec807504ea24327ddc5fd060e36a41128479053a18627cccf9918992c0e183829116053e667cc8af103ad3e6654f81d705aa0c6c7cc857718993e661838f990c252a7e6b28a9e9c5b07fc2968e2d1cbd3a7618381bf1f8938b6183870b1c9e070411245df860e177c2bc86129b47189c0664a9f953e075c0ed8ee10a5a313431385770b6d313e2948fc30bd1313612d8ff483af075c6d1831304e226c462688f11f4619cc3348e2d1d3a3f9c5364c4d84e2075c6d18313136212d471683070d3a2bdc38d871f019e19a433b8fbb034e053453984bb189a313c4ad824308420f6423a8d30989f075c6d18271062626c46278af69fcf0bf41104c4f819e092c2c78c4e9b47075c6d183149f77045c098895b1efb0bf46a94da39b460adc12d89990b5623726d1cda3153d3de677e855909f52a7e54f80f118fd2a7e57b8fba8caf18b404941d78cae2a7c2c781d71d5709c4627c27514f12f260678af6953f195c13881d7136212d40ff824d019e3aaa3dbc4b51efa3c7a0ebcbc9056e3de432b81ff01ca313c29981d70a5a37bc3db80cf1fce01d454f8fd89fcf2bdc4604c4f860e195c19081ff189e397a7eccaa117b235540f88291179d1ede1838fe50f6d3de61838f790641300e1b48c029ef3195c6bb8c4f8b1e18b25facbf503d6302a626c2fd1ef11ede3db80889793359432bc2711fb2195c71c82b71b8607640358ff08caf09c432b8e38960b0f941de4b03843a0b9a32bcfd9056e195c5818b0504b623744cc8145189e078c6264b0580be096c7f688dc9607195c18382b705223f9c12d88dd133201d40a28b03160a2f24173805d043636da7f3c05f04b623747f38075153d195e18382b701ca3fbc32b8ff3044636e46db4ff584ea28f27f9c0e51fca3fc612d88dd133201d40a28bc88caf0c1c15b8fef01ca06fc148808904b623744cc86571fcd3fbe0728d9f055a054c044818b04b623747f38fed80ea2f440f18bce9fd71c247f4cd3b1df53f9e46e807515420b9c10d8bc101ee2f527f2c037011138ce33886049b471b647708da303b23c94035825b1c653f8e6dc8df504513f861aa8fdf89760f3a7ecc2711fb13f763188cb69fb72f1c07c8c389fb30c1c18e8e389f9700dc0454e9989763a62719ce331f953f5e02e8fd19fa202227eac5290bd13f4e02e808d1fa3002c0714fbb9f7626627e7c13908aa05fa7e6c2ad00be02227e5ca3913323f262598efb029a3df27e1c4e50a913eee0e78c6a9c5b09c453d8e2d06263f0a716cfc304e229ec7dd82b7121e27340a28fb71f46)) (q (ReplayFast.packedGroup 6 0x429c0e08291053a0a6c17082e31bda150c82b8d62a1d73e7c874c43f16913e7e85b80c9215e3e7c873cf5721c711248714f9f8a863934864883709760fdc1aa8ec7086637b40328d9d0b86106a724c3fb1c913dfe25e8b71019e3e7c3188f830bc2128c86e85b3019242bc87090cd087e439409c8f7f083605f41fb83fb02b1439621f855b091611240d990e3889a20ca870c4950922212a0d9c3a103653d6e5b88b49a16e3d5a1fcc2f9169106ce25183a307920d5c1aa83f91eb620dc0d990c6a1bf18c486ec5771f05436e39d83db0e692aae55581f516e5436619b84f709de17a42194c61895a13120f9cbd7196607cc63050d7860e037c0ff8e71044a010406250d5866e13dc27785e90879434e05290b585de06520dac1b50449428685082712169434628b85809be33fc46f850cd895a130c36d86dd1a7e19a486650cf889227e2866c6e3217d432e2538d7b01322d120a9c4bb00ce39442198153087133b60f481f519d943265eb81e918dd431e63781eb1965431618986d88e731ce4861c4911ead3d661858f590c3133be0e78ceea1832f1c18c4e2f9d8e38bc2194e69853639a2274c3fb09d142fe429883f1696217285ec4af0c9a069260cc0c917ae329c60c8cb3215e0e0c5984ffd9ffa032a85cc44914c53a164d6898116962462734c22b2171392613f8e4889d7145c74244e984fe39a2204c4e109d504fe2958e1d0a9613a42f1841d027e102285dc27f025a005408a50b9853a107a150c22b0541429e14d90a681db03b40788bd4a16f124c24a849112dd42d64298265214142ce249849111390a8620c82a1082d102609680228017002c00480e28807102420150b187c629827f9c5db1fe5358e1838d629ee319a45a54e9f860e3a7a78dc0391e36023a6cccc6f03c631825e3c2ef05da0bc449b4bc1978e03bc60b80e717a903be07580ef178130e66cc81a6978f30e460880f5178d3d262578f49034d334e6698d95815a02a448e4cd390ba02cc41f4be180763dc214bc2971b290e965b0907f0749079e8588be103ce07cc5f64be197c207b466950b199b630240f28ceca15f42bc60b80f317a942be07b80f9178142b616d82cd055542ae27d8ffb002d42a613f81270229424e2498491138521de22488769f33424c7cc50a784560a7420e50a58926124453850a387d22a1263ac237046631d27cccf9913a6099c43a509384e2424a2fdc5410bf5215642a82712145215642a825910b1428e12d899095ab12bc56a50a19302099c42c509f889226aa3c9c79f0f263c0c3d6509d84aa260284dc3e907c628a284cc443135d425e05f8104a12b120c1ec509384b20994431508d85da0bc4438508989ee13bc2f64f9984b609444334ea985ea061433486850c82065c75482889e0f3c1c1818c4d1f32424c8468ec92111424e7cc8f0706063a3c847c25d04d2276a7cccf070606313444f8e8f147a3e64846c0bf0332364416a8223204708a40228ece9f3309445074f079e0e296c7cc89e71d92097450d4f999e0e09a452d4f079e0e248425a8f991d923aec4a14f999e0e423413489329e0f423484783011d92408c12e8f9913313b7e7838edea04709748118a3ea11f423484783051d1e09a44c489db212312d475d508f84d226248108a10a11b25dc4e584b520422a6c1828e8f1d7628f2845c4a30c2e185283ec14520f9422612e887a9bf31c2c2938df89ad33bc46b48bcc845f1a6c38e868f045d3b362e98ecca10f12945ba4f779bd63dda842c49916f941f61578fa2a007146c2f24b87894a2e1a00bc01720fa13ea483d003120d420e2528418a10303040978198a0ff00ec0444dd59ab23754246507d8ca6007c071411182221724142507b84f63b9283cc185030e2482836c4a3082d3e6e8368ed69d273a4c2fc413b894a0c34060813a989b3aac7cd8ec918993e6629f8f071f3141de17a8ee680d701ac6cf5075837631a2788cc6918aa3c4430946078ac2181a839c2eb051908ee69d8f9d047541c61af806ea0df0bc4305506d85ee40de69d8f9d206d41ae2528df2a0d33e247e54dcb8a6a372a800c6230dc6400415846759f4619d43478f768c0f174c3034fb18b5626927bbc27b1f613bce7bb8efa9aa7354c54a8a110ac62a6a6a9cd530abe3bca6a9cd53141d419e18782e69acf0bd46b34ccd8ba63332812c0a5204940b628b857a803b14f46544017803a005c0714f33888e3cca34ac11b05ea061434a82888b8b17142f2501f85ea046c80f8b7ca04f0bf48134d6d9ada1a822e5c5cb07fe0a126d5c1431b553e2e2bb90190c25314618983012059310e17790428b07256c4788f8b0236314462182ad0b05419608b8288a0c709ec1454e3f88e238fa2e3c5eb0b8e10d2830cc1501ee31fa82fcc3f01e232c282ec5ff05060b9a82dc01b001a031282ccec50d39369669f8d3b1b49415e1fc841aa0ab18b4764505385d60c6280ec5770c4e4072828c3550745413e2fe84a307ee11541e48434a09b0bdc5e6504b9f262df2824c0370189411e2708594a08b0c0419050439cae0c62820cfe90d3d3b9e13d8187096a1a7457b869b0e3a033c0fb868f1dce091a2e1c5c30bd140fe783828c9afb35f40c8503d884a069a81dc71b0d3917462e885d509bd40e629584faa06f09ec11d4f078b9e3c1a80ec4a31e511a5634386949f23) (ReplayFast.packedGroup 6 0x11446a24555893613046c28d4a8a27144c2bd86010aa9195e15b86568c8b1b0422484c68c770bac42245ef898e15161e0831889bb12ac22184c289b30bd40c941db8bde0f4a0ecc1db03b2138473e447b894a34b2204c4931d65100e17a8f64840b037c10242cf85c2122c2ad82cf04510d167fd8ae2855b0c3476a41b586ca136209fc49309b9003e5b8800e8227139c2a5410d85de2b4a007c00f068a0a6c15f400f868a003c17f831b020a040c06d813f08120ab421f83450536003c2d885b3036a04342a185450806089416d82e105c630bc21f8eef1ac6100485d83551c0e0d642e18d9d1d3d04360da843f022623e423d84e509ce138428684bb0bd23bbc74f83ff02190ab6007810301ba3c9408282ad068915660c5905c8807086c201855908fe17fc35984fa88f71444201854b0a56030a201c29104360b9c24086b30c890ab66e2870d04360a5c55081f5165504fe204843f001e041420185b10206035c06d80cf0536032c0088043055a04fc7c38af7183104fe21f88f9027e3a62204c6271691100e007810301ba3c9406b81050c7637121a2c00f068a16c42c6858f1bb236842b84345801e0d1484b834521ba12f4318800f068a0c1c20485b3036a11ec5eb80db0536100c18e82d3169210fc089854315be30be198833307392b7e1838eef1fe6080a089c43f0a9623e4277852b0a5212ec74c8eef022610ca204c00f17ae0374204447b8a1a2b7a1a2c00f020a040c06b834516e23e0c3078ff101950d1623d83449833110c22688be98131134459447b801e2f5c06b82ff08060c74169847a8f1f0bec30445e3892612543c7447b96e23ff216bc2f903290a6e25e847b0b5e0b5c15b829a85af0b5c6a44403820a003a16bc47b097a0b5c15b85e285af2f5c23d83cd078e16bc25e8c0905360c1c69b82d905ae0b4c09c8402981311ec5eb800f01ae16bc25e829b05fe34dc08282d320263ff25fbcf0312552f5e081800e95a73e4c0ca447b897a2f5c318847b001e04141278103013204e42f090dd15a61072274c12709d12fb677b86da88f7003c08180dd020a026425e8bd70c62093c09c8f830bc2117c86e84a30b663894065841f008211ec24183cf0db237125ebc2b71a922dc45eb4beb99c607a45fb4bd78c4e43a25e0c4ad1b62130a5d1cd6f1e052b1630587130d822c3a39cc66915b60294183822905b62cf22e3cb3d15b60b6c69c41e785022b12007c1e7087e003c0768b7121c23d5a201c403054d0f2e25d83d883cf003c0f38bd7201a0f2c2d8858d03b603b42e38d491b790f2e0f38d4917d9079e00781e717822e8c1e5858f17ae0adc77080ed21c6431a1e5c00f07a6079e0f384bd17d60f2c00780ed08421ce42e34beb856e437a5ebc1e709e712f486f43cb8666003c25e85b10b6614ac71f84f317ae0adc3188e0b07952f5e2d88bec89e7079c18385b3036a003c2d88e3f097a151410184f31eb218c415b8bea97830e8c5d1c5b107a50d6625d843483cf0d646a481e6906f11ec84a46818a7213ea152c4af0cce19a469f86dd035203c426241e786b2003c25e86810b5e16c47c1863105fe2dc418e80ed03ce438c5eb8ca719660e0c15241e7874643140f34681801e0d645b886811902438c0648bc08d030f4c1aa8c8101da20da2f7cba306c10e961d58ba286b3003c34082b7181216c42c78ee101da079c87185ee83cf0e8c1aa8359074a20dc0f34c098d020adc5f6c00f17d70f4c21090c901da1ce68718355106d03b60768fda8d03003c25e86311f0616bc7918f988bdf32cc0fa8bd6840713ec1018f788b8f33b460481eb17d90f2e185861883672bb4262409f8ace30ba007c00f0b1e0f2c2c6858b079a027c2d78b711f060c1c7f180650366002c2a790b71bce0b6c0e080171bae07cc2e345e38b5e0a6a2b7c1e303de2faa0dac1b10369153e18382251ece08a2202c4a70c31027e00783cd0b1616341e3858f0b6216bc04f8f83001606cc1a282ff063a0b4c16b82d90d0210142a74345897a18c20d9c5e30bb6005a0a9c45f0745027e007809f079616c42d78f8316e23dfc17f82b70636102c0a9870d1c45054e06490af216e439c1d1839f087e0cc41a28739174d003e0a984bd001e43743188d6502a606cc2d984099e4a15c20d9c00f02a606ca152c56f1ead06ce25e90dd0c622dc47ec8e60818711fc24483ce801f2dc406480c301c2054c06784bd215e003c870900d0c6217bc8668f83087e16cc0d940c396e2364c60c800b02a6030c17f8627063a0b4c34082a50272104420440c396e2030c6c990af21c2156c2458c1902a6033c25e86310bde433421f81b29b2716e460cc5b31f062dc487485b31f062dc40a98d491f3d15be249849512cd0e861f183e912c104b6006827f025a1a020d9c5e121ba37c48578f8316e235240d990e518310c261848d9285373e0c31841f3887e3d5a0a9cf7f05fe189c15b831b0536054c21f8f5a82a716e42ad848b1cd215bc2ba83a1214e07cc47c8dc50842054a1d0c3a3074201a41ab8db91c4642aa734c5b916e2102620480c91c9a42bc8648dbd906e4144871429b9efe0c6c15b862705fe12f45b885b321d6415c86b800b1fb23f8c6f3822900d2070414e829b040637b46de846307ee39a26dec543072636f4329505796e2435c0058fd91fc6379c114801900d2)))) (q (q (ReplayFast.packedGroup 6 0xb44114837106ae00046a2848908fe0f442c9805d01f637d21b8c0c306af00041c5822a85b300046a28b6916dd03ae29780c2806303ac03880011a8a0b6433f8b6f074600c216cc0310a7603ac03880011a8a0d5c1d14045808a106a075c1f500023514075852f00620e4c5dc40eb800200c41c380c2806308ac000c37108420002001c44d19d90006000837116d20e140f68b668003000c00081b1006214445b48b7b01d60b645cb83af018618042ff852709f6202c2d88b9885b300045b48dbd0b662e62075c00100622da400185970b5236f45cb403180022c7c0d880eb05b200c455e851707071a0416fc1eb154d00c616f83330bfe06c41c184130be22eec5de8dbd006214d477e44138666180424482e508fe11dc0d88bad0a2e372c5d742df9c1e2cda16cc0eb0666000c16f860105c617fc16c8477090a06c45d88b8515762a7428b8ae10d0213ec1d88b5f0a622ed4124823514520e3c5b98dd7082d03ae075842f0825136e0bc808e885f2ccc0d885ff0c020ccc29884fb0a36018c01d86d5071e023c0bc8b14882703ac19986010bfe06c455d8abf0a6213ec28d8ac107e317c45618de7156d03ae00183f1155e0ebc2cd85850ab60b8c16c80eb0b7228d42cc824900d2104c56143f18006166c2c2855b06660b7c1688477036200ec03183f109fe16e426d83af0da62a0c1c785990ad610bc56e851b0be22b922ccc58505c60b6412686d9146a08dc57544db80c6166c2c2833305c60b4416c847709b615ac12686d903d62d4a2b5c0fb0132378c0448023024a34c226dc55b05c60b441148ad70766085c503442f800206c46c9803b038e082423f8333036211dc300848905ca372c27f8003075e166437786b10e0a2b9a1f8c0030b36156c5c283af0b0a0b7c23b84850b722a0c1c78d3905be2a0c2c282d903621a045d58b5f1aee08d451a43d780be2aa21b8c001163d03ae11682350db22a9a001c001171e2da45d0800300022e3c199860109120b9423f84770362146c6ec40318c0217f48684003974a17c45d48de7173900065928b1905be18042ff81b11b62000c28885270ca613ec0088e65039200c4385801105c60b4423b85970b6208a41eb83af00022bd4205837101d62b1a1ebc01108ee36bc2058b6303d22af4075c0fb1fca353c6f140318c0217f42d6857a80072c6400183af076200c45d88a9d15c100c66d88b1900060ec456640039b622c641a582df000636f40758bb11722033c2d48a8307360e7c5b9805d02f241fc07d803115c103ae0018dbd1b622c641a582df1722102c55987050d561abc6e386c901ee374c1f885a516c5000e6d880eb00062a74570842f15662b22001c0eb0b2e36c458c834b05be2c045d88ae100022bcc2058b5f03d22aec5b9805d01f641fc5c08be08003140c02a80f107e206d436386c500060f5c3568dc70caa000406a84db04a215aa580cdb101d62b361a5848908fe0f44559c34b08162acc02081eb03ea2a9c5a7805d01f62e3483f4ab383d62b42217c34b091211fc55940eb885e2c642cb80eb1b620b7c07b8acd006317fc5d88af30a0600c420586ab16be371c1a984231c6e2ee2217cdb10b5e145c6d88b7f16d607a45b581eb15760b7c0f58b73064601145db8b01085e2ee2075c05501d62e22575caf303d62baa5bfc34b091211fc5bf4dbd8c0217f48164db18696030a6d7c34b172312246fb4b8d811a2e060bc839a96ff102c1e84b6f8a4e030a55ac5b101850cfe6e880c2806300c419f46d588ee121420b442f970a10ec3558dc71b6214dc6e98b5e881b05dc15e4045808a39e21c1c42f1f1d0df63a2855f0e750dc60f48b6a85bf0d8c16f822b06fa0e0c1b8836b16fd0e0e55a8365155d0df616f836304560df45588dbd16f50b7e16f805d08fe0df424483d085bf0d8c01d808f05a20b7c1c186d5081a398a1c1c03b06c6023c1be838302f22dbc58c8365163d1b561b1837d04560e0e1c186d517220d945ce46d586ee0d9c5c7438396f62dfc1b68b8086fb37c41c18e3f1b5e1b541be8e0f171910362068e24870737c45b48383170a19fe5b481b10a3a1a041c2c1e916bd0e0e6f88383070a19fc23f8333036211dc300848905ca14746ec467f8bfe2e0433f8b8c8b3315442cc856a9c7f06c46f88aaf0a3a11fc19984770c0212241728e319b962b0a712ce3102f20a9a6f8cdaf06f20dfc19c8363156a0df401d8063011e05e45b74daf96562da60d885111b5d1a0630085ff06661a025b3cb6716b62da46f3c5ff0cfd2d9e199860109120b9423f847703622da46e5851b0be22d9a33fc5350cfd37666e58ba89baf17fc2fe829d200536f61bd8b8e9b6317fc2f44daf8c0217fc19990389b27180424482e508fe11dc5c68b7b0666372a19fc3b5067d35be16882d90bfa0c743174d638bfe3f521bec37d17020de45ce437d86fa0e045bf4d458c0217fc0d883310a3a13ea69cc51b082d34b61f0855f027d0d46181819880030d941d7850306a2000419f4ced89263d5a556c5871c6905960a281650c79149614e8e7286a714941a946d3876a00c455686d299c7317463581e517a500d601a81aa985f127420b4c19895e2f5e2628b499b5e1a7244dc303033d22565a4889507b6226a5a4c3e907c62a0a571c4ad03652b7e1f383ed11212b4e22684c6954305147a448f9893a) (q (ReplayFast.packedGroup 6 0x18e42f481ef181918e666a81e917c517062e085a509de139c00c801109ee189c14f87d11b4216c404981c90bd205e40e78cd703de2fca2fac82309ce13dc3f085e50ba633fa2e0c4f709ce13bc27a881b0b4a117c22a87f90a8e179c29e8cba8b630adc04945a98bca10722d2c2e50ff206f43a0811709ce13dc19881d7083a16642f2459b810e060a2ccc331066e15ae25184188acb17f40c484a71ab114de3fa83e10ff514761f6873a83cb2f7c0f28c788a370f8c26241bd86660cc40de44ff8032004433e44d5893e12843ff804f0efd1336266880b0ace1f0a266c55f0ac21ee223fc3131b990db6027882286cf13d427784e709ee206c404855f10450916198833720d9030e3bb80ab0f710006027860309ea139c199833102c60d9c23f836d0002030c26684a10af61e0c1ce878d0abe325c65583b107ca306c39480fb1c75030e027816306ce11fc000845b1b7500060b1877f094213d42778333066a0cc419b84b9091a000458680c307a2165412281e316210db60b18367066a0cdc59d84d508b61dfc250836c88ff12740ab847f009e058c1b3851d09fe146a28ec04f02c60d9c23f844506660cc41cd85b10995146e222816306660cd419b877f094212343cd84a9096e3c7c3fb90890e3e19dc65a903d194513fe2c284cb89721aca23fc333066a0cc423f800116762c341e785b105b10db625c848c86cf06243bf84810afd058e199833102c60db41b386f1163a0d94039436d86662c7c1b4851d16550d9e1b38335066e0b9426584cd09190b96199851d05c90d9e0b18333194a13fc1b38073196d058e0b1833306622c6464d8c8f162e0db42228c92809f0cc428d8c91009e146c28e85370abb0da465445378a360ccc64e451d86c6044e27781128a37013c1b184ef09ce152c28ac33306621454647836f192914561b28379194113fe199833119360d94652438789de139c2a341d586fe300a084cba31695029e0d681af0c81023e24d83b7159501ce5918b25088a32c2027c04f011e116c039408f89fe0044010801f0032023c40281090e36187c053808f009e114c22d81d4814f023c03980a703ab075440940a78952029a0dec0870739029e19990d8811f023c27f80a70dba04263348d4315b60ed456540a78212126c630408f8212126c0de804f06621b6c36e8d3f014e023c22f84530ec2200c199838689ff04240b141bd898a12bc3cf416386623242084c04f02c606f40848808888b13342658d58821304240de83ad08a61c6c22d8efb102510be4098ef30f49075625987a4837b042421f849b037a0eb436e8b0e837b042424d81bd0dba07520dec10909360ccc0ea86db08a6023c69d8803037a37b2212c2ff06410e1e71d80cf17061e7a0eac43f161d058e22d810980e60cc4199839b03aa0e1c37e86610a760e74038818f0c06139c0108019002213dc00f88050212058c3b580870e820c9c06280ab03ae174c2f28c2882c7109408b8f7d02c6059c3378143088e1c544098d4b0a2a173c2389016884b0cc420e85cf0be9104e198833307360fd627784e70a910c9e3a081d70fc1075619884ad03aa0c9a1f9c3e107c620543a18445010e1db2193c3270936130c1998331073a0fc6221844d10061d941f180870e790eb617e86691a863ebc56d43278662029c38d8326870b1cac1f1879e864f0cd481a8fe083ab1b74053c6691a860e12027c04f06620cdc1c3867303aa029c20b41d5866638ec06786e30f3504261d883af071501ce1988337093a01cc053c4190b9e045c7b5407386620cdc617404f809e01cc24e808f0e363bea047c331066e19a46a18f7d1a96045c2e7841e809f01cc211843f0fea0fc4391849b030a0ccc19380210032004400f87f909861b743348d431efa2b6c5a58d4b159600bc05283ad014e1ed42ad869707e6118c0ad85d30fb6048439c8e710cb607740bc8171009e18e2039c43f0fea0fc4391849b030a0c9c010801900220cc400f87f708a21fe426186dd0cd2350c7be8adb1696352c565802f014a0eb405387b50ab60ed42b2855d0d2e170408483f50d96001c22a875b16fa1f6c73881dd011e01cc0ea8be687e312c43fb8451095a1fe21c5cf7b15950e1e6a1866906620e166a58d5d1ef90e0e030847c86e70c0c747437185f61584249860a86af0c0c5a142e585ca32cc653836f193d0cfe651842518a50b961728ca906e63272172c38106da328216fc093063a0c1431642d983e22caa075c553208e15ea022c53f0a822a2a018c031000235140228537175101160228031175101160008d450a5200c45ac81eb174100c60008031008a0e54115404580023514022853501d506c617e8d51159501165bb80310002147423b848506460112018c001006206c416c867f000235145ca852d03d22d5216cc1f50363000473181b1053a00c45588ac116d20fc455d41b18062000428e83310c021224172847f08ee06c416c8e3115610b66018800105b219fc5b642d98a762aaa018c34b0c02000419885ff0a3a0cfc01842d1897a18b2018c0011a8a0b4416c80310a4e0e12018c031000207a45af8b6316ca2a745688b4f0d6a39ec57d816116b60e4c11542d986962dbc55d42d183ea0b7a018c0011a8a1474244847f036200c416c82d115760d5c1e7853305bd0d5e1c18aba85a300045b0855b05c6) (ReplayFast.packedGroup 6 0xcd41e6874109720f4406e87a500e6118422b80010f5a2064779877080e713fc00c801100e60df4405874307be0754382808b088a05e46b7437d89ea139c2bd83eb0e760df41ee853d1a3d0fae00c8011011a0752039c7fb0fea1cd41f2807283ab07541ef83eb10151e9627384ef08b6151a3c5c03104491d061e683f3087e16143a04777810e040a3a0c28f0cfa2f02382c3330662342c68a83691a4511c61f383db10150f362778705097613dc1e685e7199d0f3627a84ef0e0a12e43a08595079a11c408186350edb077c23f44718e0a0fcc23887410eca0f34008801f019604023b2c4f509ce0c447618f310afa104430c474189de13d42ca870508e212e414784810bfa008427b801f0a3a1d941888f311c8a07fc658863506263594173829905091c162fe84ef09ea1654199833507a2159406e84ff1ab2127c3b2828e8c3718b474744138e0a17f433e43f38b0a13d4277859508261d0426b828f06660cd419884ad0c361c7c33b86c10eda124426184c50a3a0e7406e83f309760f423b6c4d7051e12b41998331066e1e7c0d3814306b21dae4018aff08f61d8230dc4d7051e12b430d474189ae0a3c17287fb0f3612b478f871f0d822d343fa441389ae0a3c2c2865508261d023b2c51d0b0a195471a451d8a3a1d0c1f1880a8e83135c14782e50ff61fd41f08e348e73129480b472386060c7228ec3e10a3915761788bcc8a2b145419983311922157464e47158ee2013c3a3470b9c523712382c48f0caa06246ac46f18ef2013c3ea46ef809e1d12365c89507c22b7a0eac33306620754603836906ea2ffa0eac333066234040ea8d10883f04f420f46c59ee21b7235ac7750f5a357c3cb46b389221f9a351cea10db919f62498491101d195624a84910f05170622684430ec9081e3138b5d0b9e3c142bb84a70622007c7988373168a045c049820708220b941b687b50f921f6c3cd82f303f209ec0c38e8086db06f415e436789ce13dc5b885e4864f02fc080428f80420064008801f06ce0a3c2e083270e820db431387ed05d60c6435086690caa15943c58221100919562e086ca86db17041478367003e0db42d2c4a7062216947824613861e15dc30945c186da17043f0867d0ed619d43d245c1851e033414785650caa170434f4655851e159432a83670c4e1fb418884a709ea13bc27384f706320bb43de80bf0aee355430c45c19a763bec2e0465586ce0a3c31387ed0caa1f8233ec28f1a660db61b6878a8c0f04e42f645a58aee2d12147c28f1046013c359442f85e210ba147c823051e1fb417880210032004400f8805092e10be6a88d78851f0a3c3f0882309de139c27b85e90bca35d2147c28f0cf90d9e2d284f509de139c27b836d0f16181c217882305e20bdc17d87ed0fc20c9c3de80bf0af60d9c6228d8d1cc110be1b6878b0d461fb4793876b085e0db43c584bb0ac91a8e1b6878b0c0e13d427784e709ee0bac17683271d861ef2303c60709ea139c2bd83670c5a3312303c0110042007c00c86b506da1e2c30388050606207427a84e70aca129c7618f3109521efc2be85630c322cb45778c6504ae1f446ed8fc304161a6c3f046078fda207430387e10d46208c6a886c48d470db43c585a50aca129c6a7876b06321a8c33184bb1e66204a303c7ed0d6a0db43c5881d09ea13bc27384f706321a846a186070f7a1b1476188228d8b2f344044607903a1fb418c86a11a860db43c584f509ce082430388230c6a1b1235ac6b506da1e2c2b286cb864e12ec3d2907b10251ad6193828709ea139c27b85e51046174c2bd83671981170625d881286db0a3c3f682ef06321a84334828f0fda0bbc2d2819309322022147c36d051e13dc27384ef09ea206c12e87d086db1ad41b6818f0666008400883310b8205040b9817705ca0e743fc45c18d960a3c3e8836d0fc2169427780191b421bbc2e081cf18951bbe27384f7203a179236ac6270aee3ca2365c28f0d95170619883370b9e174c2e088228d971efc12887d08d6b013c4118f0b09ee139c27784f510361ad40278823060a0a3c3e88587101212641b687e10b4a1e9478f827b1d521c6a35ac28f0fa213d427784e709ee1efc35a825710351ad60278f0b10450a3e35a836d0fc2169436588230ba6357c38786871d920a3c3df46cb8d6a0c4c1b68af11e0d1b1e2bb8b928d6b139c008836d03921f842d284f509de006427b8dad04f617a476688230c4e206c2a4853f19e2078c66f436d86da04e43b585ab0f491a0618885e48b4b16943b581170d02045c19b8331094a107c27384f716e21ad2362c57d1e091ad679885e48d671e2c5b887e08d630cc419b90828d031e2c08d836d0fc119fe18881a08cfb2dc43c54661894a107a32dc0bf06110db61b685ed86620cdc2f085c18946107a2d2c5c10b4a17b432d845f0ff1196e33083330662196a330c4ef09ce021c3fc854b0a82320a2f6c5ed0b4917062d285c10bdb05e422f87f908aa13bc19984f7066217b45ee8c9906d6328a2e0c3270b821fb458a8b130cc2128c32a8d588cc30a1c27384f7104617942e98c888cb72f4c63d836b18f9195625d88130beb0bac82083188b8317042fa85a48ca7073c67445f58ca613bc00c84f70bd236b42fa8ce91e32073c3e84653904613bc2738019002213dc0bc82b70fc217946d681c90ba6))) (q (q (ReplayFast.packedGroup 6 0x6604f8017022605d4147800106660cd46f683cf07a612ec0678b7500321ea43c688150dc6125469f86db09b900660ba828f07c2005c199800107a603740678335079e12a408986250f963efc371401782ea0a3c00b873b0922044c28e872b013e006400f81bd15fa038a0dec175051e005c39d8491022614743a1809f000237bc556872e81171b6c2634017837a3c9c0ba828f002e124404584bb070b1e7c3b08ef31005022e0ba8413051d005e0ba828f002e12b41c286db1a7e022c1fa874a870b05d4266828e8117000404f808b1bdd005e00084f509de139c19984f7002e0f4a1a1c4ad1de108f61f68aac837b08f404f800109de06f427780191b4108f6000809f053608f427784f509ee139c00b800106660cd41e585e685370c4c6bb423d822605d4147800109ea13bc27384f705360c4c00b834318ee331c61e823d01e230643ca429b8226027c0008d7704b609d43e9411387e23c9c089829b07be0e1412d86f08537027c00084ef00320c4c6d68d76837b0c4c0ff8e5e8227027c0008333022637b45ba411382ea0a3c256833309fe044c3ba8ef50e3e19dc0d28e0102861e1c25d90d4822713fc57b8175051e0fc41ef8001095a06f423887ad05fa187c38d8d430d6a182c14d855b010e044c2dc44ff819e0db6000833307a506f61f884ff0b62024c0de845f06d913fe1f8809f0602139c008801f01260c8415b82d50392088c79380c489ab02fc11144cd80020cd426184c50b823f84330447182ea19f4147445b895a146a1f8c17507be0a3c1f8867d1eae0d9c27f43f5889a3d5a1f8c4ad0e2a11342f184c30db605d477b828e87bf407404f41e583ca31a21cdccd103e2078c67343878152307a1c2c6ef0e510d0e24a90e10ef21e347dc8774842b174c2aa421381ba092a103c45f0739071e226828e837b000427784e70a9616f204fc175051e027c0de81c702260fc20e3c4710a6d06f604f811309ea139c0de83f10af906f60de809f00020ccc1988d131a4a342468f836907e20d0a0dec1c7013e00042ad8207042614540de42138c4e16d2103c1c707e20f7a0e3c09f038e156c00085bb0c4e05d4147845b05ca10fc33e81dd895a2fb426041c7813e0e1a0dec7b50fea158c3fd409f89ce0044103809f038e317a04fc333066206f404f82070002004400f81dd0426341c69082150f861ee42c383b50f5e30b41e980dd018d084e0ee809f042a169c3e141dd837a13d4273809f0afa081c0f88d1e837b027c1fa40c3895a3d4204fc20702ea0a3c008801f03ba032c06183f10426189c2d984cd0022007c0658363037a0e1422687470ec21d4404f8770870b00041988d051a32346c1c28c2a8427030c1f88207002205d414781dd003e032c26681bd0022139c0e38c5f003e032c6188d1d042611343a840c38736189c0ee8011040e139c0e38c5f0022007c0658c310426030c396439b8022007c0ee80cb040e0d8c1cd83f107323a1c62f850309ea139c2c084d48a070064008808909ce13dc19882b702e616a226ac001066233ec6128cfd19ee1414369439b83ba081c3828011003e032c85743858a061b4a0eec01f03ba0c0c00083331bda39120eec2070022139c0e38c5f00020ccc0108019003e37b41e980dd1b020774706856e840f05d41478001066a3f8426a83850f4218941038feb0f250e16199800107a637b426a8385019e0e6c21f8175051e0c5c3a0876b159d1d0621f8175051e1d9433e8ace89ab0ccc00083d3019e0e6c21f8175051e004400f80cb0caa135456786258f3e0f843d444d5870a0e6c1f884cd873204121c2c33300020f4c0678ded073610fc0ba828f09ea13bc27384f70a3a005c1c28011003e031c0ba828f1b020a7c85b8ace87e3000427a84e70b7a16e4313858087370fc41988333073a0e6c7438175051e000427a84ef09ce13dc1e984cd0a3a0a7c00b43f186620ccc1ce839b1d0e05d41478001066a19f47f083d3019e13341c283f1159d1336000833506660f4c7f08175051e008400c8011003e03740ee87351b31116e3fa87b50ace1ffa171c2e30f1505d600084ca82af05d4698407383de078c0f88bee80031334147800100e6058c26a815680e71334725828e8003133414784d700e618940b1800108b61ffa382c729003e004406287450e7613d4273872d0b02027e059809e899b1d043828585095a188438f86c115a613323a0c7410cfa34cc32a476b8cfa195410386b28e831c1425685851b651c162c287050e821fd43cf82e51e3e10fc38f8bc10cee104c33e865509760c444018aff033a1d823a0c705095a1614199849107b61e6c78f8bc10e3e10fc33b86c10352069c06781431f5613743fb47058e0a16143a0879f09222f0421f81bd089a1d2a3a0c705095a1614199833506620cdc78f871f0cee06a406783d109761cd45e084910ed6195239ac43f037a1702382c4ad00e616141998019066a007c382873b0922163c310871f0d82038c1e884bb09ba1cf2382c3e300e6163c3e58585095a188438f86771eea0e12330d0db07c60fa43fa459586620cdc099866089ff10fc39c44cd8ec2124471a43f398020fcc6024445814a04021f9c36918150fae3c6804f10490f7e26688250f8a158c40743cd96ba0df62088f3083ab122c2d38b288117033c371407389de13d42ca83f30666) (ReplayFast.packedGroup 6 0x12419fc5f11969012620780298726319c024833f069630f402e8029072a136a014c02919760cfc65a839318ce322c19185f119950cfe19f8bdc872700a40f88cba869700a465d834b072307c4633434b805232ec19f8bdd069601842108dad194614cc02a8cc704560d8c3838aa50d7230743798a9d0b12330a1a5c029197607ac63b433f805205860fa8cba805300a4651839117ba147c0f78c66805332bc2848c3d00aa143c62380f10aa2149c2a5834b06c60e5c1c98bdd196a00a40f4816118ee01e43278dc7069e390419f45519ca61426284805d00ce14045ee44db89b6322a28fc0491ce914265ab8bdd1c2a14060f48c7687df32641b28cae86770ebc2cf851f06f2140419d85510d561abc6e386ed0d920d342b483ef09260082202c31108090ab608b8196843b2c2c156403180620872126c45504990f7e25183de87af00e41eb418f893a063a01ac509006916862868dfe8b3312ec82743b589760ed2101c3b3040516560188b0285030a047f9429780620a5a2c8c3f708a60b8a2c0c449003d15162a284c28af717f483344d5861a1352282c505063115be59f86e2846b31d411a410d893204322b2c1e303e233ca2aacaed1699154e13d90728a930c3c3634235986a08d461d4537801e075a298c2f5044114ae0a183588a3b372428dcef70d3d141634f8d3f1a76141228ac493085d14163718fff1e3d140e2328ea6858f192c16344ff892a3d5a27dc4a70cfd13de2248f5689cf0bcc0c384b509cd13d624984ad1d2235e2277c4c31b0e0b5a273c1f90d35133631c81ef03c62fc2265c2f5209512a62c38c86870b119438c40e781ce2f7a126c5e11cd5091e1268385048d11ee0eb889288ef004c00480c488e305346a644639572069a230cfab07a6050c2c287b6883f0ce47c344139df634d46e44403892a2c3a1f8c4af1c3d0b8e1aa835885b307fc05c80df01450a3e1fb8e06843f00c41718b0d051e0b6210ec21d043e0b9a1f5c08500fe008a000c099007e00021efc5e11d823e0a1ecc52f1b16154c19243d58aa614c419a40018002351a101c001040506de00081b6879f000484543cb80023c6a1e0c0010b210ed600083d4876700045d3439f80021baa1ccc00116850d160008344870b00045514129800204a209bc001026d0db60008eee86cf00045c543578002377219bc0010c2d0c960008324866b000427d40238002008a199c62d18990cc62498ac485cb00041ab42c18bfe11dc2fe84850bca146420c42a59bfa1062147c6010bfa142c2bd424583e207bc55d4207840e2cac0f880311619081e122852b08ee12141038de7166d091659d8ab50a99081e70e8e0b082d071e1778495054a06520c7c3f708a2105a0bac0431dc5058e16d82cd0545038e00080bb0de9006600c80e318560ebc61340e387660ed468240199a3230cc1d88d0c802f005c5ec81e918e1005e0fa81eb17a1004616183188003006400b800100221e6c22a82e4803f0bac2f74017800205d41478017002200643cd87a1089217d467687970c0e1eb200cc4ff15ed0006000833307a6033c57b801f02ea0a3c00c802188863d5a00fc33300020f4c19a8fe1002e09c412c873d01ba1f3200cc175051e12540088331066e11ec3ba40178032004400b808706660cc410340178002005c265828e802f005c3f182e5003e1dec24a81f28033006400fcb710022139c27b819d0d02165200cc01f00320a3a00fc011002e135c23081630fc5006600b87330f32005c3bd84ad092a006426286db1a7634fc0008333066a1b8c06783d909763bec3f44019802e0f8c3f34011803e004400c8021089a1d1a010c019087e1ce400c843f004204f43584021803212f427384f70bca159425481c700421d5404fc2eb009f0c64753869e80430e6400cc017003200443bd802106ce005c00c80110ef600843f9849301c61b746a18d790fae0cc419b84a5083d008600b8019095a008435984c28043004400b80190ef600842b2401980322fb432a8b0e803333b400c877100020ccc19a83cf09761eb477988188033027c00b8565003212ec0278051857631fa027c3e30709006600880190e5233b43a28565009e12ec39e404f99da1d142fa809f0e61008636d8d3f09760142008c4950582005c0c7801106da1b743348f410042013c0da8756809f12f400b8403036a1ecc3eb80cd21ba18d2010c18f002e004402781b50fe5004621f8011089a1c52008c0210022166412285e102810e6600b844d0ead0db624a80e380020ccc19a80e28583005c00c87330e4e06f622681b5892a2c3c089c3c11b91038e26184a9079d027e09e85ec80a3005c3ab879915fe1fa2016cacf046e2f0200fc175051d006600c801702ea0a3c00f87e30eb6113467687ff0fea124458786e50d4e0c646e482ed0efe3b0c3da401f803205d4172846300020ccc19a8fde803305d400c828f003e00b432a801700020cd41b680cf1fc2037439a8acf0f2a09643cc402d802e18c46bd80fb06d9007e147801f0032000419a8fe10e6a16f41cc8cb6803f005c00084ef09ce15246648cbd0b4232341608b71019a0faa00cc1750032005c0728333066231ec63e8bd3191a00b402886350b2e0e7c63f85b3190a0ebc0da4019857e005e00b8175051e00645714017802e027c0ba828f091e12542488b750f05)) (q (ReplayFast.packedGroup 6 0x148604f85208ba3027c2e845df813e190a003c09f000d137e04f84de8bb3113c29e85f88b6b37bc814829a8b67157c582459f9a5a29aa2c4c5851b1115a62498bd6838f071c07480f715a913e625386d48967184c2bb85df0bb20d2c10185430b6911be26284618dca1a9c82944278d3e0c62036c1c318aa01b2027c2f1009d101e0ff83999b4a3b5a1bfc4bd1f090cbe3628b4c865b126475290b485d3199c36d870915b63ebc262416587260e64219409f82ca12b404f832f065a3d8419541a5860a0e3a0b2c551013e05942a8809f030a0cb419787a3096a13e20b2c499100d051e177814d0966118a04fc09f0aa2051c0d28810828f154404f87a302ca20843c481470bc506962a8809f0f120594410813d0fbe1e8c188819d0ed23ddc04f85510d3a1e8a0b2c09f0aa21e8c2a8809f0f122dc43ef837f1dae061c197832d0ad1027e0b2858902ca0ba404f843f0892110c3be878508c20fdc1ac8143029e05443b984af02a6069423a83ab1ebe0d1c01141a5830e12ec197832d07a2033c33c81a482a70fdc1ac8151097610cc0b480611f0e054c0c683ab1ac6101a194c35f06b105960b2809f095a0ca4226876f101a124479387f1065e0cb45b88d9b02aa1eac0c3846f06310ca669982e9813e11343a4809f089a12b40c3875f0922109c1954165813e0594221844d0ec60ca4400416582ca12b4249832f065a06746cd8f3909a60ba405285cf0c121c2434c81870b3d0ede09884e91e3a038c0a8807b02f9059604f844d02c90cae38d861e82cb1d7c19581650e9e159c1db416582ca421c392432b8ebe059439284ad09260cbc195832d07b61d641aa8b1b0d321c2478185b282cb12b4249832f065a1d7c1f1843b0db62c8434c409f813e33b40b245b3a10e1d3a2d4c4a507ee16ca2d3c6a309850ca62498d9b1e72029419487ba82cb059404f84ad0b4e2fb426184910f39169e2d385ab0ebd169e24885a8877f06246f98f3f075604da0b2c5ed013e169c1df8165026612b4197832d1e621fc466c87ab08ea123c0c3880d0d2e1c6c36e8621098216141ed8fe10ff917b618b85a7077e05940998f310aa2147e22a8fdc82cb34cc40b409f8b4e0efc2a888110aa21e8c25a81650fd6027c410851f100d027e2a881650fd61e8c25a813d013e1f7a0b2c55102ca3c9c3b441659bd215443d184b5022e05922f3c455196d178e69987688b8313ec2538ec1080904f609e83df09f516ce229841a8b530cbc1968187095e38aa2d3c5510f1216242a88f570f110dfe2a88493092e201a194c329065a0dfa2cfc329065a1e441bf879c8b1312443c042b5839e0ad22b7c6c30cde2d2a1dbc329065a125c1db8f0282eb134c5c381751e710d261a4818e8aa3154426b4569896a1a622a8c451088d149e34f8dc88a3f061c197832d092e11bc28445178d3e414a288c3471ebd111e2f58028877f0cbc1958efb09621b421bfcf030ace1c4435f83be828f0cac223837f028d14261788318828f061c197832d0966111c34b86cd028d1406043817c89f31a5c81d446186aa1e12214c55f15950fbe1aa846086ff0fbc367871d1df5051e197832b028e10a210dc21b052d0dd60eb88a086d70dd4687836b1a2d0dd61bf83751a0513c68518a9489b734fc69d856e893f0f2c23dcd870a6110ee24b845a884f0cb4197869687df119c232842687d70bac08d8f93032104fe17e813e87b30bc46a88fa087ab127c30c43cf824a038a1e5c49108b50f0618890ca876b3cf437143b388f6292a0cfc023028202e40cf43b1861a37921d7c3ed1e9d057607d8fe480c30574030400182ba00021cfc15d07d50e660ae83d4872705741ec40e382ba038a172c15d05c9080e0ae8202872305746ea438f82ba0f3a1c1c15d07950dee0ae83c086db05741da434b82ba0eca19fc15d073d0cf60ae839882530574094413782ba04da19dc15d06d90cde0ae8336864b0574192433582ba0cd2011c15d004509062248cec83e3082c34d41618aca31a20aec4f109f217a401440e79d2e3bea03ccc3f01ce307a036cb6115d101860948d9c809b246c7b489bc8067014c04b863e805300cc65d8029193201341bc8cae809b01e45ee803319760e440368cc3009a31dc030815d198e2cd454e8517007613ac60e81c91b5a14e46458ca30b2a2a946e18241187905760198cbb03ea07ac5ee81df18ed01b60198cbb03ea07ac0f88bdd18ee319c6458323199601b40198cbb03be331c0ae8ca3071e0cfa0aeccaf006632ec014833b193101b60368bdd00f300cc0b0406d806632ec1c8804d18ee0184014803b09b6322c19183830839013601981eb197500ce0198c770aa201341c98c46809b32bc0368bdd1cde328c026803318ee00a464c8dd30d6e1ab419e83af0762330c54e8c1c809b0d8c0268c670a2201e47368ca280f300a41f7406d80661402026c033069501260368e148067399c65780490066322a024ccaf01f22f72019ce6717ba3904629804d005232641bd815d0092311c01980790ca21ab421d8ccb0a123074292834118cd14260148701193105767338bdd0092311c0ae8e4118a50126296851f1f7a2f72014c52717ba012465d80291c3631da014c029009232ec0f185088aa3078c63345278052012465d851f83de142663383939cf6322a1a5c1e318ed012601484151996) (ReplayFast.packedGroup 6 0x1bdc708843c8a270d5471d43a989760f4c1e88e2707523c32279c4bb07a20eac82442a5854a106a244c3ff06ae047a242cd7f0caa089223acfd900163b4a22dc1ff06023b446bf441983fe38b4046803b1f890d3604e83d085c7062c6c1428f81da36dc23b8fca83cf124c248890483c32f140f58bc283b337d4032867c812b047c25d8e07012a081c173411f890a172c17340d589123f8410340c58926124451b40b98ae2076470240958b9610cc21b835f1b3d014622c82e2800b01440028859095e02e444490e11e8a146444340518172078402880cd216e00142568bed08b501561f08aac8057128c1264005800a00ac02881e103fe163c02a835507a63e942748095067d015601580b900a200140f0858f00aa15dc1388b9f03fe0c1c5a3811f08aa12ec1fb81e70272107420c85c308ea3fba02ac1ff1ce2153c2db84770c9900ae02881e1019a02e40288271000a07841ca822d03fe0d54652842306c62ce41a686b90cb2015401584bb07ee114c6f6851280572ce40ff83070056388c1218c7903d6393c65e402b8b26108c1b18355194a0d3435b867b0bd20dec015828e812b06fc74e8c6903de2f7a02ac307044a08a42a781bf018a30fc04a805501a9078602884bd21be39620cfc24b1c2a16e2002c00508aa0014229827100a2067c066811e833f12f402890df000a39642298394800b014429a8139000a00a41fb84f3196e2ce413883070976067c0f08c79062a149c1aa813b0b1a35ac2e18e23083636e471d4527839e21da279c00509e60142002c53502b6014414384231cb20e541b184bb06aa329409c8ec71892050c1a686b710aa197426480051a7e149a29acfa500a213cc25e86351f49080e29a85290745079e25d83f708660d740f382028c7711244c945db97da131a27ec44912cd10b6256846e838f12540e34209892612544af405180a208242168f4510b110b605c84fd041310b4028845307ee0b8c05c84bd041218c41388cb107c61712104c57709460c3c30c85dd0bae1aaa028c0b90412014487088590d62166625784ed9692130a028c0b9085a13b4104869900a113b631d820907ee10b421f909f09da15dc251830f0c3217742eb820306ba19fa276c2090172427c25790b70d322f5a104c0b90b32082487084ad098613b43724599885a1acc05c82090bb601462bb830f094618642ee85d706960db43558b230b320142359c2090c7712f43188cb708aa18ea104c209085a15dc18784a30c3217742eb820306ba10fc25d8ec701721aae101835d069612ec1b686ab00ca0282104c0b9216e082425685230892145444b420981721acc85b844904111ace25e83e307d213c428a8a488d63112444346af87c613c2355c30f0aee163c2a48d6107a619560208de28c770aec64645db87c60fa40da89608277116409d445b898a116c34c85c59e8a26b2291c8831102215c28cc3db17ad13f6256861f0e4213b635383191b9218ea216ce59057232321a7c4a307520eac19b812908350d361a78dd3069a015463c8523187e102c66443c3878610b21cac6cb19610a761f4808a841312b426286db164e246c4cf849f136d06ae15d8f8c83432fec0f48ce4806b0cdc2e0402b850e082427e81c118d206ac01a802b19360e545ef41778dee10f209dc3550ca902e605c84a70bfa05dc0c484bd07ee04ec14e81a1087e37cc1d483ab066e0d741ac867f0c260df6226882883e7113441a41a1817204f41fb81a1094e17f40bb8189097a0a746f983a9066e0d740f9849110ba0df433f41f3961e07cc37281430d4e3d248298856850b0a142768dac834305dc1868889092206741fa8830817302e409d81a1079b1ac45c341a1817205dc08fd0e30d5d02e6355830d094a04ec22986b3170e04cc2698519034202e430983cd1bfa171408f8f2b01810f3609d830d094a04cc0d080b90c26134c22984e9079a176c1cf835b023e1b5c03746b388a612f43188177216632dc5b8844d105e20c4217883c879b0c3409884e907991aae3558069061a0cf22d4cf5f1bfa16a2358cee309a51aae355843f02ee1abe8598f568d570c341f9806506790fce1fb835886d70dac1f9469987d242c20f9c1f306b11a5e1e4843c8d030f8c56a466f887e1512309c1510cdd0f360d080c1817203021d8c5771ac1067e0a8843500c605f20bbc6131b361a045b8830d097a067c247849309220ec469880b907ee3d1409b835f0cfe10fc208817709e2007c52a417782ee0f32340cd9b0c262dc40cf84910b5623b20cfc30d07ee1294095813b1a62067c1af81f30cff3d0c1ac46139b362dc430984bd0cfe113415d830d094a34c46468c810c6a18c42088577080919fe45e88b70922118422d4613935a12441fa88b8853b2d740bbc4050aee18d20b5caf10aee189c30982d5044a024c14e9018821f3c646b283130be207fc0c48f311af615ec092816b02ee043c05c80230cfb0d7c21c467989ea215a337c14f0045198674a8ef48cab02840a88e988ca319a435090528c9f395c829464d9c2a092a060c0c10045190e5a483ca8c7f124460c4639896a013a312c4ad009d185e7e3871c8c0f0bd40ca45f1861a42022f6c493098a361478145c78cd2171a2f1ce1f1c2e3d4a1f8c4af0c9a0fc221dcfe70cd21b7421d412f825e03041a8409f822a008a019c09f0065))))) (q (q (q (ReplayFast.packedGroup 6 0x47c493435780d6236a1a9c157021e265424884ad098a1b943539053131e372409e891482af043c0ab42a5826e1702087c10f054a2b8c1ab835321250d5e1a98491092a2474226813d003e26821a9c44d09b6022a152c10f095a0a9424a8491214a26b44ab844d098e1b6c69f8d3b1eea1b8c3108889019e161401a4341813a0762194c58d071e0cdc2d78404806b062425383fd0bfa0f4c1df835d00690b461a5836c854b0254087c10f05a20ca424a849103ce22b409e88e5054a414a194c2d105bb12bc26284db0db50b4603588bc83db033c11b81ec854b12bc34f86a51a7e1b040d384c7028611242c888f6852b041c01940078cbe001a03fc307057e01fa126c103195a1ba463641ed98820f4c11986d919d507ae2f68f030ace11ac5f441e5892a2b8a0b4c49103b9058e12988cc82af01ac5104153889a13fa08fd0dd06fd043e03588ec81e711342f740d585da0c6205ccbf712bd028e27a88c8812b11340ee408d811a289c13789d2811b098c12a89f480d71244571405f84ee21bc13589dc80a303cc5e9403b8622129c7b18de51b6a0762013c18920d5005e00280171d9200140138017007612f401c858f023e37ba01dc05f000a009c31390b3002e00e406a90e6804f009c00b8005097a18b4087803b052a0b7408f403b800a005c18981ff1bde11fc6df85930aae0fdc22a8328804f001400b831303fe12f4013900d0c5a17f47dd855b0916355c14c83de804f001400b82d1004e00e62458ad9059d009e25185fd07ee0c4c0ff830105ce076404a806b07860f146f74017800a00e400b85b1000a0c0401c84bb1e4e11541fb803b00a20d54703813b02a2054c29785c30836144c6dc8474802f12ec00280391e4e115400b80b9056e13a4007835b004e02341ab802306aa055c27980a28173001401c80170076115480e83f700a20d540a8815302ae144c152403b80be001401c8017095a407479390e10a4600ec593867910c100ee3848ebb0075022636c8e2e8073001400b901d07ee017c01c84931eae10fc871837d06aa19fa03fcd43087100ee43f8f2d10e500e643085ab1079009e01d803902c63a7200bc027002e11547d4839518f207940f58cbc802f009c00284bd08aa3eb431684a3049a01fc2c881e5002e02e41cd81691cc6045200bc30106360adc00b407f8a9a1b2c04440178e1a005c03f808502da122402841e5804e11641aa84bb1bf20794627843283cb120c7f040279f5a0fdc013842318f20e541b1835508a616447038ca506a61adc35681e503da3f3424241ed857a06fc0e08e5d1c522f7c0f68cbc83cb0d8c63481e50aca0d041cb8c9a804f3eb40134089995207ac6364027800a12f431683f70946022418d838906aa114c70382bd1f06009c2bc85950e1502261fb84bb087a114c703848506b60222242c57119c614a4741443d8a9a02442b843898a9a024400b40898712022221ccecb0b8d015624880548833161c5e043fd8c023fe2190c22b168e089202fc00500be3b24190434583ea07a46794321800a017c0498345056e0c0419082d520be067423a434580be3eb463c905f1fae07a45ef429b8b7a16ec1e9850b06aa0d742a5417187fa10e2088c61300a1017e002805f071a044425e828f023f0c046b28f1903fe0c4c08f84bb068a163c14d84211ca210f40b88432868b038418084bb1e3207fc189811f0c5a17f42bd810f052a184424683c705363944142814f0d2d0a5e0068284852b07fc1808484851f37bc3b680ec8223017c002838d051e035425e800500be0e341478355062607fc316857b07ee01ae25d806b01c2367c21e85c91ad6044414d428f80be00146b28313060212f414784190a6e0af2147c00500be0d141038d65062607fc18084bd0c5a1b2c591828f05ce13346d4829705320a543088ec1044513361808207062607fc17380e11b3e12ec08f84a307921a5c7c884cc868b081c25e83450c5a163c6f780e105c90d16180831303fe06241738d651ec6129c6bd8f3105260b8c04a84cd07860d1206ac35509760c4c0ff83010b1e37b47f08def0536035424180e105ce367c08885c90d2d133625d831303fe0c0408f848d00d603841e3833f099a0a6a035c4bb1bde11fc2c9806b1c4210f2266c5590223367c36b843c812b12ec04a811f0b9204442f4835d08690a961fb82a51c0d102e094818285b70a5c11141d98bfa128c6f9411587ee15aa050c2db022a0d5a02fc05f000a102c05081d900ba055c7e841d98816017c29a90ae8143102c02f8005097a076405084e487af14a471340a180ba0d5425d8301010a11646e78df51fc602841118ecf0b9a0adc69b843905a60f5c26682a689cb102c7eb81d8899b183c31641d988163c9402f801708a642bc7c381d90a1e38a2205c05f06aa00142898db701da13cc66c83d70b21055e25d8301027616bc7f1405f800a102c313854d0976017c7e98157002d102e02f84bd1fa618b429b90af1bea019403480670016102c1f483e30976384c00b90330b42133427885d31491102e02f8fd3215e2f546fa81e900ce31b20abc6d90816019c050406389ca35ca02fc005060203b40488db7006e0234009805f00c638ec7d581572091030609580c08a6b37d4032859087fb0ff42f444158df2105430c435b80be018c763406f86b601ba293c4bb07a6) (q (ReplayFast.packedGroup 6 0x28e06a88d2809f23cc6e488b0806f00dc1b180a3009e18fa051cb49095e124400184c5169a130c1ed843f11fa03741f7403786c600dc03583db07c63d14419403781460ca400180a3006e15dc06e858f1e7e067a051c3df01460d8c001829f0879112e1f185ec887b005c248843d15c60f8c195883c887b124441583e315c5028e0018363053e028c03583db06560e5c47f40a386a2235421c80a3114910e62578433964e0ba2216c0dd1c8d105605f82da880b24a41368950806f037425d8eff0202040c1d5803687bf000c25e863105350f5e1898723027a0af21e2c6030c59058e0ff83c502c5048e06e812282570c0c44d812b01c50f1605f81b487830c4c3918b7105790ea606e858f1e450a6e06e858f0535091e2c2821281b33db47dd855b0af2122c6ab8e2306760364123439781ba163c09142e985fa1244174413f8abe04fa1c9c351062603742c78f5d06a704040818037806e032a1a8c31303fe3ac219bcb7109ea239214ec3a703b107ce1d3802681472dc405141e7894a390c1d28e4482ef0d540d481a7019e050c1e98513072605da0b1c303017e1354811835081170f6c1f18868800b0af40494003800a000c0b188db10f226542268f45164e426c0454163800600140b1849503e6079c41a88ad07ee22f4152829d087e19fa0f9c44d000a000c0f9829d800a000c00b8255130a3d14593829d13f107ce2d5885c82c700141d4403583e63d5a001c0050006058c4ca8f45006a0cdc1a1cb270115058e001800502c6123c24a8343138224745ba825713090d0e00180050b56240c1a18f450e3e23dc1ca864482c7000c002816313820d4c45e4163800600141fa890306862ab438f83950cee1b040b14003800600141d48495072e16ac4e1832912390e5e1cb890487530ea41fa88bc87530f041d443c3889223da1e0c44d1541000e0028003077f22f424983a99e8a13dc47b4163895e06a40d384c3019e050c1d44005800a01ac1ed816309220efc195c4ad1d223c0a002c06b07c61244002801707ea20aa002c06b02c600141ed849106560efe7ab83bf1e8a113447f432b8782124419583031eae10fc60483f7113604ac33f835f01c50f06843832ba18612b422683c10656228a1e0c3db07823d14455432b875a0caa1e0c3ad207507ae24881ea877f113446243a9887e4012119c5751bc107b60f68585019e08ca126c449089a22ea119c23304990e3e4698f0312210c962af856311a9058e00281630c4e0c142fe90c3087e128c6c586150ab615b42b985d7034a122c6f9834b06ba0f5c2de424184aa244a0b1c163092209041928ae2866f113422488d8864b0f6c1f0844d11f90a962fe80270756128c0c483fd06ba0d7c19b82a48483058c248816907b60f8447e8aa11375058e002830502c6189c861843f09460fdc6c58e070ada0e4c19285430b79058e1aa806b07c2430c21f83a9019e11340b1407189461442027c3e107c620ea002c3bf00e2013c0028241095a16ac1c74241920a090447b43bf800a01c402784ad1e8a0e3a1d8c2ed05e228221cdc04708290a5e0048296811b125c2d9405f811a039402f40c1861a03021c6c423088d0b6e18783b082bb005c223405d80ba05720dec0e5071906d66b281ff06260b3c18082da806b28a41f38a34800b00d42fe804f00e200140da8189094e0c44194906b002e3dba0dac44d037a12bc0da893f0736033c0d48d3f04a61a7c497905321ba252a1cdc44d036a128c168834d04a624ba1a6c30f0aee1862168c5d70bba0b42002c035009e0d3400288db11ee22f41f48449106a05941cbc3291159059624a802c806b0014027834d072a01c436584bb097a0e5c0c484a706220fdc01a83fd0c6a37ec2838b5d1e0a15f40b28411017e13ea1cbc397138225b41b6c4af092a0bbc1b6439787ce0984514439591ee0f9c481434d80e2013c1ca835509760e6c2538311072e005c1e08d7b069a39121cbc071009e0e541cb832907373d140dec1bd12390d4e2c38352872f12f431a80cd03550e560278f451179058e57b88c2809f0d8c00283e107b601c41ca804f11b222ec0b1863911fd058e45d8b270d3e058c82990dd11c5013e0388397095a3d1402788c4872f00141ed83e307c20e541cb8f4510510e5e0388f451dea1c8419486a71b92228a1cac8fd1e8a230a1bec49306f90e3e45e909306fa270a1c4c2f105de25ba1bec2f106db11342a2433d892a0bbc2a2407186fa01c41b688ed14c2112c8528f5680e301c4002836d06fa1a64444838906530c44253818907fa0ca401ac3111e7e0cf401a4389935a0e244ab4177897605da1c4c49511da29842258aa086fb17141b6c00507b612441b689ab0b5623aa1b6c4ad06da11347aa436d9e8a22e21b1c49107e90d4e2268bc082af2d2c08fcef70ccd01c60028071135a29bc1f3810f9e8a2982038c00500e20f842d589b280e323b41f088f2800b043c0028070818b157c8374071818a2b8a002c11f02ae043c1b18005092204f4226801f143100161b1811f02ae0d4c257810f098a2b5436f86e5019e198c353905306da113407982ed13a2001405f84fb022e059c03880fe86db04f408f4363823e055c08788db092210b409e88d6823f043c08f8357892a124449f411f821e055c1a98357095e131437286a720a6372449c80f305da) (ReplayFast.packedGroup 6 0x243c480890d115e3144171409b81d2038404d88cf04d2240a04dc0e901c20d8c14d80e109c6067c09b84a100b20c0c722809b036a077c12b826f1059077e4158263118d06d60da824d1e061c241898da4836b157c41583e5195504de2af8136833f067c2af80590a7e32e472a8c6503c607bc6558c7317b6168c0ef8cbe833f067c4528f030e122c9c451419f8abe10a4084838b01621c243898d3f0c963df40cf81ed1165067e3a680e5045a0cdc45941378192306c09b80ad0156229209bc827016620aa070c29b036a067c45e883512063ee446d8c51115a3a3416c828f01c204da0cfc1b50536067c41d821f11860f0471c88de843f20ec4588fe70cce34fc461883b18a23dd446f419f836a067c10f882904c622d2075ccc501d6332210fc19f053606d410f84b5064a098c748904d16e2235a192c4b5105a35a417b8b71105d087e0f688a71f72209a0f6d02705c5067e14d8497036a00e40f6819f11463a3408b821f1df222da10fcd6503fe0c4c180821f0531067e14d855f071602940cf41ed85360f0419241b585363b640da8903115a07b446d88bd1e421c6c38f86690cee0ed456d41ed9db222b462888bc836b0a6c0da88c31db222c425c869d0e3634ec6a18ecb1db222c43338adb014a041408082270afe3a220daced9053606d40f688a308521c2469d88b51f6a133c45f41ed853606d476c80e5096a0b8c4538ef10e3e12e433b86e303da0f742bf88aa85c712d42af82fd08520e2c6b487090e2602c43a98d3f0c962ecc3718295852a3df20dac55f09163b64180831303fe0c9445182fd08520e2c38780a50d0e35fc0da822305c622da192c1ff0626157c24583011f6e36946288709209a22a471186d700510b8e0dc80310ba635c214dc29b11aa09a4488429b92220a6c13a883c85372314482891103ce23842c38f210f6e1c7c0a186770dc6033c0f68fc907ba242c01488ff200a10c429341e781ba040c3b68dee83cb041c29040e983ca0df4074890f05c6241476c84e3064a0e4a074c37d071e079c47888b911da0cac41883e50abe125c59386bb0e1218142e7869d0e3e19dc37180e907760ce40c741e7871e0df414d827703ce20a21c7c37d03ca0e3c47888ed1db2157c2718392871f0df40f2838f12023b6446784e30ac20e4e3178cc4871f09b41c78ed903ce22ca1c7c1e711810df646189110c7223ca1b1c38f1ee6230a19bcbb3052a1b8a14dc2771069079614d81e485c723d413b883c85370b8c19b862f05350cde171832b1f92242a195cfc911de079c48442e3918622e445188c50abe06c214dc29b09a2243a14dc4d1121a23c40f3c4971ee603120f2c90511da18e445e40058c4e00120b4c9ed1696255209ec1bb1825017e02f887c82170f84085832e824727dc69689f48217158c74d40f783d6274a03ec8671696211a035cf0310a100ee0018446806b036c03e4003806e00d401d88ed0006005c41a826b119d000e001803b006e01ac07b8495115a04f4472803501e623b207bc03b01ee2b8a079c51b20a5000e001806b006e00d401d88ed01e610540a088ce81e700ec01b803511da1474456406b806e00ec1df8904807700d40858123002e01ac0c48037007603ca0a9c2ed05d6278a079c017097a0ec4318844d19da03cc65b889d08a613c2091c06b02463b0c01b810b0b5626140a0c2ed0257146c18c4123806e042c256837d0b56270a085c035006e16ac4d6409585c60502041c3e714c1012606e858f07a638f4024824a806b025401b80351206020c41a83ed117a2c9c36d8f450786131a041c095006e00d40018313097a042c04188ac821700dc04a8003117a039425680350eba08b424a80f715fa131456a88cf0db61b7417c8d3f0cd2064c0ca8bb3005e0a5207bc037117a3d141ca4095897a00d4001806b0626020e6c883d70c5901ae01b85ab02a6247201ac037006a22f401b803500d6020c41a83e91e8a23da041c037000600d41898083115a364431383371209020e01b8003006a03943ae8313045a125406e84bb0b1e3bfc091903b1b2e0e9c47b8669119e3d8422482d7159e3d24057810b006500d601a83c1000500d601a80830536000a01ac08300060a7c85b8017019201ac01b803501ee307a041c627216e0fd2035c06b00060c4c01b8d91010607944564083806e000c03583131b22025424a85ab123901ae01b8627095a01ac45e8569120901ae03580170006020c181858f03cd020e31390b7012901ae001858f1e7e04ac1c9403786c600dc04188b900d6005c414826b116501ae01b8363000605a446183e100d505a61cb806a8107000c01b8363095a020c00b8829116605a4461803706c6005c459824d84de20a20b4c169053e23120b4c3e3015a12442b384691e061c442c786bf077a09341d38fe081070d8c01b8003065610f423a803706c6230c00183d700060d8c01b88b30ac6122c06e8169049a07641d581010206020c065416987c205a223acec303fe0c1446183e1095a0c4c2488bed098210fc1268eaf1aca0fdc25184751afe0894292861888eb128c2ad860f0916106c20b857b068e1aa221ec03706c60cac21e84e3118a230c1f0855f097a18b4693443d80060f7e25e90548657000c14f800306c600dc4628351065622ca1cbc3db072e22ea0cfcd65036a0af203ec07d0205))) (q (q (ReplayFast.packedGroup 6 0x4565b880048137163c1094005800a02c404d89e7022a189c1828e8f1312276c0c381cf096a09ec158868f0e3a188c699893305ea08c40e54115813600140ad89f30022281204dc0b10136045431383051d1e094450d41158136291c002815b0022294204dc4a3000a34cc058820b0c4e0c147478f290c2a026c2e7827b1a6641e4179820d133228cc24c80b30376418c34186890d16192c23882b3032e28e40a1811708aa05f408a808701021be2106c27b05e607e40e5420b841609ec4d8820d000a34cc4ad8a6d096a2d2c3338d3f1a761a2c800420d841626c42738a24841700140ad80110c9e26fa0e5c6410d1a3af204dc9212122250a002c0b1000a026a09ac6751241026e04d813513e6234449989e720a61a7c28184ca826b026c09a8a47129e0fe4528413581360aec2c1809b057604d483c82f304f61a4c28b4135841a083c1058c15190a072c62e409b8136279c4f9864f1311026e04d8a4711ce26941768d40813702c404d8675136217d419489c4816304d40588a7906560cb478c82b7147a073c2238fad18d50cb609a890d0b56272a195c13514b602c453c8a0f05e6272c25a8ebb036a28f2188c7770a990c361828b2f06390c0e1818a508403021c1004303937e0a4e0c384b50d350a3e2fb861e826b09a405889f3051e04d478c82b7052504d613489e7016227cc1478989211e0c4c83b8134852714fc4ed8c831bf212a2147c2691fed09f62d5801c849b19d450d40b18162272c12680b1862e16ac05842779e960b0c77242438932132a11dc0b1002208bc6218ec321ba253a117c64f05d6266481b84268363061c175894304f612d4117861e802306c400e801104ca279c1278f9704ee2622008c265047624cc4c482eb20ee004412185048477129c1888d311af60f3c03d8f00836300740d889db1a660fe44a141b1803a08ec0d88253188626220d8c253036108ee13d82eb0476145a10fc12902f906c6499824f13cd02c600e80b103da26fc5498a95043e12d453682f104fa28cc10e896b1b1216740d8421d83fe087213ec26114d9087e10f8a6c83db02c40f689be843f2a4c1368a0483db02c45368a93096a09b45028ec312d60bbc130821f146503162ef84df0ba209f414540b1816226c414980b114f629e400e80c51ee62f32062c2f705fa0bec523895b161627ca058c0b104e6272a058c293003a02c413981ed03fe0874147897681630a4c319801d01622a6c51e82f1092e0314843897700fe2d040ca8faf196103161298a0e816312d40f682db0162031216dc0bf061a066409285f106ce03f40d6829581b6008a062c97912860bc46b440b1893212d40728261147e1f3c2af80c507161c2438980b11a7e192c5d9829503510a4e14982db060626c2193c1ff1ac2088c81780fc864b02dc19d861300f60602181c4b5061e29e431a853f1dbd0b8e512825d14f10b6e4f9826914f10a4e13982d905263b0c1398977051e272a16cc25914790a6e06e8776852709cc1328a0e847308e4158428f85de09de25a821e849b09b44c4421f8b120042100c45f030507be03d802283db354c80441af81b641c209acd331265049e0938135004506b61008eec833f06b40d7869281c335940ff83130af63cc414982bc81a735b42844011896a2bdc30f80cf0e3a1c84125868f0d4e073400882b0803b154400e407f89b6199a00ec01d00fe0384069829f121e240424b83511072075c47381ff06260e6446040d39202067c487849711ba2304069883903ae239c0a5c6711ee9034e46e8901033e243c07081ed11821d9c34e871b0e3e2bdc3348677019e034c5d9814b064e148445741ed91ba0bdc24b827b04763b5a0cfc07f003a4074070c07f1202007446880e1053e243c80588c0821b3dcc30640e19182234448080e12016243a070c07f003a03846d188e681c3139c46e40a389b61a7a03fc01d120201fc41c81d711ce026e478864f118101fe051807f0146026c478841505b622bc052810c814723c446882ed2086230203fc90f092e23c403f83d90ba6239a04dc09b11b901fe47882f106321a8403f865b115d026e12c88f0803b007404d80a301c2067c0f688dd0072230418981ff0af609e47db81cd20b107b600e80e11072098c486419f803a067a0dac3131dcd038600e809b0146240448688c1036a22bc09b88d103da0c4c0ff8fb703de11e40ea80e1111907be2bd80290b921b5a0f6c90d04ba23720efc2f50d3506d600e809b1d86067e46882691219028e00e80a31d5620e2051c01d0136028c460890d11e209b4468890d196223c476188af05de12d42d18d88814718d400ec09b1e2600740cf88f311862c9c34f80a2833f09cc13488ca826f3a945a5404f88ae3e1a00ec01d009e20ec13888f2809f007413982751061007676c804f1db2007447688ad188622f2027c8c31cae013a075c33b01fd007604d8e4b003903a618786191f064062070c30f0af2143430c401d803a03841ee853d195203a4294802881d30c3c2a38e770af20f5200ec01d01d603a429e854d1951007606e8101014a04dc2a683dd003904de47588ab065a22ea075c3dd07ca20ca074c8eb04ee20ca070c8eb04c2236204dc0e1013618b2070c09b1202243c486855f200e026c480890f121a157c07480e106e623742c380ea81c3026c62680e91182) (ReplayFast.packedGroup 6 0x27406b802d0866092e2248954813b00ac106823b08aa035c04e85988477005c423888f0212219a111c0030056429422a815b14e21f944ab82230452112406b8a6084530bf42578acf1e92130c6c381e4844712bc00b88890bc627ba109c00f096508361f183f082cb112406b898281ef01bc07b86250432424c001825f10c211547ab844901ae26f209fcb07000503de4d6800300de086407b8455097a035c31889ab08920f6c68e40f7802e427442c409d889229a2047c493092a249202fc05f00de2dc4047809d01ee04fc4b9836d12120bbc2578165087e11245448139010e05ce7758462827f01bc5b8808f013a098407bc4af14ea25641bf8a7705fa167a04ec06f011e017c5b8821904b20272063c62512f5027604e8a7d12ba031c21f844d089223cc06b8a66818f0bf424987ef095e3d2456784c30dba19a40f2815b00750276257809d087e031c001844901ae020c534813f14c1035e1fb84bb06aa021c1ce834702220eac06b83d0818f11247a28954813b12f431b85e70005020e1f08082811f01bc04789c704c226ba047c06f00be2dc410c808f04c218944e7408f936624644da82fd0006027421f84491356021c4d683e10abe34b4235841f011d02764d984950831017e223801700bd009e063809d004d01be0378a1900de03dc50e8173127210e44c7417382e6366c01d40f780de263c07b817300763b0c49c84951eae112457b8a17019e1dda0f6cb49169905ce037817312722744037898f026e28620b9c06f00760834037826513a103de037887302e601bc07b8939023e3d4a07bc06f04d607b450a40eb8c260c940d6406f807601bc15b82ff0426124c07584af01ee04e41118d3705a60a8c1538447037e173c2748455064a05fc73081430ab638cc0d34223856e04e417f8d37088e0b4c108c455032b40546a440f782ba00ec109806f01d612bc2498f2701ee218c49382fd13ae0f8c7a6822081ef03ac15b82ff01ee04240ca843f10f2083e09c82b71ed2173c79d8f34832b0bec25781870926130c36e86691a862cf40ca860b04f2084432040f79e4e03ac2578843089624fa075c0eb056e124c22381391eae18ec22c859a81d7083c793891502122652037c2130c4a00ec1098223095e08ec21f84490452287c2748a2101ee24ec08482e913a634fc0ae80871f52069c0d48143019e01bc07540f7876e0c2443a815d014a0f8c07b423b8f8e00ec1098223095e124c0ad84c30dba19a4583893b05fa3d240f28ace8463079433486a10a11079602981e50325088e3128990842700ec10982b70446111c70481431f9d088e4cd802b132e093c0d88914842700ec10982230462110c2248a3b1e8a28ba118c02b0452110c1278c431281088e4cd84430056265a109c03b042608bc1118a3b0042123c24a8d4f128d088e01d8223049e0d5a111c231095e00ec26186e50d4e093c01082228463288c7f486db09ba1244510422f932e00842488994842700ec10984af04322c1c4a3849509d908a62218a22844737244a04219805600ea109c02b1335083e0ae897c841b3c9c50a41ed9e4e00ea0f3c443217107864ae82571255072e1f18f4e8363110c27f41ab88920cf20b9c15d13a1056622a840a826b07840f481f5184503662b380b304323c0a04fc08102e6027a050c62d1e0d0256006800902b101260d68022800b0254002830f0bfa028402481ff201a0c4c06c4049812a033405080490c4e16ac4cc825d1395028e171827305b1028605080cd0129028631a809521ba001204ac0491f6202840d5829f1e0e012400280a11d8604d40d5831303fe056c18785fd04f6111c0d889bf0932407c05181b90c1e184404a8222836341f40e68fb6835701247d880051d86012409a81ab049a26620d5c2f5206e19d43339085137d025605e80951d81028600280a103fe06ac0d7c57701d105ae06e837b04950286050900f0091028e08d82f5030a407c0c981b90cce406c11240a181423ec402440a1800a0124761816b0092001476180a3014106ae024815b035505ae4df82431241028e0519052814328cc4a182431435012600280a1061e05ac00280a121ba001405085770092001476180a10aee03a40fb81af144a291c4ad818505ea09ec0e541af83620284002857701d207dc761823b035e0bbc18141b1936208bc4d241af924206c44a740a183da00740508093056e3c1a050c1ed003a028415b830c816313a4058807b067502c605b84e90c263eb40d7833a814300140f681e7014202c410780051d8641e4106825d1331083600284b504ba250c50d81df03ee03a625180e88163001476186110c1e083c052825d1466250c4cc8a1b093212d417a827b0c3e3b9438d8a390cd20ab476040a1800a0c3c05881ed003a08340028e61044e0c3c1148011020a0c3c040807b064605b423e861908e60282106c6110c1e0834107c9cb147a424452d420d803a0014761907900220c3c12e89431332286c25a82f50d3609ec30f81f71dca1c6c111832114721a140dc90651b1d04561ae85c2816303741934011810e0412002c1151fea0454502800501620074105801113e5082e31385b0822b001408a8da30161045608a89b114da09f4002824f026e256a08ac005022a056c127801112d6310c4df4115803a045417683190b561a844908f71137d)) (q (ReplayFast.packedGroup 6 0x278c1f08b4d15aa1b6c36e8d3f0cd2001c264423b895e00f4136892f1252088e2308b4c82cb05944c5892307f227020b2c01f048208ec1368985087e088c0b28986844712ac2208b4d13061b7404381cb8cd203fe86980fe818712444b6401f803e1254248896d04da24ba00fc01f095e130c36e86e50cd21a9c061822320a600f40e589e88447088c12640c3803e12bc26186e50d4e1b743348f49159e056c1369053000d007e11e801f1316030c4e04241892a124448e401f807a0904136898507c2007a090c45501ad025e2fa894080a717d4498400780a600f420287b11a5e42d401781070242025c003410b930226cc4d680b30215093601e84048483269c136897e847b248c11dc26d122508c677a871720c508a617584ad0a89088e25782eb0a890866222860680970d1c20e8c55009507661fb8455069e0762107c47b098908361798318841300f44f7849f13bd07964978253127d072e1368b4b14a5069e09c82008283185c77d40a78dba19a41298e84807b0a1c001803d0076029c58381a70282244a0d3c51d014f00f401d8f19160e260448c80a70419048e22484c2814f00ec78c8b071232125425e802b135e110c05381ca807b00f41d48122832b1c243898d3f0c96069a0bdc03714ed048e0bd826502f60a1c01d8b0704522f1c091815b043208240ca820f099208c40f284dd1261079625781e5084d083e37286a71b92088a0bdc12300762c1c78c820504761254114817b041e042426e8a6a847700dc4ac4229897a072c01d4123850e00ec583815b0056048c1328228846319a435090c084532f1c2578219032a13240d4820904e624d43e08230844709cc49a420984e6284a091c28700762c1c78c802b041212bc0ad812304520bec11187090e2634fc325823b034e257211dc28700763c6410484af1a7e056c6968957034f069c0f2cd3f030e06a40cf81e48453257c53e832f14e1048e257892b13ee0bf409189ee84473c0c1b88a6e841f137453b417b8db61b740bd8d3f1a86083c1b88cdd14e9083e0a68a76840b00dc4f841cb9e323e120cacd3f178e109a0bdc4af187105c62578d3c825b12bc26283ef011503d601089f0814f00ec05384ad09861b743348b4b1359030e5a586690dba100a053c30b056e05ea00bce0915ee005c34e407983ca2eca026c4af09861b740c382fd014e08a201ec03b00f2013418581391f06178427582a9215a0aac0bc82d304fe10747e0803d067d00ce5d980330dc501365b8804d018601e401d844709d203d42248205112d03d601d813902e2030c026844701ea0adc21f8f470b9e065409690e11ee61e3a096c861039620fa026cb71007604e4061843f02e201e425e8195009a12bc10782ff056e04b47a385cf0446081427e86af1e9d088e01d849308961e3c7b487130d8213141f4820512c1083e01d84bd088e13a4102863101920e1c125404d832a00ec09c80c3087e05c403c820f05fe0adc0968f470b9e1124102804c841f2464106c20f13690656061817100f2065410642198926125449b420d8076112422389ed09d208161cf80c90409030e5b880c302e208340ca90e1095e130c36e866900f90836430883f10a6072e084885c81872dc40b880c3032b3c6401d40c38412030c25781950396112c7a88956839712bc26186dd0cd224ac7f389ee818726040618918832b257c7a889f682e30654138862510c101e601d844700562dc4106843f088e00ec0b882b7039612bc09c817d0286086403c80f58476222203cc209007604e40be8143097a18c40648bdf00f2307c06780f5217908665e38462841f04244d641cb8076072c0b8420d888e00ec0b882b7097a147a0e5c2b7214106561388b27211a109a0c9c4211b5a14b41d1417b8c4e0c7a0b8c03b1a9200ec098c455088d01f603e888881ef3dcc1b840eb99ba25d205cc34517e9027617c8495032501260b88434806f33740a68d3f0db63ab426e8467097e10aa00bcfed03c9000e223809d000600dc07b80170b62012401b82b705fe02e418e406b849a3d5a00bc06f01d6368c0988017095e1244106806b10e210cc420406b8922083459386670e122d2c03540eb806e0adc17f80eb0b6234dc169817b009313a4007808100f601220bdc195006d03ae6d18017026203ac256817b10a610ec4c6417b8212072c43041319e4e00da075c241107d02e616981948007027400182b709d20bfc05c8d3705a6115409c81951a9205fc04080ea817303dc001815b00de02e404e8da31e4e42dc0988e39113a1cdc11484491e8a2242098c84b07e23d141d040f7813a03dc00140e389d204c478e80b50176038c309807b02f507be0f281a68173027403780b90005065622a8139032904fe04081ee81730adc05c80f70416424c7ab8449027208044db40f7897a00ac32b40018002060205cc017017221744c284ad1e4e24747a8843f1b46083c4e140b990ba270411e8f27092a247204ec09d088d02c681d86691a8602e45a5843313ed01260588048813b03dc04e806f0006086409f802b04460574248802d18861894126c43f01ae13f2111c003049a088c21f844901ae094c3128a00849b124410684bd019200b42248631183e3d145984223892200b210cc0f7013a04fc10c838920850276001802b214a115407b84af00de04fc111820d0476) (ReplayFast.packedGroup 6 0x27c05683e3098a1b7435e80d5088d027e016809f012e009c35880b59e8a111a038c027012e00b4224810f088d009e04b80070266027c01689ad10b202b41f1844903d6111c4d589b500e217f401384fa812f001c099803d016a124405d80ad07c6131c36e86bd012e115406ac4d3170e0b0419c81f3077102ee05a8491013e00b42cc8858816b001c01e802d1a66035204fc02d000e00f40778133033602ec05a809f03cd03be0038133033602ec04b80b5816a0f3204bc03d005a001c69980d5214a025c26186dd1a863c0c0bd89b481ab42944d68a4314e212bc2d3409f82660ae41004097895612bc4d7407d895e15a201bc2f30376418a016c03d00fa00b404b80f2805b00b406a807d013e111c1758491095e19bc01b409f892200b406a84af00fa00f443283e30365025e06a84af000e00f40a984630286111c22a83f7054a0d6201bc491095e414c231869f0d4a050c69f86c1035213140679005011500b606a807d000e00f401680f3006e124401e8155095e027c35286c1098a130c1ed843f01de025a04fd053006f00f40aa84271a7e13240a1809f006e2792079c9e30a2a2822077c087026605ca06ac07d130a124401e897f005a10bc4c640b582662e1c04f819b068e02d4309407d81de01f4223809b007a03cc1358491095e035434f86a51a7e1b0426484c502860f6c2c8888081df026c01e80f301dd027e099845507ee06740cd817f02fa0b2c05a807b013d01f62238007007a00b403e84af09a62e1c6fe82ed1b56118a04dc4470136001a03ec07d013704cc22a8b870336010c05a83cd0c26140203ec26b10b9014e25584430a8900b66998007800e033c04d8053005a03fc24a811300fa03d41044113a062199a07acf4100f900b60168007019e014c24a809b0dc619cc3348ad5095e01fc5a583db01ea3d140b4402d800e037404d802c80a7026c003891900a6211c06786e31a7e1b6c1e5895680a7026c00380dd00a503be13588568163033c0b881a88137147404d40a79af2270a04dc007019e026c05384af035234fc34f80d5108224bc2488680814f029c41f409b800e033c05884af013502c648e8241007a245c0038229087e03742fa811301ae247a04dc1a91a7e1a7c01e80dd0136414c494409b84a6414c0374007807a001c04d80b1092a03bc4c0886713de277c085c4af07c6083a077c007013602c4064803d01fe12bc08580a91e9e304434c83e301de290c04281c30279042e257849500fa19a436e84c3087e1ac41f7844681ff00f44ce8859093e26b2058c09b000e211c49580c912ae0f8c0568c16813700f404d80b1038e09ac4c2849f12fd02c604d8495000e02c4257803d01fe219423084c3087e21ac096844681ff001c058809b007a193c0ab88828163001c01e88570ca242fa04dc09b014e09ac321892e814f09ac489409b800e212c41f809b07b62124223845907dd026e25790e117ad007e79684490c8d001e00f84ad000e00b4029849500fe04dc07a845507ee035c33f80b113da0d741af81d907b611245cd407f804229ac22a80d7164e298436d812280a700b42568957092200844ac845501ae2c9c1258b08805b12b44c08991048226b405384c509860f6c21f89ab01ae426200fc0070136021c22f80d7021600b4248801f00a601fc07f405380de0fe42fa89d8803f117c06b803d003e094c0298928805b042c22f80d703ca125408e802d04a6110c501411d80de17d4518410b88be035c01e822f04a625fc2fa89868137001c04d810b023a096403783f913aa0f6c2c0411d823a094c248892d07b60b7208ec491095e146449e410b83ca1254085802d04a6433a08cc4491491042e25781ab1451026e003803d0482042c04d825312fe260c25683db08dd026e037897d132612b41ed809a8227090448d8913122a0f6c0538c60821709044ca89b7130a029c2568122815f112410a409d8c4a25ba009c013122d026e26286e50d4e0832009c97f134204244d44007800e1ddc04d858f06a60f4c00983ab0a72076a04bc515140100be2248948803f025c0374007800e007c257802f12ba27d45378495169619a436e84c3098a10fc089402f805e007c00380e5015e042c04e89ef00aa274a04ec43f092a12bc1978a21155a020c06b809c8217125420c803313a502be0f0893a806712bc24a84c3083200ca017c01f095e001c0858495005e10fc05789f514de2d2c33486dd098a044e1ed8a6701ae110c53a40af805e042c00f8007092a02bc4f7810787c23062057c495045a12bc072832f006613140418f45013b110c53540338db634fc5d986dd0cd2125417c809d05ae02bc019402f800e007c0858495095e130c36e86690db608b4072803d005e044c4ef402f8dba19a436d8d3f092a08b407282f9013a0b5c0178bb30067041c019411385ea181c26c811d023200ce69f8187033e00ca085c007021610fc125844301ae2562085c0072186255a00fc0071232260424a89ad0ade042a003c165003e001c0e58443087e193c24a84af007a294c0898a59098a0f6c06b8a4c84772a0c0848a8e8397001c0b284af003e10fc01e895112da118424884c507b6259406b844312e5001e0b2801f02b608ec24a826d000e09b4257843f088611240e5822313f1072e04380d7140612542578b4d03961b72003c4af007a)))) (q (q (ReplayFast.packedGroup 6 0x136012800707be012a012c00700963b0c0128ef500521c7438f868f0cee248c371805b019e09ec15881cd08fe25147088234804b01340358067004a022a035c07d009b001c0258313009a01ac7db81cd1dea09ec762408b800e12bc7618ebb127d01f612e806e80db0ffc088406b800e3c6476180251295019e003804d9d86090448e83e103ba1124221891b0242247a025c0071b36012c48c895d004a255a025c04d1246012c06184af05d6014c2a28973089204844b2404d8096193c025891d095a088a025c04d0096031c02dc9511f9200ac4b9404d8096013402d84af169a1b746a1855d0db6124469f806b01d5016e04e804d809612bc2aa894b1f9200ac4b4404b92462474120803f87c22b8a01ec011006a0cea019c1bf052d00be2d685b4805b01bc50d4003850e000a013c0b70359007e25285a8802712ec09d4009861e3e2a003c03d0012001c7938013004e007c0178033005a12bc01f804b20422192025c3e31e9a3f9a01fc009000e3c9c00f802f005a12bc0098027006600f4494884107c603ba019c03d126e2634438810b13d500be00480071e4e009c009803d1412278c7518984803f001c79380330012001c7938027007e004c00f803d02b6012c01789e1204224b2017c4af07b6131436e8d431af200f40178928809700240038f27004e004c27b8a00807f00fc4c1401f807a28244f1898513f212bc00f403f807a25fc489898d130a0f6c25680ae804f00240038f27004e00b401f80b5011621ac1f489f8807f002401380071e4e00b4257801317ad00b601e897f1226261424f8852804f001c0048f27002600f4013802d010e117c06b8e19004200fc50140278c4e0a7c0138fa703c631e2016c02d095e002402589f903da27fa025c009000e3c9c00984f6807f283402a89d8805b001c0048f27005a260c019c45f007d00b6224800700123c9c009898507b60772009c495092224ba004c009016a004a012c491020d0026004802d004a004c1338137112100be24a8449009900b60098025095e12542248f54804b002400984af000e3c9c012802d1092112c4b0402d804a124c3018009002612bc0038f27007a00b436e8d431af201f2016c4c507d20f6c4254025800e0024793802504ce2142012c0250012099c003803d1e4e016c4224025800e00240098f27007a0094065896510920bcc7dc81b5127900960038009002611247938025109e0fa42ed402588920f9c1a140098026009424a84af001200b402586731abe1c4c32582d7014a2be4080402d804a00240848033007a2922004c0330026009417c8007001212bc0c3803d005e00b403381f118d1019e31381bb04a23174517831b20ed00b60198013004a0024003803d037201b40138a85087e00b2017c02f149d016e0dd8026806700cc012404b85f219a46a182d7042e182a019c013092a12bc22484c30db61b7469f8669076a0b5a017c29f04a201ba012c00700123c9c01e8025129206ec01389670ba63cb43878687006d009e18286271e2100962248025004e00bc2e98f2d0e1e19242fd402f8026001c79384fd012d009e0038f27007a00944a982fb005e026c4a54025800e00241828627094618542e784490cc100260098009004a03940ad803d097a009c02581bb0c5a31a4036843f006608ea025c2f9092a12bc5278a4d032a0dc2013c025097a1534316854119790026012800700263c9c004809f12c90026012803d097a009c5a881c300b6071472d806d0012138422a83610c5a0daa013c03d0096001a012c007002600f418284a30a9a3c2402580270376318c6348c5d0a820c6c12890770049009e025854d01ca009c2578a4d065e0464019402781ca11242a08cb308aa009a025c54d1e4e012c79381bb04d225942a080670892115466d40678bd6337a025c26912a1004e025806700260bcc0038f27011e025405385d31af21c3c38986870c963d4c0dd828b058a036442e40a7812a012c033801310c2127c4e1409580ce004c0038f2709ea2492009c0071e4e00f400940678096001c79380f319a6032431380d509460c1401e8f0903763082025c03d014e117c04380070eee012c03380f51e4e025400940a781ea00f4053899f09ea26f2053c0071e4e03d401e80f70892001c79380f5011e00f425684c30dba19a46a18b4b014e004a07bc917124a0bcc224809b123903d600380f31e4e00f418286270946024c30a8b7901ea10fc224803f20ea267a07ac2411ead03ce134803d134e001c79380f28097070c7018bcb009503ce25682f312461e9c0c281bb04f63bd40ef82310e361c740fd81fd0baa1a14347828905620744062c1d3018903be35184c481ab032401e88571b2a26841f18c30819725245268881133e12bc1d7407d92a621144a4891707d201f2000c001030502560dd8bcf03d2316a01fc0870eee041404c80cb007e010c0be8f87012902ee4db8055132502b6524806f00aa293204fc0f712cd026e2b3833080cf019c0c9409792ce1a742a08e9280e33694584402d895e124405984ee804f125425784c30db634ec77d803314b1001e01e8007005a009c4f7898113be1244257809b10ce0f8c26286dd0d7a350c79689f700e204cc27d80a5092206245c38339053a0ee2038c027005a08144c04027800e00f40998097087e009c25780710922) (q (ReplayFast.packedGroup 6 0x58420081c102d6000a051c2b700aa009c21080a3027e05b46e18fbd2152037429988368147028c2968e4d0205028e00286370bd634a40fa8c0e80ab028c0a8816d029e0152022c54d008a32f2051c0a3004e11540be817906be04a20bcc45507e5028e25d8027010e01ec09f847d02f20ffc7958359086e0a0c1ae85e8801b1154006403f807e048a041c083134d000e00180a2800b000c002401d800600720e2c0030665070e0018374837f000c1d94045800601120dac003120d06ce0018c4c8363000c83c41af8006354a0d6c003153d06ae00188c08353000c46841a38006207a0cfc0030e7d066e001887a8333000c4ed4195800626620c9c00311b9060e0018a3e8303000c44f417f80062a6a0bdc003152905de001897882e7000c4454171800622620b4c003141505960018a8682bb000c4b8415780062a5a0aac0031531054e00189b8827b000c490413b800626fa09bc003134904ce00189b0825f000c4e5412d8006217a095c00314f504960018a6c8247000c532411f800629e208ec00313cd04660018a508227000c44241118006239a087c00314ad042e0018a46820f000c52e40ff8006243207ec003115d03ee001890e81ef000c47d40f5800621b2079c003142103be001898881d7000c50240d9800627ca06bc003141d035600189328197000c4ad40c98006258a063c00312d5030e001894e817f000c42640bb800620e205bc003114102d60018a328163000c4a140af800628e2056c0031479029e0018a248143000c549409f800625da04ec0031399026e0018a8c812f000c54040958006224a047c0031495022e0018a2a8113000c4fe4083810616ac474408380063adc52d407f8092163474c40198bc2006203ec4b5028a350431e82c3055d01b604c80fb209101ae0018a7b00da01ac2288a7680d726d40358ef311e901c62cb862e80df08cc2dd85bf0b1a152a036c00309ae29ea035c0031d6e29ea033c5ff0c020cd2028c0511829017e810802c80a7000c029895b148e001402f8a72801f07e4007405f800640ac53d405b81020152029c0531d6e016c00185f512e2359c54c405b8006056c52b87dd14ba253c2588efb0e361c7c3348677134a0bf424d81ef15ed015619d810480a7000c76e8004803f007c0ba8446803f34cc223845902660fdc00f8e06809b0d042d2404b80062214327885e807f000c525864f137100f600189f304ce222a01dc0030141006e00d806c804b000c5238a7b14da26c424b8ea28043000c0eb401780063aaa008c0031e0d0026313800784160022001c03b000e000c0ae400f9abe3a2c3844009a08a0b54004400d82fe060403d81288007005c14d801700062f243bb4003800e000c00b800f0022009c01e800d00da17ac037825d134e0adc7d386528023005c01084af004a12543bb8011019e02940d48e170c0d00861c68007002e12b4013803d001a01b475d89968007003c00b8007097a18d401f804b00de0084001804d02422912026c4af0c4a098452f8fb314b20c3c0bb404b801e00fc010864f002e012c0268055095e009424a807e809b048453a404b9e8a288a01fc00f007e01bc025802100bd012e4d38261133900860d88024801f005c043800f095e02c4081400f802e001c04380250042041405280bd016e012c007803d00da0e344d1404b892a047c30340218042012c02680030c4a26a2025c021002e0094090849500960bd424a8d6700a62722010c007203a001c00b8087004a125401f8213004204844d1404d8006267201fc017004a125401f8121009700844d7403f804a0bd40954017804a001c25e8017009601ac02683011e32186c2a6831303fe1254010806703aa15ec11f803f15fa016c7db83e1087e108433f8a7e807f00fc4db4067937641dc526404d802e012c0128067009a12546218083183101ae0258017004a01ac00180bb092a02b477a871b15ee19a4067821880d7012c00b8025092a28b477a871f0cee26ec0108f5700521b8c544843f1c2212ec1fb808918e9019e012851d14cd016e256849500e10066251841b0736105a00bc3a90096001c00c901d004a12540ad800300b6267c52787d905fa005a02dc4ad09ea3aec517401980960064012800300b6019c5208625149d019e621902114d1016e4d586251379006602580250006013400c8c43148100660038577009a125401082f5003210fc095820714c6128c1fb834d035e19fc16882e10791013628e89aa8097112427f80248033125400384ad09861b6c36e86e51a7619a4353860720a60294113822b0d3a26b477d801908aa26ba012c00705b6012c0038025010e041405e80b7007a01b401a83a90eee033c02d806700de01ac02685eb001e2534221845f1f4e33ba026c9591df61c7c33b81a302860132035c9171232003e00785b080cf00940258087000e0ea408280bd016e00f403684ad00ce41ec75d894080cf3aec48a405b95ee096448a404d88be087a025c04b004a0ea40018949095a3aec49e404b809612b401283a9127e3aec001894a80970f6c248844903b90096003804b0602016c025804d004a25ec25e862d012613d415b8950809b012c0038301009a016e1b380bf033204bc07e8125004e0a52026c05b09ea013402d802500cd013602d804d004a13d44a34067924a12bc75d405b80fa) (ReplayFast.packedGroup 6 0x56593869d15ee199c022871e801f165c05f812d0c5a066c18985ab20ee02ec22380098056044a003c00f003a00540038003005e002400380e5000600540178577015e07fc074402f81ca00f40de802104ce03ac08e802f00be0bd431380ef044241ec333816909460ff469f845507ee06941ae852b176500be313804d0125005600380370006001c00780fb0076039402b83011b3601ec18981ff007200541128da7005e15d423b8dbf013201b46f18129008600c42f58dff1f0100c666f81f517c900560018007001e03ec01d80571b3601ec0bb81ff002a0c4c0188041039213842c78e5e80630c4c1678d7f08b600c4017902f006604d201cc1ff06260c040dc82251b4e00bc82d8477007236fc036824505ce0a14039407b820e015c6cd817705ea09ec0c18ebd0d1a19a4110817a80af099c079403b84e204aa01bc0e50385001e0038037016e003c07d8003075204ac0c1800d04a603ca01bc007006e1c7434e809c806f001c00780fb016e00ec083800d01e602740d186870d1e3c9c0bb80370baa09ec0dd82f30512061c25a869b05620acc0fd81fd00ae031201dc00d1a6e0b4c04e84b50c3e1c6c38f86690cee01ec01d815480f7027469b82d3056e0bfc0068e01019e040409c8e7e807705ec15b82ff01e6038c0bb82f9016612640cb81170421001e0078003000a02ec01d8627000e015600280f504a20a7c0cd403b800a003c05d800502e634cc05f8c430259003e2d5803b000a04b401d800f0b56000c03d80810106097c02a8021026d01562bb830f010e06e402a813c810f15dc2a48227016202941f540838aee0c3c01080cb0216061417a811b04f601540dc8225044e07dc052866c80ab09ec17a8695204a0152040c021010209ec04180d901960bcc0c280a902360372041c26b01dd01ee03d80ef04d604ca040c10b04d6047203dc4a7069a173c0998f310042045c09b85531ab6414a01ec271007900ee2d5809c801f16ac001800f0c4e0272007c5ab001e027200ac0ab02f5003e0018da3000640742d58003002a0a7c0074015860a00140b8805b022602fc13d811b05ea126426c866b0d0e40fa007c0ef04aa0652001c00301fe16ac0974003801e3c9c01d817f002a003c15b8083000601ec04f8d5f0e26192c7f380868077003c0978015056e020c001807b03660c6c25a8ebb015a34cc082400f800601ec08f8021003e027c7ca80868007039c00a80ad0076000c04180810206027c17e8185001d000e0818015056e047c04f80810006099406b830701a5040e08781031e4e421c0ce811f01ae0b24166824904a602b2087c0e7021e020c6fd8507010200143168e110bca34aa087c015056e000a01dc03b01ad040e0e6810302ae05040a6812e82073eb4073c081000a005409780e7056e0c4c31680831b22408404f40e7823e020431c812e802b040c05680e7025e043c08f8119043a035c7b980811e06005208cc11f025e310c04f410f820602b418982de81cf01ec08180ad025e008404180e706261c8c082d077013d040e081810500f603440974105820608dc040812f1e3e1c6c6a1800d01ae3c0c043410395ee04ba073c01700f5037602a82c70321036e628811d1e06046206ac107023a030c0848118808f011c1a440bd950a158c5004047831e011c47c40b5811e174c04d40af835a05cc12c819a8147165c00b40879382021c050c5ab0039005605080a3016a021c00e8015015d02d60508413015f114454840a381423c544b68c431381021e75b80a0802b056c2118317002a052413b892316e20aec2f58c58810300140bf407b8aa2060203cc12b04c2060a037c62d084901a6079800501e9017e02f838d1261017e26780d480ab046c6be80548047062c2408487031a008c309806908690136313805f031235ec026844680bf129c0028cd9081a3b6a02dc05b016e017c0cd829f030209a407a8d9b057a359202fc11300be03d40fc82f3052604b202fc113025a366c33a80ba80b7016c79380ba80b7044c096814505ee09ec2e98de9022e0a3477483850d05015613d811b0511014e38d871f15ee19a4022c67700f1003602d800d05b6014c02f8307008a003402d8055004e040c08280dd01b602f409381b7054608ac7d3806f034215c45f586e117f101be09182590115017e02a81a6808b016c002808700be18dc022405f810e01ec013805b06ce00340298383060e015404081b7054608ac78b813f1c920a041fd816f06960a846f68ddf00be03240a98165028e048a02fcc7f19020ddc1c08cf8801b0154013800d00aa009c0a886130102056202dc02700be01bc0a88613029e016a037c02700be0154006405f8602015418e82d305b6376c01385eb1f4e017c329819480bf3e9c002865319d202c40c180b5015e07a424c82fd20422ff4073802d010e01ec1c18ebe80ab015416d80a300de0adc2f58fa7000a058402f815d02aa40840874161813a065409b84091f35017e00284b5029a0584058805f030505860e782b518ae1a440b686771e6e040a05cc1cf014d01be051803b05b601540298fa7000a0c5431885eb19ea2efc0f481e3181e33840438291043600c403740a3875200ee02a80a3000a00ec84380528147001415b86370146058405c831101ba000a0b0c0a3056e001431b8027010e04fc0b6854d2152))) (q (q (ReplayFast.packedGroup 6 0x745b88021001e000422384bb113603041af800b00fe0d6c03280ec801700042528cd9022e003c223835f0b2e001c011843f081e114c0b3800b0cca14ec38185d30be5003e07280370c6a18b400b800e80473c9c03a801c802f3c9c011801d0c52189c00185ab01ca005a011c6290c4e000c137802301dd00ee2d58194807309640ca403385d60bdc095400b801600cc64a8041194100ce0258047191d00b601c80a704a20362002c005001100ae016805f001e003407e813d0056032c002901102ed00b6015802d000e05dc00280a3001100b6016813c8063006401f402b827a00ac02f802f001200140bb802d964e1c2478180c68057009407e85ab0279008e2d581a8804304dc2d58110803f00b40ca40178b2e00240e2801702b6098c01e81948037174c17b80328027051404e400b993a32440228ca88003002c15f800118fd002e01080e50262007c018804d003600ac00584b90bd6018c0118013078e14bc2c5849d0075006e0268031003e04c401085eb01be006c02190ae8037021400d839e808717ac1aa84b70406013c02480430c25013600f8021006204c402685ea8063007c09880211d72381c223400180620074000801f1d6a03c461b806d20c1000609880ed00020142018c05902b64184078805d186d008601082bf00420074018805717a5016607c8bd280af039404880218aa2007e0728021003e003a02acf27003900fe01f85f880a706bc803404d8a2636ea00cc44f0031012e1bc8018808f0dbc00c404586d20062020c365003100fe2a08018807b0624070403b80ce0e4201cc26504b2066201bc1b30011005609b8037004a03bc1798015007100de31a86310b2e00da01cc039026e1c242328d79007500e63848137007206ac01d86031abe18c4793813c8077001c04e8597000a18d4004802504de03ba01cc27b0c3e1c7434782b302861bec0ad8039036a001c2ec85910031005669d8f9d002900e630185d305ee18c4019c28f08ca11b430480150e1100c603b8018805709c413a825b144d0086010800980562dc4004402b8056012c0b94019888e00ec00c84cf024500662a88153003216ac07b402f81ca003a00cc01900621b9a00cc0330032099c04a40198062054c002809b003200bc2d89021011d00de3018006806300640188629000a003a018c019005e00c42cb862b000e00cc08480968067009404440318aa218b200cc447099e00ec091809702a600c40458019000a058c04d900b0111006601d81230062022c1898153012e06fc00c84970066101c0444033812a008430180b50219006600c8006806300c404a80190006025c0198255011100ce01d812302a602540df84f90136125c0a54031812e421c018815280332dc400c808f012e00dc0198f7302a500de01d812302a6158c01b8088806700640a980971b82026c0028038803300f4022803316e200640208f03209a220476c89e080331c245b88033008a00fc7468019007a165c593885b133e3b6478a85d309c610446604033808a006444b89bd150a3b640198a00808b00fc00c80e5008a011c01c89bc808f0394023904d16e200e44cf404780b2029438487110d7e02342358ea6808b00f400c8a85136e3dcc020cb711b82292201fcf0f00e20066787803b0c52298400c89aa807b00f47878629007629842b189ed1db200ec01c89aa807b081c0c4803d1db200fc74680450abe22444db8fb9008228a2022c2070312225c4de8fb9145e010618981ff1aca0a646cd82bc807f00ec530855f14d100f605e855f0ac227e201dc551007606fc04a8021007a007c07b90530d3e34fc7d18152807b00bc01d80951f2a025a01dc00501360bc40a98c43063200bc3508b711a86023c6bc8497012d00c60198088803300e40198f13003200c4143803b1db200bc75b801d1de6090c5314031806600e4789801900623f245314031806600f401c401987ee11440188019007b310c0178ed916e2278200cc9ed14820c3c00c4031964e1a7c2119053006100ee4f689e10bea27ea01cc0390b561a7400e871f08ba19dc2238029176612dc1fb80630286011c08a8434807300cc04481bf050e00fc0df8037804a19d407b4033a0763ecc6a18f030066154404d4033806619a45a5802f0c06001c5d98143088e12dc22882a51d8d00ce6a18f0304de154404a8005013500c62678a62805f111c26780c8805b16ac0c9402b80b60022012cf27001a003e0048021001e04f4061864f04f61a7457b80cb0e3a034434780b105620c4c77381cd05e63edc02f400f83620024010800f026e00ac012800680570bd46af8d670e1200540994025801e0024010813705ea06c42cb8017002a199c298813a802b09ec69d868b206e1a4c30e82b1032a07dc797400f95ee00240078275000d003e06880211ee6180c6af802d1886036c0124009833e02fc096800f050e002424d82fd0d3a16ac029400980120054007c00f001202fc015802f016e4074008402f817e04b481081128057044c096802b204202da015c0550021005606680b680130024007c12d02e6310c05f4009825a02fc0078015005602dc2d584b51de22bdc05d84470e3a1a3c00482f504f608e4149402b817e04b400a8597078900560cf800709360bf42d58ea30029003e09680bf033e066c189800f000e126c17e85ab1dce) (ReplayFast.packedGroup 4 0x33c1d283528027003c0068597000e004c015849b0002002c01280051d460352009cf270015003e000800b001a111c2cb8007000a00a4031800f026e00546ff8ccc801f0094077800100120adc071802b021204ea006c00b0142165c00381ab003604dc5b8802b088e04ec08480ef001a173c00780010012111c09d8597000e0ea47d3803b039e31b463783ad08a61bf4018400f8002002401383f7035610fc00c8355006a1644216814300c200ec20d8ded0b0a18746f582b4801b111c2cb8007000200246a58f6b0dfe1c2400c815f0d160d5421682b50075002e0008005001618cc0068fa480170034000800907523e9c005800f18d602e412c8193202200e2007c2bf001b0004004800d001e004c001801704da04840104013800200240068012804303bc62181750055005e0058133024a402c06c400f80020024006800f0027000400483a90059003e0008009000a17ac00684e3035e330a005c00100120014035809d0016041c01980071a8203ec006826d00d1002e000800500d602740058c430055002e0008005000e165c31980070b2e00040028009001603ec58580528017001c0008005013a0024035801300fa1edc03c81cd048d000601780011e4e002c00080e5088e226c7c484a519b2226c07282e51b3a03b42c890688017)) (q (ReplayFast.packedGroup 2 0x41898005000e01ba001c00b00aa00740038001000a002c32b802b001600040128005000603cc07790210239000e0038269000500260048010801b007c003825d000500260038001000a18b2003c00b0b2e001c0008009001a0094223800f00260bfc69b82b705a6038c0158b3d0e3619cc78f86e30b0a) (ReplayFast.packedGroup 0 0x15440058001000e0022000c0010006056c00640018016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25358 : (runProg 6 (evenMask 217) (s25358,get4 s25358 0) p25358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h27 h60 h63 h64 h79 h80 h88 h91 h102 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u28 := (R u60 (R u27 (R u20 Z1422 20) 27) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s25358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4599 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),Z5471,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2128 109),(R Z6847 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z178,Z4828,Z178,Z178⟩,⟨(R u93 Z1287 93),(R Z5756 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z7437 u16 16) u28 28) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3531⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5024 u102 102),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1528 93),Z6212,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),(R Z7733 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3861⟩,⟨⟨(R Z616 u80 80),(R Z5211 u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1835,Z6544,Z1835,Z1835⟩,(R Z2785 u102 102),(R Z4155 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4703,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,(R Z5533 u102 102),Z1140,Z1140⟩,⟨(R u106 Z2188 106),(R Z6958 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z233 65),Z4896,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,(R (R Z5972 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u109 Z2359 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3615⟩,⟨⟨(R Z483 u42 42),(R Z5068 u79 79),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z6317 u16 16) u80 80) u104 104),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R Z7804 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3886⟩,⟨⟨Z722,(R (R Z5238 u79 79) u102 102),Z722,Z722⟩,⟨Z1868,(R Z6608 u104 104),Z1868,Z1868⟩,(R u24 Z2847 24),(R Z4232 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4753,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1191,Z5598,Z1191,Z1191⟩,⟨Z2247,(R Z7148 u104 104),Z2247,Z2247⟩,Z3323⟩,⟨⟨Z290,(R Z4932 u79 79),Z290,Z290⟩,⟨(R (R Z1465 u84 84) u124 124),Z6020,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2456 u64 64),(R (R Z7480 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3677⟩,⟨⟨Z506,Z5109,Z506,Z506⟩,⟨(R Z1736 u42 42),Z6366,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u60 (R u20 Z2648 20) 60),Z4032⟩,⟨⟨Z927,(R (R Z5281 u79 79) u102 102),Z927,Z927⟩,⟨Z1950,(R (R Z6716 u16 16) u80 80),Z1950,Z1950⟩,(R u49 Z2901 49),Z4353⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4782 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1210 24),(R Z5708 u102 102),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2286,(R (R Z7404 u16 16) u80 80),Z2286,Z2286⟩,Z3433⟩,⟨⟨(R u103 Z345 103),Z4977,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1496 93),Z6080,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),(R (R Z7566 u59 59) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3762⟩,⟨⟨Z580,(R Z5148 u102 102),Z580,Z580⟩,⟨Z1815,Z6430,Z1815,Z1815⟩,Z2749,(R Z4088 u102 102)⟩,⟨⟨(R Z988 u91 91),Z5433,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2044,Z6799,Z2044,Z2044⟩,(R u106 Z2991 106),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4604 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,(R Z5479 u102 102),Z1095,Z1095⟩,⟨(R u106 Z2174 106),Z6863,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R Z188 u84 84),(R Z4850 u102 102),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1328 u28 28),Z5775,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2325 109),(R (R (R Z7441 u16 16) u28 28) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3569⟩,⟨⟨(R u1 Z415 1),Z5043,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1532 93),Z6270,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2532 49),(R Z7743 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3873⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5217 u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1847,Z6554,Z1847,Z1847⟩,(R Z2810 u39 39),Z4171⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4734 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1145 u88 88),(R Z5542 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2211,Z6998,Z2211,Z2211⟩,Z3306⟩,⟨⟨Z261,Z4908,Z261,Z261⟩,⟨Z1357,(R Z5986 u28 28),Z1357,Z1357⟩,⟨Z2382,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2382,Z2382⟩,Z3620⟩,⟨⟨(R u106 Z489 106),Z5089,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6326 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7842 u59 59) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3980⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z5245 u79 79),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6624 u59 59) u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u24 Z2856 24),(R Z4240 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1196 u88 88),(R Z5608 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u60 Z2259 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3333⟩,⟨⟨(R Z297 u102 102),Z4953,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1484 93),Z6032,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3691⟩,⟨⟨(R u27 Z522 27),Z5117,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1761 u102 102),Z6386,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R Z2676 u84 84) u124 124),(R Z4055 u79 79)⟩,⟨⟨(R Z933 u84 84),(R Z5301 u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z2021 103),(R (R Z6764 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u113 Z2934 113),Z4384⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4803,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5715,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R u45 Z2299 45),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3452⟩,⟨⟨(R u24 Z356 24),Z4987,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1500,(R (R Z6110 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u113 Z2510 113),(R (R Z7586 u28 28) u59 59),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3774⟩,⟨⟨Z593,(R Z5159 u102 102),Z593,Z593⟩,⟨Z1821,(R Z6444 u59 59),Z1821,Z1821⟩,Z2755,Z4103⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z5439,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z2048,Z6809,Z2048,Z2048⟩,(R (R (R Z3047 u91 91) u124 124) u127 127),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z5501,Z1105,Z1105⟩,⟨(R u106 Z2178 106),(R (R Z6886 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3198⟩,⟨⟨(R Z192 u84 84),(R Z4859 u102 102),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1335,(R Z5803 u102 102),Z1335,Z1335⟩,⟨(R u45 Z2331 45),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3578⟩,⟨⟨(R u65 Z446 65),Z5052,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1536 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2552 113),(R Z7770 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3877⟩,⟨⟨(R Z692 u16 16),(R Z5224 u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1854,Z6576,Z1854,Z1854⟩,(R u103 Z2829 103),(R Z4195 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4740,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1152 24),(R Z5553 u102 102),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2223,(R (R Z7015 u64 64) u104 104),Z2223,Z2223⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z265,Z4917,Z265,Z265⟩,⟨(R (R (R (R u27 Z1382 27) u28 28) u31 31) u59 59),Z5996,(R (R (R (R u27 Z1382 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1382 27) u28 28) u31 31) u59 59)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3639⟩,⟨⟨Z497,Z5096,Z497,Z497⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6334 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2613 113),Z4000⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5263 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1937,Z6656,Z1937,Z1937⟩,Z2871,Z4317⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4766,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z5620 u102 102),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u106 Z2269 106),(R (R (R Z7296 u16 16) u28 28) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3352⟩,⟨⟨Z308,Z4961,Z308,Z308⟩,⟨(R u93 Z1488 93),Z6052,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2484 u80 80),(R Z7490 u28 28),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3722⟩,⟨⟨Z547,Z5123,Z547,Z547⟩,⟨(R Z1788 u39 39),Z6410,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2682 49),Z4064⟩,⟨⟨(R u27 (R u20 Z944 20) 27),Z5418,(R u27 (R u20 Z944 20) 27),(R u27 (R u20 Z944 20) 27)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6780 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u60 Z2950 60),Z4404⟩⟩,⟨⟨⟨Z141,Z4811,Z141,Z141⟩,⟨(R u24 (R u20 Z1218 20) 24),(R Z5723 u102 102),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨(R u109 Z2313 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3460⟩,⟨⟨(R u24 Z363 24),Z5007,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u29 Z1504 29),Z6146,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2514 113),(R Z7621 u59 59),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3817⟩,⟨⟨Z601,Z5178,Z601,Z601⟩,⟨Z1825,(R Z6510 u28 28),Z1825,Z1825⟩,Z2769,Z4116⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),Z5458,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R Z2053 u39 39),Z6815,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u60 Z3066 60),Z4547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1120,(R Z5512 u102 102),Z1120,Z1120⟩,⟨(R u106 Z2184 106),(R (R Z6939 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3209⟩,⟨⟨(R u65 Z221 65),(R Z4871 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1345,Z5855,Z1345,Z1345⟩,⟨(R u45 Z2338 45),(R (R (R Z7451 u16 16) u59 59) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3595⟩,⟨⟨Z465,(R Z5062 u79 79),Z465,Z465⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R Z6312 u16 16) u80 80),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨(R u113 Z2556 113),(R Z7798 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3881⟩,⟨⟨(R Z718 u80 80),(R Z5230 u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1864,(R Z6600 u64 64),Z1864,Z1864⟩,Z2841,(R Z4212 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4746,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1160,Z5572,Z1160,Z1160⟩,⟨Z2239,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2239,Z2239⟩,Z3317⟩,⟨⟨Z281,(R Z4926 u79 79),Z281,Z281⟩,⟨(R (R (R Z1461 u84 84) u91 91) u124 124),Z6006,(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R (R Z1461 u84 84) u91 91) u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7474 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3645⟩,⟨⟨(R u106 Z501 106),Z5102,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1712,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1712,Z1712⟩,(R u113 Z2617 113),(R Z4014 u102 102)⟩,⟨⟨Z883,(R Z5272 u79 79),Z883,Z883⟩,⟨Z1946,(R Z6668 u59 59),Z1946,Z1946⟩,(R (R Z2889 u88 88) u104 104),(R Z4336 u102 102)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4773 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5639,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2277,(R (R Z7351 u28 28) u59 59),Z2277,Z2277⟩,Z3385⟩,⟨⟨Z332,Z4969,Z332,Z332⟩,⟨(R u93 Z1492 93),Z6066,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),(R Z7516 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3756⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z5142,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨(R u103 Z1798 103),(R Z6420 u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2731,Z4083⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z5425,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u103 Z2029 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2979,Z4429⟩⟩,⟨⟨⟨Z163,(R Z4817 u102 102),Z163,Z163⟩,⟨Z1254,Z5743,Z1254,Z1254⟩,⟨(R u109 Z2317 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3467⟩,⟨⟨(R u24 Z372 24),Z5015,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u29 Z1508 29),Z6182,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2519 113),(R Z7691 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3854⟩,⟨⟨Z611,Z5185,Z611,Z611⟩,⟨Z1830,Z6534,Z1830,Z1830⟩,Z2778,Z4136⟩,⟨⟨(R u29 Z1044 29),(R Z5464 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6830 u28 28),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),Z4572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4600 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1077 93),(R Z5475 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 Z2165 106),(R Z6848 u104 104),(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3158⟩,⟨⟨Z180,(R Z4829 u102 102),Z180,Z180⟩,⟨(R u93 Z1299 93),(R Z5757 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z7438 u16 16) u28 28) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3563⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z5025 u102 102),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1529 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2528 49),(R Z7740 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3864⟩,⟨⟨(R Z617 u80 80),(R Z5212 u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1837,Z6546,Z1837,Z1837⟩,(R Z2786 u102 102),(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4704,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1142 u88 88),Z5536,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2189,Z6965,Z2189,Z2189⟩,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩,⟨⟨Z244,(R Z4904 u79 79),Z244,Z244⟩,⟨Z1354,Z5974,Z1354,Z1354⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R (R Z7459 u16 16) u59 59) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3616⟩,⟨⟨(R Z485 u42 42),(R Z5069 u79 79),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z6318 u16 16) u80 80) u104 104),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R (R Z7807 u64 64) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3934⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R Z5241 u79 79),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨(R Z1869 u104 104),(R Z6610 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u24 Z2850 24),(R Z4235 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4754,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1192,(R Z5599 u102 102),Z1192,Z1192⟩,⟨(R u60 Z2248 60),(R (R (R Z7191 u16 16) u28 28) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3327⟩,⟨⟨Z294,(R Z4933 u79 79),Z294,Z294⟩,⟨(R u29 Z1469 29),(R Z6024 u59 59),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7481 u16 16) u59 59) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3679⟩,⟨⟨Z512,Z5110,Z512,Z512⟩,⟨(R Z1737 u42 42),Z6368,(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2660,Z4036⟩,⟨⟨(R Z930 u84 84),(R (R Z5283 u79 79) u102 102),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z2015 103),Z6718,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u113 Z2921 113),Z4356⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1211 24),Z5711,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R Z2293 u124 124),(R (R Z7405 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3434⟩,⟨⟨(R Z347 u79 79),Z4981,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u93 Z1497 93),Z6082,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),(R Z7578 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3763⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5152,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1818,Z6432,Z1818,Z1818⟩,Z2750,Z4099⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R Z5434 u102 102),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z2045,Z6803,Z2045,Z2045⟩,(R u106 Z2992 106),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4608 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1096 24),Z5494,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u106 Z2175 106),(R Z6873 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z189,Z4854,Z189,Z189⟩,⟨(R Z1329 u28 28),Z5779,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2326 109),(R (R (R (R Z7442 u16 16) u28 28) u59 59) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3572⟩,⟨⟨(R u1 Z421 1),Z5045,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1533 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2549 113),(R (R Z7747 u64 64) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3874⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5218 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1848,(R Z6562 u59 59),Z1848,Z1848⟩,(R u103 Z2816 103),Z4172⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4736,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u88 88),Z5546,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2212 u59 59),(R Z7009 u104 104),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3310⟩,⟨⟨Z262,Z4911,Z262,Z262⟩,⟨Z1358,(R Z5988 u28 28),Z1358,Z1358⟩,⟨(R u45 Z2383 45),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3632⟩,⟨⟨(R u106 Z492 106),Z5091,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6328 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7852 u59 59) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z3984 u79 79)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5258 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6630,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u24 Z2859 24),(R Z4247 u79 79)⟩⟩,⟨⟨⟨Z87,(R Z4759 u102 102),Z87,Z87⟩,⟨(R Z1197 u88 88),Z5612,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2260,Z7224,Z2260,Z2260⟩,Z3337⟩,⟨⟨(R Z298 u102 102),Z4955,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1485 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2467,(R (R (R Z7486 u16 16) u59 59) u80 80),Z2467,Z2467⟩,Z3703⟩,⟨⟨(R u27 Z524 27),(R Z5118 u102 102),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1765,(R Z6398 u64 64),Z1765,Z1765⟩,(R (R Z2678 u84 84) u124 124),(R Z4056 u79 79)⟩,⟨⟨Z934,(R Z5303 u79 79),Z934,Z934⟩,⟨(R u103 Z2022 103),Z6766,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u113 Z2939 113),(R Z4388 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4804 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1215 24),(R Z5719 u102 102),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u45 Z2303 45),(R (R (R Z7412 u16 16) u28 28) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3454⟩,⟨⟨Z357,Z5002,Z357,Z357⟩,⟨(R u29 Z1501 29),Z6120,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),(R Z7608 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3811⟩,⟨⟨Z594,(R Z5160 u102 102),Z594,Z594⟩,⟨Z1822,(R Z6448 u64 64),Z1822,Z1822⟩,Z2757,Z4104⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z5441,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z2049,(R Z6810 u104 104),Z2049,Z2049⟩,(R (R (R Z3048 u91 91) u124 124) u127 127),Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4676,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1107 24),Z5504,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u106 Z2180 106),(R (R Z6932 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3206⟩,⟨⟨(R Z193 u84 84),Z4863,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1336,(R Z5807 u102 102),Z1336,Z1336⟩,⟨(R u45 Z2332 45),(R (R Z7446 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3589⟩,⟨⟨(R u65 Z447 65),(R Z5058 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1581 93),(R (R (R Z6306 u16 16) u28 28) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2553 113),(R Z7771 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3878⟩,⟨⟨(R Z694 u16 16),(R Z5225 u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1858,Z6578,Z1858,Z1858⟩,(R u103 Z2832 103),(R Z4196 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4741,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1154 24),(R Z5554 u102 102),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2236,Z7017,Z2236,Z2236⟩,(R Z3314 u127 127)⟩,⟨⟨Z267,(R Z4922 u79 79),Z267,Z267⟩,⟨(R (R (R (R u27 Z1383 27) u28 28) u31 31) u59 59),(R Z5998 u104 104),(R (R (R (R u27 Z1383 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1383 27) u28 28) u31 31) u59 59)⟩,⟨(R u45 Z2395 45),(R (R Z7468 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3641⟩,⟨⟨(R u106 Z498 106),Z5097,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6336 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2614 113),Z4008⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5264 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1940,Z6658,Z1940,Z1940⟩,Z2877,Z4328⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4769 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1203 24),(R Z5621 u102 102),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u106 Z2270 106),(R (R (R Z7305 u16 16) u59 59) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3353⟩,⟨⟨Z317,Z4962,Z317,Z317⟩,⟨(R u93 Z1489 93),(R Z6058 u28 28),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7494,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3733⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z5125,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨Z1789,Z6412,Z1789,Z1789⟩,(R u113 Z2708 113),Z4065⟩,⟨⟨(R u27 (R u20 Z945 20) 27),Z5420,(R u27 (R u20 Z945 20) 27),(R u27 (R u20 Z945 20) 27)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R (R Z6782 u16 16) u28 28) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u60 Z2959 60),Z4408⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4813,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5738,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R u109 Z2314 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3462⟩,⟨⟨(R u24 Z365 24),Z5008,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 Z1505 29),Z6148,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),(R Z7622 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3821⟩,⟨⟨Z605,Z5179,Z605,Z605⟩,⟨Z1826,(R Z6512 u28 28),Z1826,Z1826⟩,Z2771,(R Z4123 u79 79)⟩,⟨⟨(R u20 Z1005 20),Z5459,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u45 Z2096 45),(R Z6816 u59 59),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4694,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,Z5516,Z1127,Z1127⟩,⟨(R u106 Z2185 106),(R (R Z6941 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z226 65),(R Z4872 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1347,Z5864,Z1347,Z1347⟩,⟨(R u45 Z2339 45),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3596⟩,⟨⟨Z471,(R Z5063 u79 79),Z471,Z471⟩,⟨Z1639,(R (R Z6313 u16 16) u80 80),Z1639,Z1639⟩,⟨(R u113 Z2557 113),(R Z7799 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3882⟩,⟨⟨(R Z719 u80 80),(R Z5233 u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1865 u104 104),(R Z6602 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2843,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4747,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,Z5575,Z1161,Z1161⟩,⟨Z2240,(R (R Z7078 u16 16) u80 80),Z2240,Z2240⟩,Z3319⟩,⟨⟨Z284,(R Z4927 u79 79),Z284,Z284⟩,⟨(R (R Z1462 u91 91) u124 124),Z6008,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7477 u16 16) u59 59) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3671⟩,⟨⟨(R u106 Z503 106),Z5104,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1733 u42 42),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z2628,(R Z4016 u102 102)⟩,⟨⟨(R u20 Z894 20),(R Z5273 u79 79),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1947,Z6680,Z1947,Z1947⟩,(R (R Z2890 u88 88) u104 104),Z4347⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4774 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z1207 20) 24),Z5643,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R u106 Z2279 106),(R (R Z7398 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3412⟩,⟨⟨(R u103 Z333 103),(R Z4970 u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1493 93),(R Z6070 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2495 49),Z7546,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3758⟩,⟨⟨Z565,Z5143,Z565,Z565⟩,⟨Z1800,Z6424,Z1800,Z1800⟩,Z2734,Z4084⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z5426,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z2041,(R (R Z6788 u16 16) u80 80),Z2041,Z2041⟩,(R u106 Z2982 106),Z4432⟩⟩,⟨⟨⟨Z172,Z4821,Z172,Z172⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5745,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u109 Z2318 109),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3489⟩,⟨⟨Z380,Z5016,Z380,Z380⟩,⟨(R u29 Z1509 29),Z6184,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2521 113),(R (R Z7707 u28 28) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3858⟩,⟨⟨(R Z612 u80 80),Z5188,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1831,Z6536,Z1831,Z1831⟩,(R Z2781 u102 102),Z4148⟩,⟨⟨(R u29 Z1050 29),Z5467,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6831 u28 28) u104 104),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64),Z4576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4602 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1082 93),(R Z5476 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z2166 106),(R Z6855 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z182,Z4833,Z182,Z182⟩,⟨(R Z1304 u91 91),(R Z5759 u102 102),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2323 109),(R (R (R Z7439 u16 16) u28 28) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3564⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5027 u102 102),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1530 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2529 49),(R Z7741 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3866⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5213 u79 79) u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1838,Z6548,Z1838,Z1838⟩,Z2787,Z4167⟩⟩,⟨⟨⟨Z35,Z4716,Z35,Z35⟩,⟨(R Z1143 u88 88),Z5537,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2198,(R (R Z6984 u28 28) u104 104),Z2198,Z2198⟩,Z3304⟩,⟨⟨Z247,Z4906,Z247,Z247⟩,⟨Z1355,Z5978,Z1355,Z1355⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3618⟩,⟨⟨Z486,(R Z5071 u79 79),Z486,Z486⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R Z7808 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3975⟩,⟨⟨(R Z746 u16 16),(R Z5242 u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1870 u104 104),(R Z6620 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2852,(R Z4236 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4755,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,Z5602,Z1193,Z1193⟩,⟨Z2249,(R (R Z7197 u16 16) u80 80),Z2249,Z2249⟩,Z3328⟩,⟨⟨(R Z295 u102 102),(R Z4935 u79 79),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u29 Z1477 29),(R Z6026 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3689⟩,⟨⟨(R u27 Z518 27),Z5111,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u106 Z1752 106),Z6378,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2666,Z4044⟩,⟨⟨(R Z931 u84 84),(R Z5298 u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z2016 103),Z6725,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u113 Z2928 113),Z4364⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4800,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5712,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u45 Z2297 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3439⟩,⟨⟨Z353,(R Z4982 u102 102),Z353,Z353⟩,⟨(R u93 Z1498 93),Z6092,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),(R (R Z7580 u28 28) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3764⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5153,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1819,Z6436,Z1819,Z1819⟩,Z2751,Z4100⟩,⟨⟨(R u20 Z992 20),Z5437,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2046,(R Z6804 u59 59),Z2046,Z2046⟩,(R Z2994 u124 124),(R Z4517 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4615 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1098 24),Z5495,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u106 Z2176 106),(R Z6881 u59 59),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z3183 u61 61)⟩,⟨⟨(R Z190 u84 84),Z4855,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1330 u28 28),Z5781,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2328 109),(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3574⟩,⟨⟨(R u65 Z434 65),Z5047,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1534 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2550 113),Z7749,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3875⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5220 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1852,(R Z6564 u59 59),Z1852,Z1852⟩,(R u103 Z2819 103),Z4176⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z5547,Z1148,Z1148⟩,⟨Z2217,(R Z7010 u104 104),Z2217,Z2217⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z263,(R Z4912 u102 102),Z263,Z263⟩,⟨Z1359,Z5990,Z1359,Z1359⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3633⟩,⟨⟨(R u106 Z495 106),Z5092,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6329 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2605 113),Z3992⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5259 u79 79) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1934,Z6636,Z1934,Z1934⟩,Z2867,(R Z4248 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4763,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1198 u88 88),Z5613,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u60 Z2261 60),(R (R Z7293 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3339⟩,⟨⟨(R Z299 u102 102),Z4956,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u93 Z1486 93),Z6046,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2473,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2473,Z2473⟩,Z3718⟩,⟨⟨(R u27 Z531 27),Z5121,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1786 u39 39),(R Z6406 u28 28),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R (R Z2679 u84 84) u124 124),Z4061⟩,⟨⟨Z936,(R Z5305 u79 79),Z936,Z936⟩,⟨(R u103 Z2023 103),Z6770,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2942,Z4400⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4808,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1216 24),(R Z5720 u102 102),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u45 Z2305 45),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3456⟩,⟨⟨(R u24 Z359 24),(R Z5003 u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1502 29),Z6130,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),Z7612,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3813⟩,⟨⟨Z599,(R Z5161 u102 102),Z599,Z599⟩,⟨Z1823,(R Z6500 u28 28),Z1823,Z1823⟩,Z2762,Z4108⟩,⟨⟨(R u20 Z999 20),Z5454,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2050,Z6811,Z2050,Z2050⟩,(R (R Z3049 u91 91) u124 124),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1108 24),Z5510,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u106 Z2182 106),(R (R (R Z6935 u16 16) u28 28) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3207⟩,⟨⟨Z194,Z4864,Z194,Z194⟩,⟨Z1337,(R Z5809 u102 102),Z1337,Z1337⟩,⟨(R u45 Z2333 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3591⟩,⟨⟨Z455,(R Z5059 u79 79),Z455,Z455⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z6308 u16 16) u28 28) u80 80),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨(R u113 Z2554 113),(R (R Z7775 u64 64) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3879⟩,⟨⟨(R Z695 u16 16),(R (R Z5226 u79 79) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1859,Z6580,Z1859,Z1859⟩,(R Z2835 u127 127),(R Z4200 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4742 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1155 24),(R Z5555 u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2237,(R (R Z7069 u16 16) u80 80),Z2237,Z2237⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z275,(R Z4923 u79 79),Z275,Z275⟩,⟨(R (R (R (R u27 Z1385 27) u28 28) u31 31) u59 59),(R Z6000 u104 104),(R (R (R (R u27 Z1385 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1385 27) u28 28) u31 31) u59 59)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z7472 u16 16) u59 59) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3642⟩,⟨⟨Z499,Z5098,Z499,Z499⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6342 u16 16) u59 59) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2615 113),Z4012⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5266 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,Z6660,Z1943,Z1943⟩,(R Z2887 u104 104),Z4332⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4770 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1204 24),(R Z5623 u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u106 Z2272 106),Z7323,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3382⟩,⟨⟨(R Z323 u39 39),Z4964,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1490 93),Z6062,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7498,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3735⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z5138,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,⟨(R u103 Z1796 103),Z6416,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2713 113),Z4072⟩,⟨⟨(R u20 Z946 20),Z5421,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u60 Z2961 60),Z4416⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4815,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u24 (R u20 Z1220 20) 24),Z5739,(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨(R u109 Z2315 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3463⟩,⟨⟨Z366,Z5010,Z366,Z366⟩,⟨(R u29 Z1506 29),(R Z6168 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2516 113),(R (R Z7632 u59 59) u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3823⟩,⟨⟨Z606,Z5181,Z606,Z606⟩,⟨Z1828,(R Z6518 u28 28),Z1828,Z1828⟩,Z2773,(R Z4124 u79 79)⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),Z5460,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨(R Z2107 u42 42),(R Z6817 u64 64),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R Z4556 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4696,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,Z5519,Z1128,Z1128⟩,⟨(R u106 Z2186 106),(R (R (R Z6944 u16 16) u59 59) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z227 65),(R Z4874 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,Z5954,Z1348,Z1348⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3613⟩,⟨⟨Z476,(R (R Z5064 u79 79) u102 102),Z476,Z476⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6314 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z7802 u64 64) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3883⟩,⟨⟨(R Z720 u80 80),(R Z5236 u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1866 u104 104),(R Z6604 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u24 Z2844 24),(R (R Z4219 u79 79) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4749,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,Z5577,Z1167,Z1167⟩,⟨Z2241,(R (R (R Z7080 u16 16) u59 59) u80 80),Z2241,Z2241⟩,Z3320⟩,⟨⟨Z285,(R (R Z4928 u79 79) u102 102),Z285,Z285⟩,⟨(R (R (R Z1463 u84 84) u91 91) u124 124),Z6012,(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R (R Z1463 u84 84) u91 91) u124 124)⟩,⟨Z2435,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2435,Z2435⟩,Z3672⟩,⟨⟨(R u106 Z504 106),Z5105,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1734 u42 42),Z6350,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u60 Z2645 60),Z4028⟩,⟨⟨Z908,(R Z5275 u79 79),Z908,Z908⟩,⟨Z1948,(R Z6704 u59 59),Z1948,Z1948⟩,(R (R Z2891 u88 88) u104 104),Z4350⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4775 u79 79) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5645,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R u106 Z2281 106),(R (R (R Z7400 u16 16) u28 28) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3413⟩,⟨⟨(R u103 Z336 103),Z4974,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1494 93),Z6076,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2498 49),Z7553,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3759⟩,⟨⟨Z567,Z5144,Z567,Z567⟩,⟨(R u103 Z1808 103),Z6426,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2742,(R Z4085 u102 102)⟩,⟨⟨(R Z985 u84 84),Z5427,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2042,(R (R (R Z6791 u16 16) u59 59) u80 80),Z2042,Z2042⟩,(R u106 Z2989 106),Z4449⟩⟩,⟨⟨⟨Z174,Z4822,Z174,Z174⟩,⟨(R u29 Z1261 29),Z5748,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2319 109),(R (R (R Z7435 u16 16) u28 28) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3495⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5017,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1510 29),(R Z6202 u104 104),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2522,(R (R Z7708 u28 28) u104 104),Z2522,Z2522⟩,Z3859⟩,⟨⟨(R Z613 u80 80),(R Z5208 u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1832,(R Z6538 u104 104),Z1832,Z1832⟩,(R Z2783 u102 102),Z4151⟩,⟨⟨(R u29 Z1051 29),Z5468,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z2121 109),(R (R Z6837 u28 28) u59 59),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3141 93) 109),Z4583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4603 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1091,(R Z5477 u102 102),Z1091,Z1091⟩,⟨(R u106 Z2171 106),(R Z6857 u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z185,Z4849,Z185,Z185⟩,⟨Z1307,Z5774,Z1307,Z1307⟩,⟨(R u109 Z2324 109),(R (R (R Z7440 u16 16) u28 28) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3566⟩,⟨⟨(R u1 Z408 1),Z5042,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),Z6238,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),(R Z7742 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3868⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5216 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1846,Z6550,Z1846,Z1846⟩,(R u63 Z2796 63),Z4168⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1144 u88 88),Z5538,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2210 u59 59),Z6994,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3305⟩,⟨⟨Z256,Z4907,Z256,Z256⟩,⟨Z1356,Z5980,Z1356,Z1356⟩,⟨(R u109 Z2365 109),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3619⟩,⟨⟨Z488,Z5088,Z488,Z488⟩,⟨Z1659,(R (R Z6322 u16 16) u80 80),Z1659,Z1659⟩,⟨(R u113 Z2602 113),(R (R Z7811 u64 64) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3976⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z5243 u79 79),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1871,(R (R Z6622 u59 59) u104 104),Z1871,Z1871⟩,(R u24 Z2853 24),(R Z4237 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4757,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1195 u88 88),Z5603,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u60 Z2252 60),(R (R (R Z7200 u16 16) u59 59) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3331⟩,⟨⟨(R Z296 u102 102),Z4952,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z6028 u64 64),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7484 u16 16) u59 59) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3690⟩,⟨⟨Z519,Z5113,Z519,Z519⟩,⟨(R u106 Z1753 106),Z6382,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R Z2675 u124 124),Z4052⟩,⟨⟨(R Z932 u84 84),(R Z5299 u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u103 Z2019 103),(R (R Z6733 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u113 Z2933 113),Z4377⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4802,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u20 Z1213 20) 24),Z5713,(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨(R u45 Z2298 45),(R (R (R Z7409 u16 16) u59 59) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3451⟩,⟨⟨Z354,Z4986,Z354,Z354⟩,⟨(R u93 Z1499 93),(R Z6096 u59 59),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),(R Z7582 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3771⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5155,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1820,Z6440,Z1820,Z1820⟩,Z2754,Z4101⟩,⟨⟨(R u20 Z993 20),Z5438,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2047,Z6808,Z2047,Z2047⟩,(R (R Z3046 u124 124) u127 127),(R Z4520 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4616 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1099 24),Z5499,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u106 Z2177 106),(R (R Z6883 u59 59) u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3195⟩,⟨⟨(R Z191 u84 84),Z4857,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1333 u28 28),Z5784,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2329,(R (R Z7444 u16 16) u80 80),Z2329,Z2329⟩,Z3575⟩,⟨⟨(R u65 Z440 65),Z5049,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1535 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2551 113),(R Z7758 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3876⟩,⟨⟨Z671,(R Z5222 u79 79),Z671,Z671⟩,⟨Z1853,(R Z6572 u104 104),Z1853,Z1853⟩,(R u103 Z2823 103),Z4184⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4738,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1149 24),Z5549,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2220,(R Z7011 u104 104),Z2220,Z2220⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z264,Z4916,Z264,Z264⟩,⟨(R (R (R u27 Z1381 27) u28 28) u31 31),Z5992,(R (R (R u27 Z1381 27) u28 28) u31 31),(R (R (R u27 Z1381 27) u28 28) u31 31)⟩,⟨(R u45 Z2386 45),(R (R (R (R Z7466 u16 16) u59 59) u80 80) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3635⟩,⟨⟨Z496,(R Z5093 u102 102),Z496,Z496⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6330 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2612 113),Z3996⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5262 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1936,(R Z6648 u59 59),Z1936,Z1936⟩,Z2868,Z4316⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),Z5615,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u60 Z2262 60),(R (R Z7294 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3351⟩,⟨⟨Z300,(R Z4957 u102 102),Z300,Z300⟩,⟨(R u93 Z1487 93),Z6050,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R (R Z7488 u16 16) u59 59) u64 64) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3719⟩,⟨⟨Z542,Z5122,Z542,Z542⟩,⟨(R Z1787 u39 39),(R Z6408 u28 28),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R (R Z2680 u84 84) u124 124),Z4063⟩,⟨⟨(R u27 (R u20 Z941 20) 27),(R Z5308 u79 79),(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6779 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2946,Z4401⟩⟩,⟨⟨⟨Z139,Z4809,Z139,Z139⟩,⟨(R u24 Z1217 24),(R Z5721 u102 102),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7416 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3458⟩,⟨⟨Z360,Z5006,Z360,Z360⟩,⟨(R u29 Z1503 29),(R Z6138 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2513 113),(R Z7616 u59 59),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3816⟩,⟨⟨Z600,(R Z5163 u102 102),Z600,Z600⟩,⟨Z1824,(R (R Z6504 u28 28) u104 104),Z1824,Z1824⟩,Z2764,Z4115⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R Z5455 u102 102),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨(R Z2051 u39 39),Z6812,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R (R (R Z3050 u91 91) u124 124) u127 127),Z4537⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4687,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1111 24),Z5511,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u106 Z2183 106),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3208⟩,⟨⟨(R u1 Z195 1),Z4866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1344,Z5853,Z1344,Z1344⟩,⟨(R u45 Z2337 45),(R (R Z7448 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3593⟩,⟨⟨Z459,(R Z5060 u79 79),Z459,Z459⟩,⟨Z1606,(R (R Z6310 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R Z7786 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3880⟩,⟨⟨Z696,(R Z5229 u79 79),Z696,Z696⟩,⟨Z1860,Z6584,Z1860,Z1860⟩,Z2840,(R Z4204 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4745,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1158 24),(R Z5557 u102 102),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2238,(R (R (R Z7071 u16 16) u28 28) u80 80),Z2238,Z2238⟩,(R Z3316 u124 124)⟩,⟨⟨Z276,(R Z4924 u79 79),Z276,Z276⟩,⟨Z1451,Z6004,Z1451,Z1451⟩,⟨(R u109 Z2409 109),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3644⟩,⟨⟨(R u106 Z500 106),Z5100,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6344 u16 16) u59 59) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2616 113),(R Z4013 u102 102)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5268 u79 79) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1945,Z6664,Z1945,Z1945⟩,(R Z2888 u88 88),(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4771 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1205 24),Z5638,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2273,(R Z7330 u59 59),Z2273,Z2273⟩,Z3384⟩,⟨⟨(R u103 Z330 103),Z4966,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1491 93),Z6064,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7499 u59 59),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3741⟩,⟨⟨(R (R Z563 u79 79) u91 91),(R Z5139 u102 102),(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,⟨(R u103 Z1797 103),(R Z6418 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2720 113),Z4080⟩,⟨⟨Z981,(R Z5422 u102 102),Z981,Z981⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6786 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u106 Z2978 106),Z4428⟩⟩,⟨⟨⟨Z159,Z4816,Z159,Z159⟩,⟨(R u24 Z1221 24),Z5741,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u109 Z2316 109),(R (R (R Z7421 u16 16) u59 59) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3465⟩,⟨⟨(R u24 Z369 24),(R Z5012 u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u29 Z1507 29),Z6178,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),(R (R Z7689 u28 28) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3830⟩,⟨⟨Z607,Z5183,Z607,Z607⟩,⟨Z1829,(R (R Z6528 u28 28) u59 59),Z1829,Z1829⟩,Z2775,Z4132⟩,⟨⟨Z1042,Z5462,Z1042,Z1042⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6829 u28 28),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4701,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1139,Z5532,Z1139,Z1139⟩,⟨(R u106 Z2187 106),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z232 65),Z4894,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,(R (R Z5970 u16 16) u80 80),Z1349,Z1349⟩,⟨(R u109 Z2358 109),(R (R Z7454 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3614⟩,⟨⟨(R Z482 u42 42),(R Z5067 u79 79),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1655 u80 80),(R (R Z6316 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),(R Z7803 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3885⟩,⟨⟨(R Z721 u80 80),(R Z5237 u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1867 u104 104),(R Z6606 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2846,(R (R Z4220 u79 79) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4751 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,Z5579,Z1190,Z1190⟩,⟨Z2242,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2242,Z2242⟩,Z3321⟩,⟨⟨Z287,(R Z4931 u79 79),Z287,Z287⟩,⟨(R (R (R Z1464 u84 84) u91 91) u124 124),Z6016,(R (R (R Z1464 u84 84) u91 91) u124 124),(R (R (R Z1464 u84 84) u91 91) u124 124)⟩,⟨Z2446,(R (R Z7479 u16 16) u80 80),Z2446,Z2446⟩,Z3675⟩,⟨⟨(R u106 Z505 106),(R Z5106 u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1735,Z6362,Z1735,Z1735⟩,(R u60 (R u20 Z2646 20) 60),Z4029⟩,⟨⟨Z926,(R (R Z5280 u79 79) u102 102),Z926,Z926⟩,⟨Z1949,(R (R Z6710 u59 59) u64 64),Z1949,Z1949⟩,(R (R Z2892 u88 88) u104 104),Z4352⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4779 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1209 24),Z5648,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u106 Z2283 106),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3417⟩,⟨⟨(R u103 Z342 103),Z4975,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1495 93),Z6078,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2505 49),(R Z7555 u59 59),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3760⟩,⟨⟨Z569,Z5146,Z569,Z569⟩,⟨(R u103 Z1809 103),Z6428,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2748,(R Z4087 u102 102)⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5432,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2043,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2043,Z2043⟩,Z2990,Z4451⟩⟩,⟨⟨⟨Z176,Z4824,Z176,Z176⟩,⟨(R u93 Z1286 93),(R Z5755 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2320 109),(R (R (R (R Z7436 u16 16) u28 28) u80 80) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3496⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5019,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1527 93),Z6210,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),(R (R Z7730 u28 28) u59 59),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3860⟩,⟨⟨(R Z614 u80 80),(R Z5209 u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1834,(R Z6540 u104 104),Z1834,Z1834⟩,(R Z2784 u102 102),Z4152⟩,⟨⟨(R u93 Z1070 93),Z5469,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2122 109),(R Z6840 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3150 93) 109),Z4584⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25358 ok25358)
