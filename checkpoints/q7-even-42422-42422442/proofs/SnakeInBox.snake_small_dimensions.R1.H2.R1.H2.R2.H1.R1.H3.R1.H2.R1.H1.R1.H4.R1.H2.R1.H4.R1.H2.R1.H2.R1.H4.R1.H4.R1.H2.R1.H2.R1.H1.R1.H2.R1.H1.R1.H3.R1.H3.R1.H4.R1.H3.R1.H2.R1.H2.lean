import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s32939 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 417827) (lf 783713201815928862) (lf 417827) (lf 417827)) (node (lf 11953940561512800755778) (lf 1130517865075179532) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040911015) (lf 9076897093423981297774) (lf 16040911015) (lf 16040911015))) (node (node (lf 1188989885655097348) (lf 1008893184392585246) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3020251149) (lf 1135012670488936512) (lf 3020251149) (lf 3020251149)) (node (lf 114912724082829) (lf 1130537657895387172) (lf 114912724082829) (lf 114912724082829)) (lf 2007157)) (node (node (lf 13959807112) (lf 1135007172595253302) (lf 13959807112) (lf 13959807112)) (node (lf 134702591025317) (lf 819750794927980590) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384919) (lf 666607513789169672) (lf 14564384919) (lf 14564384919)) (lf 3162371)) (node (node (lf 18143619768341) (lf 7379481339386699038744) (lf 18143619768341) (lf 18143619768341)) (node (lf 11584834534455200006170) (lf 8265060179407863906358) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12986944728738600517712) (lf 1044949469739221024) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522869))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 8264961087021922041886) (lf 125905692565637) (lf 125905692565637)) (node (lf 15436791942) (lf 1130534357884059662) (lf 15436791942) (lf 15436791942)) (lf 1941613)) (node (node (lf 1006739467) (lf 783720904101576748) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763625100) (lf 783720898397323308) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 1130531062167699512) (lf 1712209) (lf 1712209)) (lf 7986667575)) (node (node (lf 99516071190675) (lf 963882476215304259) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 7896125293534955274286) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973286937) (lf 9076770936559321677832) (lf 5973286937) (lf 5973286937)) (lf 3326217)) (node (node (lf 48930482233353) (lf 7527091320773662916632) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094074925) (lf 9298077853035035983936) (lf 4094074925) (lf 4094074925)) (node (lf 843843) (lf 7674674287159932289060) (lf 843843) (lf 843843)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 774708756306296856) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360903) (lf 9298077834343338311710) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490495625) (lf 1130493676490096662) (lf 13490495625) (lf 13490495625)) (lf 15906480301)) (node (node (lf 13758472325) (lf 1135001675037114412) (lf 13758472325) (lf 13758472325)) (node (lf 1071961176664260774) (lf 7896026213243641315372) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712329) (lf 140754334285892) (lf 1712329) (lf 1712329)) (lf 7986683961)) (node (node (lf 17044108140551) (lf 6641539518842936737816) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653868811560468630) (lf 864790089736650804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 972858889278324756) (lf 680011) (lf 680011)) (lf 3440927)) (node (node (lf 972861642219094152) (lf 918817892102406168) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592287) (lf 963882476215320652) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 9076626837863919976486) (lf 7047258181) (lf 7047258181)) (lf 3211601))) (node (node (node (lf 10134560903) (lf 1134996726496591896) (lf 10134560903) (lf 10134560903)) (node (lf 828755251310133384) (lf 819750800967778350) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302231115) (lf 138002668584992) (lf 5302231115) (lf 5302231115)) (lf 17248936169)) (node (node (lf 10671480971) (lf 918833285130903604) (lf 10671480971) (lf 10671480971)) (node (lf 12282388627) (lf 9298077842039919706156) (lf 12282388627) (lf 12282388627)) (node (lf 16443449493) (lf 1130537662458789992) (lf 16443449493) (lf 16443449493)) (lf 1711436585126035516)) (node (node (lf 100615582834823) (lf 963862689435271192) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 8265105214304626065460) (lf 106115288719513) (lf 106115288719513)) (node (lf 794719) (lf 828753594659684384) (lf 794719) (lf 794719)) (lf 3227943)) (node (node (lf 86441664369572614550798358) (lf 1134999475678314526) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592289) (lf 1130504670667014152) (lf 4362592289) (lf 4362592289)) (node (lf 16443547813) (lf 8560226106682844512324) (lf 16443547813) (lf 16443547813)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3162479) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 6715425577628246376478) (lf 1466531) (lf 1466531)) (node (lf 11953940561512599404548) (lf 1130534357749841932) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1908841)) (node (node (lf 110511187370119) (lf 95668787241006) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315234829) (lf 1008916278968844360) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323589) (lf 1130511269750145062) (lf 130306155323589) (lf 130306155323589)) (lf 7852564533)) (node (node (lf 3422740499) (lf 105558351306816) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759972) (lf 7379562416274619760686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038103) (lf 7969669054559328321544) (lf 14967038103) (lf 14967038103)) (lf 3260675)) (node (node (lf 18143619768329) (lf 8264925054926368129048) (lf 18143619768329) (lf 18143619768329)) (node (lf 2056381) (lf 1135007169977630774) (lf 2056381) (lf 2056381)) (node (lf 12986944727638820388896) (lf 1062968266563715104) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3506487))) (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 864777995108745246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 137998641659924) (lf 44535120437257) (lf 44535120437257)) (lf 68726792233005)) (node (node (lf 13624270987) (lf 864785697394393132) (lf 13624270987) (lf 13624270987)) (node (lf 3154436111) (lf 6715425585324827770924) (lf 3154436111) (lf 3154436111)) (node (lf 53331750395977) (lf 1107986671322202139) (lf 53331750395977) (lf 53331750395977)) (lf 135805189939383)) (node (node (lf 12147925139) (lf 117653516173379) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957927) (lf 1135002771931119662) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509769) (lf 7674584201973245181964) (lf 123709622509769) (lf 123709622509769)) (lf 3162383)) (node (node (lf 84628054252200188107194376) (lf 9297978751853001097240) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12953559213) (lf 8265105220901695832128) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 7674728330355460833316) (lf 1990885) (lf 1990885)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 810737553325326360) (lf 13221601413) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 8265105202209998159902) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638143177) (lf 1130517865746268182) (lf 15638143177) (lf 15638143177)) (lf 7449960527)) (node (node (lf 11610988677) (lf 900815593925050414) (lf 11610988677) (lf 11610988677)) (node (lf 8781505959233624260750) (lf 7527136367765052981292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761491) (lf 1130534362313244752) (lf 1761491) (lf 1761491)) (lf 7047159865)) (node (node (lf 30238650327059) (lf 7526983234382605828120) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655861) (lf 7527172400960118521908) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 9076861015148939018260) (lf 1827019) (lf 1827019)) (lf 3178785)) (node (node (lf 972878684850651272) (lf 963853888912998424) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516151) (lf 9298167931624653324364) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1153052357631524902) (lf 7315693605) (lf 7315693605)) (lf 3342675))) (node (node (node (lf 11208351879) (lf 774706001822973982) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 1135002774884286510) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679437) (lf 138004682096672) (lf 1679437) (lf 1679437)) (lf 15906709713)) (node (node (lf 11745353871) (lf 1008905283517022260) (lf 11745353871) (lf 11745353871)) (node (lf 31339638579237) (lf 8265105209906579554348) (lf 31339638579237) (lf 31339638579237)) (node (lf 134154915823764) (lf 1130537662727225452) (lf 134154915823764) (lf 134154915823764)) (lf 1153060609606910140)) (node (node (lf 118208171532435) (lf 6641602569237720039448) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973658265) (lf 7527136373262611120182) (lf 101716973658265) (lf 101716973658265)) (node (lf 6376054815) (lf 140748628738080) (lf 6376054815) (lf 6376054815)) (lf 3391789)) (node (node (lf 122056462221454) (lf 7084324430306089467934) (lf 122056462221454) (lf 122056462221454)) (node (lf 141300197744825) (lf 1130531058946473992) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449944167) (lf 9076861041537218084932) (lf 7449944167) (lf 7449944167)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 810734799580200990) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026932878649892996) (lf 1130485979371716622) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638257833)) (node (node (lf 92919001325701) (lf 109962438402120) (lf 92919001325701) (lf 92919001325701)) (node (lf 103915460010125) (lf 123156577386574) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 1130533259983028262) (lf 936861435992506508) (lf 936861435992506508)) (lf 139104664461493)) (node (node (lf 12013723795) (lf 918844286085726280) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796951) (lf 8265006131814288850990) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332287348809) (lf 7674584199774221926408) (lf 53332287348809) (lf 53332287348809)) (lf 3416479)) (node (node (lf 48932092846103) (lf 7379508360984463310872) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466539) (lf 7527172407557188288576) (lf 1466539) (lf 1466539)) (node (lf 140752589668560) (lf 1071984262045827104) (lf 140752589668560) (lf 140752589668560)) (lf 3506491))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 7527172388865490616350) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333810761) (lf 1130517865612050452) (lf 57730333810761) (lf 57730333810761)) (lf 16980484331)) (node (node (lf 1206988890263601156) (lf 918828892922937388) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61026049777679) (lf 810742496161595436) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085556937) (lf 972885277557686299) (lf 123709085556937) (lf 123709085556937)) (lf 1112522164304265398)) (node (node (lf 99516071190661) (lf 1008923970718318659) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 7084369478396991160372) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272217) (lf 7674584203072756809742) (lf 15101272217) (lf 15101272217)) (lf 3162391)) (node (node (lf 101715094462601) (lf 7896071238244798824472) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548469) (lf 8265060189303468556360) (lf 1548469) (lf 1548469)) (node (lf 1892515) (lf 8781587017975575740452) (lf 1892515) (lf 1892515)) (lf 3457353))) (node (node (node (lf 1105927) (lf 900809545872900120) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 810742502201393196) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 1130534358420930582) (lf 128107132035269) (lf 128107132035269)) (lf 7449731119)) (node (node (lf 25840603750411) (lf 1008901984982138926) (lf 25840603750411) (lf 25840603750411)) (node (lf 20401618988) (lf 9298023798844391161900) (lf 20401618988) (lf 20401618988)) (node (lf 14430134419) (lf 1130531064315183192) (lf 14430134419) (lf 14430134419)) (lf 1693417238545760312)) (node (node (lf 84023517546404981246148614) (lf 9297870665461944008728) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542169) (lf 9298059832039456702516) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056395) (lf 7674584207470803320854) (lf 2056395) (lf 2056395)) (lf 3178789)) (node (node (lf 12617678988) (lf 9298122867041077215256) (lf 12617678988) (lf 12617678988)) (node (lf 12953575607) (lf 9298167937122211463254) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 9076770962947600744504) (lf 15906709733) (lf 15906709733)) (lf 3490135))) (node (node (node (lf 1368199) (lf 819744752982736926) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 1008905283852566580) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 1130494776941264932) (lf 59928551661581) (lf 59928551661581)) (lf 130857723298000)) (node (node (lf 9597722761) (lf 864791188510081078) (lf 9597722761) (lf 9597722761)) (node (lf 64325255864341) (lf 7527082325669036064814) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856315822162) (lf 1130537662861443182) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 210014640521278)) (node (node (lf 118209782210711) (lf 7527046284777389129752) (lf 118209782210711) (lf 118209782210711)) (node (lf 833265998702641304) (lf 9298023804341949300790) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101321431) (lf 1071957873766367264) (lf 15101321431) (lf 15101321431)) (lf 3211569)) (node (node (lf 53328528793625) (lf 7895981169550786134046) (lf 53328528793625) (lf 53328528793625)) (node (lf 140750441922748) (lf 1130538755527983112) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927719) (lf 9076861048134287851600) (lf 7449927719) (lf 7449927719)) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 7379517371482252951582) (lf 99517413531813) (lf 99517413531813)) (node (lf 15436792008) (lf 1130517865209397262) (lf 15436792008) (lf 15436792008)) (lf 7449976939)) (node (node (lf 13490266249) (lf 123156577935456) (lf 13490266249) (lf 13490266249)) (node (lf 1062952877763674276) (lf 6641611587432091074604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879407095882) (lf 140754334040102) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 974963)) (node (node (lf 29138736029701) (lf 1008916274136809539) (lf 29138736029701) (lf 29138736029701)) (node (lf 30239992635415) (lf 7896107279136445759534) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 8560172030501967134728) (lf 5973401625) (lf 5973401625)) (lf 3178761)) (node (node (lf 31337759285257) (lf 8264952076524132401176) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 9298059838636526469184) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 140753461166112) (lf 942181) (lf 942181)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 96218610196615) (lf 9298059819944828796958) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101460473106039078920) (lf 1130534358286712852) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 15906676941)) (node (node (lf 13758472331) (lf 963864889196724268) (lf 13758472331) (lf 13758472331)) (node (lf 105015105872015) (lf 7084369473998944649260) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206733) (lf 1130534361507938372) (lf 15101206733) (lf 15101206733)) (lf 7986913369)) (node (node (lf 1220741) (lf 1135030259721961539) (lf 1220741) (lf 1220741)) (node (lf 9076653869361651925158) (lf 8264961099116549947444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 1153052356020912142) (lf 761939) (lf 761939)) (lf 3490073)) (node (node (lf 119307280490633) (lf 900803493592891416) (lf 119307280490633) (lf 119307280490633)) (node (lf 2072765) (lf 1135017065582280776) (lf 2072765) (lf 2072765)) (node (lf 1089999768121016482) (lf 9076861023945032040484) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3490125))) (node (node (node (lf 1543626759) (lf 83568118751256) (lf 1543626759) (lf 1543626759)) (node (lf 101716168319113) (lf 918828893258481708) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 137999715434528) (lf 128106595131529) (lf 128106595131529)) (lf 131407344877742)) (node (node (lf 9961448981879698046982) (lf 819754099167117364) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 92487031301390908245950482) (lf 9298059827641410191404) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443400389) (lf 1130538760896692312) (lf 16443400389) (lf 16443400389)) (lf 2072701)) (node (node (lf 118207768879251) (lf 864783497632940056) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719541) (lf 9298077846437966217268) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369933) (lf 828752495148040224) (lf 8389369933) (lf 8389369933)) (lf 3309861)) (node (node (lf 12617678988) (lf 819747501761806366) (lf 12617678988) (lf 12617678988)) (node (lf 12819292319) (lf 1130485978969063432) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 9076897063737167347768) (lf 16443613413) (lf 16443613413)) (lf 3473755))) (node (node (node (lf 9740205143286557491204) (lf 918823944785068062) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772016811) (lf 963870387090407478) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 1130522264732368932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986913395)) (node (node (lf 9530605704) (lf 963870381587324982) (lf 9530605704) (lf 9530605704)) (node (lf 93091568025198314593337364) (lf 9297969756748374245422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 1130538762775740532) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249050817)) (node (node (lf 7896026202252887867526) (lf 9297933715856727310360) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 8265042165009354391606) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 972885277557686304) (lf 1843297) (lf 1843297)) (lf 3375413)) (node (node (lf 10625756967207516225560) (lf 6715398556030482104350) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 614467) (lf 1130493675819008012) (lf 614467) (lf 614467)) (node (lf 1908967) (lf 9076861061328427384936) (lf 1908967) (lf 1908967)) (lf 3178857))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 7895990176750040891422) (lf 1351843) (lf 1351843)) (node (lf 11953832472922519257092) (lf 1130522263121756172) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2023655) (lf 1153056760912593012) (lf 2023655) (lf 2023655))) (node (node (lf 10268778631) (lf 1134996726899245086) (lf 10268778631) (lf 10268778631)) (node (lf 7315234859) (lf 918844286421270600) (lf 7315234859) (lf 7315234859)) (node (lf 130305886871749) (lf 1130538757407031332) (lf 130305886871749) (lf 130305886871749)) (lf 8389566579)) (node (node (lf 13959790728) (lf 1135007169977540662) (lf 13959790728) (lf 13959790728)) (node (lf 134702591025301) (lf 7896026214343152943150) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 6789068426640514777096) (lf 135804250415255) (lf 135804250415255)) (lf 3187075)) (node (node (lf 13745439023113) (lf 7527055291976643887128) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 9298077847537477845046) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517664) (lf 1071971067906097184) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359031))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 9297978755151535980574) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 1130538755930636302) (lf 1646665) (lf 1646665)) (lf 68726792478797)) (node (node (lf 2885804043) (lf 783720897659125804) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 7895990184446622285868) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 1130533261190987832) (lf 44535523156041) (lf 44535523156041)) (lf 7986896983)) (node (node (lf 10268876947) (lf 1008918473160097859) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 8265060175009817395246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 9076861008551869251592) (lf 15101272279) (lf 15101272279)) (lf 3178765)) (node (node (lf 48932092911641) (lf 819738700300075032) (lf 48932092911641) (lf 48932092911641)) (node (lf 8389107765) (lf 963875879145553984) (lf 8389107765) (lf 8389107765)) (node (lf 843811) (lf 8707691955289546227748) (lf 843811) (lf 843811)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 774702703288090648) (lf 13221568645) (lf 13221568645)) (node (lf 127005875364007) (lf 963857187447881758) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564335817) (lf 1130494776001740822) (lf 14564335817) (lf 14564335817)) (lf 139104127590605)) (node (node (lf 1417357) (lf 810743601377476654) (lf 1417357) (lf 1417357)) (node (lf 1071952929991475342) (lf 8264961094718503436332) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1843409) (lf 1130522267685158992) (lf 1843409) (lf 1843409)) (lf 7852597337)) (node (node (lf 30238650343447) (lf 6715326495137909162008) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 7896071253637961613364) (lf 1515577) (lf 1515577)) (node (lf 614427) (lf 1107966880112705556) (lf 614427) (lf 614427)) (lf 3473695)) (node (node (lf 972878684850667668) (lf 7896125281440327368728) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 532543) (lf 1135019264605536332) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 9076770953051996094502) (lf 7047258149) (lf 7047258149)) (lf 3244369))) (node (node (node (lf 11208302727) (lf 1134990677303123992) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468516) (lf 900815594260594734) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772262603) (lf 138003205521440) (lf 15772262603) (lf 15772262603)) (lf 16040927441)) (node (node (lf 11745222795) (lf 98966985883700) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 963864884029276204) (lf 16308953267) (lf 16308953267)) (node (lf 16443285653) (lf 1130538761970434152) (lf 16443285653) (lf 16443285653)) (lf 14020088509751603462204)) (node (node (lf 118207768879239) (lf 1008898685709058072) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107875993) (lf 9298122882434240004148) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510338079) (lf 936839987327189024) (lf 6510338079) (lf 6510338079)) (lf 3260711)) (node (node (lf 86441664369572614550798350) (lf 6420241643651337650206) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4362575905) (lf 1130511267736879112) (lf 4362575905) (lf 4362575905)) (node (lf 15369543845) (lf 8560262135479863541828) (lf 15369543845) (lf 15369543845)) (lf 3408225)))) (node (node (node (node (lf 286731) (lf 3211631) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 7084360459103108497438) (lf 1351717) (lf 1351717)) (node (lf 13758963909) (lf 1130537656284774412) (lf 13758963909) (lf 13758963909)) (lf 7047258185)) (node (node (lf 10268778629) (lf 98967322124340) (lf 10268778629) (lf 10268778629)) (node (lf 59926403915789) (lf 1135017068535447624) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 1130517866820010022) (lf 114912724033677) (lf 114912724033677)) (lf 16980549875)) (node (node (lf 10134659219) (lf 963875879145463872) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 7527136368864564609070) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650839) (lf 828737101985218568) (lf 16577650839) (lf 16577650839)) (lf 3293443)) (node (node (lf 48930482233367) (lf 9297942723055982067736) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564851) (lf 8265105215404137693238) (lf 1564851) (lf 1564851)) (node (lf 141302345441489) (lf 1071975465952673824) (lf 141302345441489) (lf 141302345441489)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 7896071241543333707806) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 1130493676355878932) (lf 57730333745221) (lf 57730333745221)) (lf 13429788191944845590604)) (node (node (lf 909820592747806859) (lf 864785690951942188) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 7449468967) (lf 7084360466799689891884) (lf 7449468967) (lf 7449468967)) (node (lf 1513254010252525640) (lf 1130538758749208632) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 135805928259798)) (node (node (lf 10268876933) (lf 123151745400899) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091751) (lf 8265105211006091182126) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509721) (lf 8707691942095406694412) (lf 123709622509721) (lf 123709622509721)) (lf 3244303)) (node (node (lf 84122774184073) (lf 7379562404179991855128) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581245) (lf 9298122889031309770816) (lf 1581245) (lf 1581245)) (node (lf 1876131) (lf 7969930278730879074340) (lf 1876131) (lf 1876131)) (lf 3260741))) (node (node (node (lf 11074183301) (lf 810731500307120152) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 9298122870339612098590) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270217) (lf 1130522263792844822) (lf 14564270217) (lf 14564270217)) (lf 7449960495)) (node (node (lf 13758472325) (lf 918829986596020270) (lf 13758472325) (lf 13758472325)) (node (lf 4362461229) (lf 864785691690139692) (lf 4362461229) (lf 4362461229)) (node (lf 1990867) (lf 1130537660848177232) (lf 1990867) (lf 1990867)) (lf 1693418338862825528)) (node (node (lf 47832447049751) (lf 711652309242986520) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558553) (lf 900818886755680308) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 936831191234117654) (lf 2056415) (lf 2056415)) (lf 3211553)) (node (node (lf 253979) (lf 1008889885857792024) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 1008923970718318670) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 9076897053841562697766) (lf 7852564549) (lf 7852564549)) (lf 3359063))) (node (node (node (lf 1171591) (lf 783715955963707422) (lf 1171591) (lf 1171591)) (node (lf 1044936279962452104) (lf 819754099502661684) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162629) (lf 138005084799008) (lf 59928820162629) (lf 59928820162629)) (lf 17248919761)) (node (node (lf 96217938911371) (lf 1008905279020490804) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864371) (lf 9298167914032467279916) (lf 64325255864371) (lf 64325255864371)) (node (lf 134154513055892) (lf 1108015258624950299) (lf 134154513055892) (lf 134154513055892)) (lf 1139548161054703804)) (node (node (lf 118209782145171) (lf 6715389545532692463640) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288604825) (lf 864791189248278582) (lf 106115288604825) (lf 106115288604825)) (node (lf 778319) (lf 882806686598234144) (lf 778319) (lf 778319)) (lf 3457325)) (node (node (lf 122058542669974) (lf 7379472335485979164702) (lf 122058542669974) (lf 122058542669974)) (node (lf 106115624304824) (lf 1130533257969762312) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986815079) (lf 1153055658179723332) (lf 7986815079) (lf 7986815079)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 10773348927599370608674) (lf 8264952079822667284510) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15503909065) (lf 1130494775464869902) (lf 15503909065) (lf 15503909065)) (lf 15638241449)) (node (node (lf 110511187370117) (lf 112161461657676) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304812884133) (lf 1008923975550238806) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697804) (lf 1130534359494672422) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16980549813)) (node (node (lf 14161207443) (lf 918844280247222339) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 9298023799943902789678) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 7969822176946659196936) (lf 6510288983) (lf 6510288983)) (lf 3449251)) (node (node (lf 18143619751945) (lf 7527082313574408159256) (lf 18143619751945) (lf 18143619751945)) (node (lf 2056371) (lf 900825483825446976) (lf 2056371) (lf 2056371)) (node (lf 140752589619408) (lf 1108013059601661984) (lf 140752589619408) (lf 140752589619408)) (lf 3522875))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 900806792127774750) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852041) (lf 1130522263658627092) (lf 48933703852041) (lf 48933703852041)) (lf 15906726093)) (node (node (lf 9887797121270128132100) (lf 918828887084392492) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 91277957943849737030778894) (lf 7896017206044386557996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027432137) (lf 1130522266879852612) (lf 14027432137) (lf 14027432137)) (lf 135805122822326)) (node (node (lf 10268876933) (lf 1135024764781297750) (lf 10268876933) (lf 10268876933)) (node (lf 100617327796375) (lf 7379517383576880857140) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564270233) (lf 1153012773601722382) (lf 14564270233) (lf 14564270233)) (lf 3211543)) (node (node (lf 119307280507017) (lf 8265006119719660945432) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091061) (lf 9298077857433082495048) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 9002947946860493013028) (lf 1990891) (lf 1990891)) (lf 3375437))) (node (node (node (lf 1006706695) (lf 900803493190197272) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335497) (lf 819749701456150572) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 1130537656955863062) (lf 114912455598217) (lf 114912455598217)) (lf 13503516619794991923246)) (node (node (lf 43432789794827) (lf 1008901980485607470) (lf 43432789794827) (lf 43432789794827)) (node (lf 1466419) (lf 7527172396562072010796) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 1130533263338471512) (lf 16309182611) (lf 16309182611)) (lf 2072827)) (node (node (lf 84023517546408279848181766) (lf 774711505085366296) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362543157) (lf 918833285265195060) (lf 4362543157) (lf 4362543157)) (node (lf 137453853360330) (lf 9076545764274534137878) (lf 137453853360330) (lf 137453853360330)) (lf 3195173)) (node (node (lf 1212556) (lf 9298167903037351002136) (lf 1212556) (lf 1212556)) (node (lf 12953575599) (lf 1130480481410842632) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 1153040264211398712) (lf 16443580645) (lf 16443580645)) (lf 3539287))) (node (node (node (lf 1122313) (lf 864777994370547742) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 864791195288076342) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 1130504672546062372) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140753462198480)) (node (node (lf 14026924173) (lf 918834384642531382) (lf 14026924173) (lf 14026924173)) (node (lf 64324987297813) (lf 810743595673223214) (lf 64324987297813) (lf 64324987297813)) (node (lf 12617996333166656897046) (lf 1108016358136594459) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 210014103650366)) (node (node (lf 118209782145159) (lf 774702704026288152) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495894168) (lf 7527172402059630149686) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101321375) (lf 1107986671322202144) (lf 15101321375) (lf 15101321375)) (lf 3244337)) (node (node (lf 53330676293663) (lf 8264916051025648255006) (lf 53330676293663) (lf 53330676293663)) (node (lf 140750441922744) (lf 140754333794312) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798631) (lf 1153056758496673872) (lf 7986798631) (lf 7986798631)) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 95119098552453) (lf 7527091324072197799966) (lf 95119098552453) (lf 95119098552453)) (node (lf 14362935430) (lf 1130522263255973902) (lf 14362935430) (lf 14362935430)) (lf 16040960235)) (node (node (lf 110512261243017) (lf 123156577386563) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062944631225090188) (lf 6715398563727063498796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322848423588720623630) (lf 1130511270958104632) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 974951)) (node (node (lf 1243006692703223812) (lf 1135017065582231619) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 65424633258007) (lf 8265042160611307880494) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510288969) (lf 7969930263337716285448) (lf 6510288969) (lf 6510288969)) (lf 3211529)) (node (node (lf 48929945329673) (lf 9297969744653746339864) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575925) (lf 918839882334961728) (lf 4362575925) (lf 4362575925)) (node (lf 827459) (lf 1108019656671526944) (lf 827459) (lf 827459)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 734173610880778264) (lf 4630814725) (lf 4630814725)) (node (lf 127005338443943) (lf 918821190637289502) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399365) (lf 1130537656821645332) (lf 14027399365) (lf 14027399365)) (lf 15906676909)) (node (node (lf 13758472331) (lf 963864884029186092) (lf 13758472331) (lf 13758472331)) (node (lf 131404458746023) (lf 7379517379178834346028) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712333) (lf 1130537660042870852) (lf 1712333) (lf 1712333)) (lf 7986913337)) (node (node (lf 1482901) (lf 756691609017630744) (lf 1482901) (lf 1482901)) (node (lf 9076653869361651925142) (lf 9297978767246163886132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 675621310113693716) (lf 761931) (lf 761931)) (lf 3522841)) (node (node (lf 119309428007061) (lf 7896107267041817853976) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564735) (lf 8265105225299742343240) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 9076897052742051069988) (lf 1876069) (lf 1876069)) (lf 3359055))) (node (node (node (lf 2617368583) (lf 963853888912908312) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160357) (lf 963864889532268588) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668971721) (lf 137999849668640) (lf 128107668971721) (lf 128107668971721)) (lf 16040960233)) (node (node (lf 9961593105863866925062) (lf 864790088998453300) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12282405043) (lf 918828887218683948) (lf 12282405043) (lf 12282405043)) (node (lf 14161584277) (lf 140754334449752) (lf 14161584277) (lf 14161584277)) (lf 1711436585663037532)) (node (node (lf 87421443301511) (lf 900812294651969560) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974313) (lf 963869282075787316) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826911) (lf 936838887815544864) (lf 1826911) (lf 1826911)) (lf 3326245)) (node (node (lf 1302559) (lf 900812295054622750) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 137997836353544) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 1153055657374416952) (lf 15906676933) (lf 15906676933)) (lf 3490139))) (node (node (node (lf 1188989884648439812) (lf 918821190502998046) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8633859947400709554314) (lf 1008906383364194358) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939107644646129676) (lf 1130531060825522212) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16577896691)) (node (node (lf 114358739894408) (lf 1008906378532012067) (lf 114358739894408) (lf 114358739894408)) (node (lf 93091568025198314593222676) (lf 7084369475098456277038) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564384979) (lf 140754334679156) (lf 14564384979) (lf 14564384979)) (lf 141304224555201)) (node (node (lf 7896026205551489900678) (lf 6641611576436974796824) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516123) (lf 9298059833138968330294) (lf 516123) (lf 516123)) (node (lf 53332555800657) (lf 1107993268392067104) (lf 53332555800657) (lf 53332555800657)) (lf 3391797)) (node (node (lf 1297089473536073752) (lf 7084333437505344225310) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 680003) (lf 1130494775330652172) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 9076870070726705397868) (lf 15638257831) (lf 15638257831)) (lf 3211625))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 8264925058224903012382) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 1130531059214909452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577781927)) (node (node (lf 11342520455) (lf 1134993975838007326) (lf 11342520455) (lf 11342520455)) (node (lf 3020201997) (lf 109962437705800) (lf 3020201997) (lf 3020201997)) (node (lf 112713566560397) (lf 140754334023716) (lf 112713566560397) (lf 112713566560397)) (lf 7852679221)) (node (node (lf 1204243) (lf 900825483422752832) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 8264961095818015064110) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650899) (lf 7969660047360073564168) (lf 16577650899) (lf 16577650899)) (lf 3195139)) (node (node (lf 31337759301653) (lf 783709903281045528) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548467) (lf 963870381587415094) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600452128) (lf 1107999865461932064) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3408183))) (node (node (node (lf 729663413244969092) (lf 3441021) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8412490009117514285188) (lf 7379562407478526738462) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852101) (lf 140754333843470) (lf 48933703852101) (lf 48933703852101)) (lf 68726792478765)) (node (node (lf 9597722763) (lf 810742501865848876) (lf 9597722763) (lf 9597722763)) (node (lf 3154468903) (lf 8264925065921484406828) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412365) (lf 1130534360702631992) (lf 53331750412365) (lf 53331750412365)) (lf 7986667575)) (node (node (lf 12147925139) (lf 1135019267223158860) (lf 12147925139) (lf 12147925139)) (node (lf 93696104703966975552176150) (lf 9298077843139431333934) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384969) (lf 1107962482066194444) (lf 14564384969) (lf 14564384969)) (lf 3244301)) (node (node (lf 48932092846089) (lf 7896026202248525037592) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107757) (lf 1008911876090347584) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 9002839860469435924516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 783715955561054232) (lf 10000375941) (lf 10000375941)) (node (lf 127005338427527) (lf 1008893184392675358) (lf 127005338427527) (lf 127005338427527)) (node (lf 15638077641) (lf 1130504671606538262) (lf 15638077641) (lf 15638077641)) (lf 9298226494919463764140)) (node (node (lf 1679501) (lf 819750800632234030) (lf 1679501) (lf 1679501)) (node (lf 1071961176664260750) (lf 9297978762848117375020) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 1130531063778312272) (lf 1728595) (lf 1728595)) (lf 7852597305)) (node (node (lf 47830836387863) (lf 7084261376612771282968) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 8265006135112823734324) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765570287955020955674) (lf 7674584206371291693076) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3490079)) (node (node (lf 7969822186296669536392) (lf 8265060162915189489688) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228309039) (lf 8265105227498765598796) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 9076861025044543668262) (lf 7852630117) (lf 7852630117)) (lf 3277139))) (node (node (node (lf 1122439) (lf 92369916772382) (lf 1122439) (lf 1122439)) (node (lf 1044928033423917192) (lf 918829992770109486) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758980235) (lf 138004279394336) (lf 13758980235) (lf 13758980235)) (lf 17248936145)) (node (node (lf 10671480967) (lf 963869287243235380) (lf 10671480967) (lf 10671480967)) (node (lf 16308920467) (lf 1008900880974069804) (lf 16308920467) (lf 16308920467)) (node (lf 134154915823812) (lf 140754334580840) (lf 134154915823812) (lf 134154915823812)) (lf 141304224719085)) (node (node (lf 118209782161559) (lf 1134999475275661336) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703145) (lf 9298167918430513791028) (lf 106115288703145) (lf 106115288703145)) (node (lf 6376054863) (lf 1071947978161569824) (lf 6376054863) (lf 6376054863)) (lf 3309863)) (node (node (lf 86441664369572064459407374) (lf 6641602572536254922782) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362543137) (lf 1130517864806744072) (lf 4362543137) (lf 4362543137)) (node (lf 9003074085041038983332) (lf 8707836088069808390212) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440993)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 29140078338053) (lf 7379508364282998194206) (lf 29140078338053) (lf 29140078338053)) (node (lf 13490495621) (lf 1130538755796418572) (lf 13490495621) (lf 13490495621)) (lf 1621353597059760200)) (node (node (lf 11342520453) (lf 100066833752118) (lf 11342520453) (lf 11342520453)) (node (lf 90673421238057828838834188) (lf 1008918477992099916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886822541) (lf 1130522264866586662) (lf 130305886822541) (lf 130305886822541)) (lf 139104664576181)) (node (node (lf 12013707411) (lf 1008911876090257472) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 864786791201767470) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 972852292208558088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326211)) (node (node (lf 31337759301641) (lf 6715425574329711493144) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564843) (lf 9298122883533751631926) (lf 1564843) (lf 1564843)) (node (lf 123709958062288) (lf 1108004263508508704) (lf 123709958062288) (lf 123709958062288)) (lf 3391803))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 8265006123018195828766) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166948361) (lf 1130494775867523092) (lf 48933166948361) (lf 48933166948361)) (lf 13429788191944845590572)) (node (node (lf 1155085) (lf 900814494413422636) (lf 1155085) (lf 1155085)) (node (lf 7449468943) (lf 7379508371979579588652) (lf 7449468943) (lf 7449468943)) (node (lf 1513262256791076936) (lf 140754334187576) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 135805928259766)) (node (node (lf 12147957909) (lf 138549404860494) (lf 12147957909) (lf 12147957909)) (node (lf 101717107859607) (lf 9298122879135705120814) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441666201) (lf 9076861010750892507148) (lf 119311441666201) (lf 119311441666201)) (lf 3195157)) (node (node (lf 101715094462613) (lf 7527136356769936703512) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980123837) (lf 9298167925027583557696) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 8560226089090658467876) (lf 1925351) (lf 1925351)) (lf 3293509))) (node (node (node (lf 13221666949) (lf 819744752580083736) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335525) (lf 9298167906335885885470) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638012041) (lf 1130531059885998102) (lf 15638012041) (lf 15638012041)) (lf 7449927759)) (node (node (lf 13758734477) (lf 963865983540813870) (lf 13758734477) (lf 13758734477)) (node (lf 20401471532) (lf 7896071249239915102252) (lf 20401471532) (lf 20401471532)) (node (lf 1728659) (lf 1130538760359821392) (lf 1728659) (lf 1728659)) (lf 1693418338862694456)) (node (node (lf 84022336846697872777953286) (lf 7895918115857467949080) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362543159) (lf 7896107282434980642868) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 972859988789952534) (lf 1728715) (lf 1728715)) (lf 3244321)) (node (node (lf 221203) (lf 1134990677303214104) (lf 221203) (lf 221203)) (node (lf 516143) (lf 1135024762163740750) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 1153055656166457382) (lf 7852564517) (lf 7852564517)) (lf 3408215))) (node (node (node (lf 11208417415) (lf 810737553727979550) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 864790095776448564) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 138005219033120) (lf 44535388872717) (lf 44535388872717)) (lf 17248886993)) (node (node (lf 96217938911367) (lf 1135006073083625524) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 7084360467899201519662) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 1130538762238869612) (lf 1761367) (lf 1761367)) (lf 210014640652382)) (node (node (lf 100615985488007) (lf 7084324427007554584600) (lf 100615985488007) (lf 100615985488007)) (node (lf 864792845495992488) (lf 7896071254737473241142) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6375989279) (lf 972878680487821344) (lf 6375989279) (lf 6375989279)) (lf 3457327)) (node (node (lf 122058542669966) (lf 7527046288075924013086) (lf 122058542669966) (lf 122058542669966)) (node (lf 1153027620231151800) (lf 1130534357481406472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 8560262142076933308496) (lf 7047274535) (lf 7047274535)) (lf 3539297)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 9297969747952281223198) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430052487) (lf 1130504671069667342) (lf 14430052487) (lf 14430052487)) (lf 15638012073)) (node (node (lf 11342651529) (lf 117659019796566) (lf 11342651529) (lf 11342651529)) (node (lf 130303739076749) (lf 1135024765116842070) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027648652) (lf 1130537658029604902) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1135041812513980596)) (node (node (lf 945853788350218387) (lf 963880277192015939) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 65424767508519) (lf 7527172397661583638574) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 7674728314962298044424) (lf 53332287348761) (lf 53332287348761)) (lf 3482023)) (node (node (lf 31338296188949) (lf 810731501045317656) (lf 31338296188949) (lf 31338296188949)) (node (lf 2056363) (lf 7896107289032050409536) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 1108015258624950304) (lf 843877) (lf 843877)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 7896107270340352737310) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 1130531059751780372) (lf 57729796874249) (lf 57729796874249)) (lf 15906726061)) (node (node (lf 1155211) (lf 94568939372588) (lf 1155211) (lf 1155211)) (node (lf 96218744414351) (lf 8264952087519248678956) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 1130531062973005892) (lf 14027432137) (lf 14027432137)) (lf 1112522164304265398)) (node (node (lf 12147957909) (lf 1135024762163740739) (lf 12147957909) (lf 12147957909)) (node (lf 135801968320663) (lf 7527091336166825705524) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905540248) (lf 9076861011850404134926) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3277079)) (node (node (lf 119309428007063) (lf 9298023787849274884120) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548461) (lf 963880277192065096) (lf 1548461) (lf 1548461)) (node (lf 1925283) (lf 9076734923155465437220) (lf 1925283) (lf 1925283)) (lf 3391821))) (node (node (node (lf 1543577607) (lf 918817891968114712) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160359) (lf 864785697729937452) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 1130538756467507222) (lf 128107668906181) (lf 128107668906181)) (lf 16040943791)) (node (node (lf 25840603750407) (lf 1135002774548742190) (lf 25840603750407) (lf 25840603750407)) (node (lf 3691421747) (lf 7896107278036934131756) (lf 3691421747) (lf 3691421747)) (node (lf 14564352197) (lf 1130534362850115672) (lf 14564352197) (lf 14564352197)) (lf 2056435)) (node (node (lf 87421443301523) (lf 783718704340123672) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 7896125296833490157620) (lf 3825639449) (lf 3825639449)) (node (lf 6510321741) (lf 9076861016248450646038) (lf 6510321741) (lf 6510321741)) (lf 3227941)) (node (node (lf 1540244) (lf 774711505488019486) (lf 1540244) (lf 1540244)) (node (lf 12953575583) (lf 1130481580922486792) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 9003074058645175894072) (lf 15638241477) (lf 15638241477)) (lf 3359067))) (node (node (node (lf 40133852209157) (lf 900809546275553310) (lf 40133852209157) (lf 40133852209157)) (node (lf 15772000427) (lf 900819992307105846) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 1130511269615927332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140753462165712)) (node (node (lf 14026924169) (lf 100066497511478) (lf 14026924169) (lf 14026924169)) (node (lf 93089501971846011145191444) (lf 7896017207143898185774) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 1130538762373087342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1720439936224313406)) (node (node (lf 6715326495144419672198) (lf 7895981166252251250712) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864792845361676440) (lf 900819986267308086) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14967038111) (lf 140749836845088) (lf 14967038111) (lf 14967038111)) (lf 3309873)) (node (node (lf 53330676293657) (lf 9297933719155262193694) (lf 53330676293657) (lf 53330676293657)) (node (lf 140750441906360) (lf 1130484879725854732) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040927463) (lf 9076861052532334362712) (lf 16040927463) (lf 16040927463)) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 99517145063557) (lf 819741998834958366) (lf 99517145063557) (lf 99517145063557)) (node (lf 15436677254) (lf 1130531059349127182) (lf 15436677254) (lf 15436677254)) (lf 15906726091)) (node (node (lf 7379454317793297612932) (lf 138549740724348) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062952877763674252) (lf 7084333445201925619756) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465358) (lf 1130517868027969592) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 974935)) (node (node (lf 10182836929063844724740) (lf 112155421147171) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65424633159703) (lf 9298059828740921819182) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287234073) (lf 8560226073697495678984) (lf 53332287234073) (lf 53332287234073)) (lf 3227913)) (node (node (lf 48932092846101) (lf 7084369463003828371480) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575917) (lf 7896125303430559924288) (lf 4362575917) (lf 4362575917)) (node (lf 827427) (lf 140753998102560) (lf 827427) (lf 827427)) (lf 3473729))) (node (node (node (lf 9463472261) (lf 711652308504789016) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707719) (lf 7896125284738862252062) (lf 100616656707719) (lf 100616656707719)) (node (lf 14564270277) (lf 140754333892628) (lf 14564270277) (lf 14564270277)) (lf 16980484301)) (node (node (lf 1155205) (lf 1008900885470511148) (lf 1155205) (lf 1155205)) (node (lf 131403384938639) (lf 7527091331768779194412) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206729) (lf 1130538759554515012) (lf 15101206729) (lf 15101206729)) (lf 7986815065)) (node (node (lf 1237015) (lf 6346391613663047041048) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 7379562419573154644020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 7969669061156398088212) (lf 778315) (lf 778315)) (lf 3359007)) (node (node (lf 119309428007049) (lf 8265042148516679974936) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592311) (lf 9298122893429356281928) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 1153055656032239652) (lf 7315726437) (lf 7315726437)) (lf 3457359))) (node (node (node (lf 2617434119) (lf 1008895936929988632) (lf 2617434119) (lf 2617434119)) (node (lf 128104447385737) (lf 1008900885806055468) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013001) (lf 138001057775648) (lf 119311039013001) (lf 119311039013001)) (lf 17248936173)) (node (node (lf 9961593105864873598986) (lf 900818886352986164) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12148170899) (lf 7896125292435443646508) (lf 12148170899) (lf 12148170899)) (node (lf 16443449541) (lf 1130533264412213352) (lf 16443449541) (lf 16443449541)) (lf 1711436585663037500)) (node (node (lf 100615985504407) (lf 918826693161484312) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974297) (lf 1008905279020580916) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510338135) (lf 972867685371379744) (lf 6510338135) (lf 6510338135)) (lf 3162407)) (node (node (lf 18144022421519) (lf 92369580572702) (lf 18144022421519) (lf 18144022421519)) (node (lf 1581121) (lf 1130493675550572552) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1153056756886061112) (lf 15906676901) (lf 15906676901)) (lf 3539291))) (node (node (node (lf 9740205143286557491204) (lf 86866653634590) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1417261) (lf 900825489865244736) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 1130533259848810532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577880275)) (node (node (lf 114358739894408) (lf 1008906383028650038) (lf 114358739894408) (lf 114358739894408)) (node (lf 103916265447589) (lf 7379517380278345973806) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967054551) (lf 140754334695542) (lf 14967054551) (lf 14967054551)) (lf 17248821441)) (node (node (lf 7896026205551422750854) (lf 6715398552731947221016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 918834384776822838) (lf 417835) (lf 417835)) (node (lf 53332555735073) (lf 140750642249760) (lf 53332555735073) (lf 53332555735073)) (lf 3424565)) (node (node (lf 303139) (lf 7379481342685233922078) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1130504670935449612) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 9076897092324469669996) (lf 16577847527) (lf 16577847527)) (lf 3228009))))) (node (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 9297942726354516951070) (lf 1400995) (lf 1400995)) (node (lf 11953940559313576148996) (lf 1130533258238197772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1892519)) (node (node (lf 13490004103) (lf 94569275613228) (lf 13490004103) (lf 13490004103)) (node (lf 7315234853) (lf 963880282695057480) (lf 7315234853) (lf 7315234853)) (node (lf 130305886871693) (lf 1130504672680280102) (lf 130305886871693) (lf 130305886871693)) (lf 8389566517)) (node (node (lf 1543675923) (lf 918839882200670272) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 9297978763947629002798) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577716439) (lf 675614713043927048) (lf 16577716439) (lf 16577716439)) (lf 3219847)) (node (node (lf 48929945346069) (lf 7895990173451506008088) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548459) (lf 1008906378532208694) (lf 1548459) (lf 1548459)) (node (lf 12986944728738332016672) (lf 140751447654432) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3424567))) (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 7527136360068471586846) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 1130485979774369812) (lf 57729796874309) (lf 57729796874309)) (lf 59930564993069)) (node (node (lf 13624254603) (lf 819749701120606252) (lf 13624254603) (lf 13624254603)) (node (lf 3154468879) (lf 9297942734051098345516) (lf 3154468879) (lf 3154468879)) (node (lf 53331750412361) (lf 1130537659237564472) (lf 53331750412361) (lf 53331750412361)) (lf 135805995245751)) (node (node (lf 1220755) (lf 1135019264605519939) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407757334) (lf 1008901980485697582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384921) (lf 6789140486433576091660) (lf 14564384921) (lf 14564384921)) (lf 3293453)) (node (node (lf 84628054252200188107210772) (lf 8264961083723387158552) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953559221) (lf 1135012667535769664) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 1153022670682914852) (lf 1892581) (lf 1892581)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 783709902542848024) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 1134993975838097438) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399305) (lf 1130511268676403222) (lf 14027399305) (lf 14027399305)) (lf 1957999)) (node (node (lf 13758734477) (lf 864786790262095907) (lf 13758734477) (lf 13758734477)) (node (lf 1071961176664227982) (lf 7379562415175108132908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512451469747699730) (lf 1130533262801600592) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 7852466233)) (node (node (lf 47832447000599) (lf 7379409281792660979736) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 9298023803242437673012) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827027) (lf 7969822183543728963604) (lf 1827027) (lf 1827027)) (lf 3522847)) (node (node (lf 972878684850667656) (lf 9298077831044803428376) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309023) (lf 9298122895628379537484) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 9076870032243798425638) (lf 7315693637) (lf 7315693637)) (lf 3293523))) (node (node (node (lf 10134610055) (lf 774708756708950046) (lf 10134610055) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 1008901985317683246) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128656552321162) (lf 138004547862560) (lf 128656552321162) (lf 128656552321162)) (lf 17248919785)) (node (node (lf 11745222791) (lf 963869282075697204) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 1135001672419491884) (lf 1482805) (lf 1482805)) (node (lf 118761350267028) (lf 1130534364192292972) (lf 118761350267028) (lf 118761350267028)) (lf 1153060609606975676)) (node (node (lf 100615985488019) (lf 6420241640352802766872) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703129) (lf 7379562420672666271798) (lf 106115288703129) (lf 106115288703129)) (node (lf 778327) (lf 1107976775717404704) (lf 778327) (lf 778327)) (lf 3326247)) (node (node (lf 104464276177038) (lf 6715389548831227346974) (lf 104464276177038) (lf 104464276177038)) (node (lf 11806208975238779568160) (lf 1130522262853320712) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 1153040265016705092) (lf 1892455) (lf 1892455)) (lf 3473761)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 7527082316872943042590) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571875973) (lf 140754333827084) (lf 125907571875973) (lf 125907571875973)) (lf 15638257865)) (node (node (lf 13490004101) (lf 105564391891008) (lf 13490004101) (lf 13490004101)) (node (lf 130303739125925) (lf 1135019267558703180) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027697860) (lf 1130531060959739942) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16980549861)) (node (node (lf 14161191059) (lf 1135012667535679552) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 7896071250339426730030) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1107960283042938888) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 48929945346057) (lf 7084360455804573614104) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056383) (lf 9298167919530025418806) (lf 2056383) (lf 2056383)) (node (lf 140752589668568) (lf 140751984590880) (lf 140752589668568) (lf 140752589668568)) (lf 3440955))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912193109418018) (lf 9298023791147809767454) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259970569) (lf 1130504671472320532) (lf 57729259970569) (lf 57729259970569)) (lf 13429720636300764741676)) (node (node (lf 42334217674763) (lf 900814488306475052) (lf 42334217674763) (lf 42334217674763)) (node (lf 61026049810471) (lf 7527082324569524437036) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513262256791060552) (lf 1130517868833275972) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 135805928128694)) (node (node (lf 1253525) (lf 138546787237955) (lf 1253525) (lf 1253525)) (node (lf 135802102669479) (lf 9298167915131978907694) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 1107963581577822222) (lf 15101272265) (lf 15101272265)) (lf 3277077)) (node (node (lf 119307280507029) (lf 864774696573861912) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058221) (lf 7896125307828606435400) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 8707800041680603316260) (lf 1990887) (lf 1990887)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 864774695835664408) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 783720904437121068) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311039013061) (lf 1130533258909286422) (lf 119311039013061) (lf 119311039013061)) (lf 7449927727)) (node (node (lf 1171471) (lf 1008901980485435427) (lf 1171471) (lf 1171471)) (node (lf 20401618990) (lf 8265006130714777223212) (lf 20401618990) (lf 20401618990)) (node (lf 16309215443) (lf 140754334384208) (lf 16309215443) (lf 16309215443)) (lf 1693418338057388088)) (node (node (lf 84023517438318590189256710) (lf 8264852997332330070040) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825655833) (lf 8265042163909842763828) (lf 3825655833) (lf 3825655833)) (node (lf 2056403) (lf 1107967979624333334) (lf 2056403) (lf 2056403)) (lf 3293473)) (node (node (lf 12684796045) (lf 8265105198911463276568) (lf 12684796045) (lf 12684796045)) (node (lf 516127) (lf 1135030259721961550) (lf 516127) (lf 516127)) (node (lf 6778560549) (lf 1153035866164822072) (lf 6778560549) (lf 6778560549)) (lf 3424599))) (node (node (node (lf 1237127) (lf 810734798842003486) (lf 1237127) (lf 1237127)) (node (lf 3154485291) (lf 900818892795478068) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 17181925408) (lf 59928820162573) (lf 59928820162573)) (lf 1153052362330144976)) (node (node (lf 783713206178758790) (lf 1135006070465912884) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 7379508373079091216430) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 140754334613612) (lf 65426915254295) (lf 65426915254295)) (lf 210014640652350)) (node (node (lf 118208171532423) (lf 7379472332187444281368) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845495992472) (lf 8265006136212335362102) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778271) (lf 1062950674377408544) (lf 778271) (lf 778271)) (lf 3178801)) (node (node (lf 35736342749209) (lf 774706002561171486) (lf 35736342749209) (lf 35736342749209)) (node (lf 1153027620231151800) (lf 1130537656016338952) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 9076770976141740277840) (lf 7986864231) (lf 7986864231)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 10773348927598900822020) (lf 7084369466302363254814) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503908999) (lf 1130511268139532302) (lf 15503908999) (lf 15503908999)) (lf 1049465172316979368)) (node (node (lf 13490135177) (lf 117659019165763) (lf 13490135177) (lf 13490135177)) (node (lf 846771849111306380) (lf 1135030262674980960) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806735) (lf 1130538757541249062) (lf 61028331806735) (lf 61028331806735)) (lf 2023543)) (node (node (lf 1220629) (lf 1008916278633300040) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 900815588220796974) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401673) (lf 7969876220142187741192) (lf 5973401673) (lf 5973401673)) (lf 3547567)) (node (node (lf 48930482233365) (lf 7896017195049270280216) (lf 48930482233365) (lf 48930482233365)) (node (lf 1126004373065187498) (lf 8265042170506912530496) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 876645) (lf 1108016358136594464) (lf 876645) (lf 876645)) (lf 3375425))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 100617059377319) (lf 8265042151815214858270) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745161) (lf 1130533258775068692) (lf 57730333745161) (lf 57730333745161)) (lf 16980484325)) (node (node (lf 11610988683) (lf 94563235029036) (lf 11610988683) (lf 11610988683)) (node (lf 131403384971431) (lf 9297969755648862617644) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206733) (lf 1130533261996294212) (lf 15101206733) (lf 15101206733)) (lf 7986913385)) (node (node (lf 12147925125) (lf 1135030262339436640) (lf 12147925125) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 819754093462863924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 9076870019049658892302) (lf 778333) (lf 778333)) (lf 3424537)) (node (node (lf 101715094446217) (lf 7527172385566955733016) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091053) (lf 1008916274136858696) (lf 16980091053) (lf 16980091053)) (node (lf 1990819) (lf 1153035864822644772) (lf 1990819) (lf 1990819)) (lf 3457357))) (node (node (node (lf 2617319431) (lf 89620398850072) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 900814494748966956) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 140754333909014) (lf 119310502109321) (lf 119310502109321)) (lf 16040911023)) (node (node (lf 43433863667727) (lf 1135002771931029550) (lf 43433863667727) (lf 43433863667727)) (node (lf 3557187603) (lf 8265042159511796252716) (lf 3557187603) (lf 3557187603)) (node (lf 14564352149) (lf 1130537661385048152) (lf 14564352149) (lf 14564352149)) (lf 2056427)) (node (node (lf 100615582834835) (lf 810740302104395800) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543129) (lf 8265060178308352278580) (lf 4362543129) (lf 4362543129)) (node (lf 8389402717) (lf 1153056754604359702) (lf 8389402717) (lf 8389402717)) (lf 3260709)) (node (node (lf 1540236) (lf 783718704742776862) (lf 1540236) (lf 1540236)) (node (lf 12819292335) (lf 1130484879457419272) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 9076861034940148318264) (lf 15638241445) (lf 15638241445)) (lf 3391835))) (node (node (node (lf 1188963496369373188) (lf 900806791725080606) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745452171) (lf 100066833055798) (lf 11745452171) (lf 11745452171)) (node (lf 100344827885064449117683724) (lf 1130517866685792292) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 140753327947984)) (node (node (lf 14026907785) (lf 963870386754863158) (lf 14026907785) (lf 14026907785)) (node (lf 93091568025198314593337380) (lf 8264952088618760306734) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856315822102) (lf 140754334629998) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 17249050849)) (node (node (lf 7896026205551489900690) (lf 8264916047727113371672) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499739) (lf 7896107283534492270646) (lf 499739) (lf 499739)) (node (lf 123160269340830) (lf 936856480001851424) (lf 123160269340830) (lf 123160269340830)) (lf 3195187)) (node (node (lf 1297089473536073758) (lf 6641611579735509680158) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 565315) (lf 137998104789004) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 9076870059731589120088) (lf 16577798375) (lf 16577798375)) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 125906229469349) (lf 7896026205547059920926) (lf 125906229469349) (lf 125906229469349)) (node (lf 126458200129670) (lf 1130533258372415502) (lf 126458200129670) (lf 126458200129670)) (lf 16040943819)) (node (node (lf 1138699) (lf 138549740404803) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 7527055302971760164908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879339945998) (lf 1130522266074546232) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 974903)) (node (node (lf 10268876947) (lf 112155421147203) (lf 10268876947) (lf 10268876947)) (node (lf 93694038668630720082395158) (lf 918829986730311726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288921) (lf 8560262102494514708488) (lf 6510288921) (lf 6510288921)) (lf 3293449)) (node (node (lf 31338296188937) (lf 7379517368183718068248) (lf 31338296188937) (lf 31338296188937)) (node (lf 8389140541) (lf 8265060184905422045248) (lf 8389140541) (lf 8389140541)) (node (lf 876647) (lf 7674593222366639472676) (lf 876647) (lf 876647)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 92369916723224) (lf 10000343173) (lf 10000343173)) (node (lf 127004935774343) (lf 8265060166213724373022) (lf 127004935774343) (lf 127004935774343)) (node (lf 15638012101) (lf 137998775877654) (lf 15638012101) (lf 15638012101)) (lf 16980484269)) (node (node (lf 11610988677) (lf 1008900880973979692) (lf 11610988677) (lf 11610988677)) (node (lf 855780147877691534) (lf 819749695416352812) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206729) (lf 140750642249755) (lf 15101206729) (lf 15101206729)) (lf 7986815033)) (node (node (lf 17044108140563) (lf 6420178589958019465240) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651826838) (lf 7527136372163099492404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778267) (lf 828743699054985236) (lf 778267) (lf 778267)) (lf 3408159)) (node (node (lf 828746454143238280) (lf 9298059816646293913624) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592303) (lf 9298167929425630068808) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 7969822193439333613606) (lf 7852597349) (lf 7852597349)) (lf 3178833))) (node (node (node (lf 9597689991) (lf 1008889885857701912) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 810743601713020974) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443753096) (lf 138001863180320) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040960209)) (node (node (lf 9961593105864873598982) (lf 918833290969448500) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16308936883) (lf 8265060173910305767468) (lf 16308936883) (lf 16308936883)) (node (lf 14564237461) (lf 1130534363923857512) (lf 14564237461) (lf 14564237461)) (lf 1711436585662906428)) (node (node (lf 118208171548823) (lf 92369177919512) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719529) (lf 1135006070466002996) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338127) (lf 1107975676205760544) (lf 6510338127) (lf 6510338127)) (lf 3211559)) (node (node (lf 34636696838159) (lf 1008898686111711262) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362592313) (lf 1130494775062216712) (lf 4362592313) (lf 4362592313)) (node (lf 16443547845) (lf 7969930296323065118788) (lf 16443547845) (lf 16443547845)) (lf 3318163))) (node (node (node (lf 1188989885655097350) (lf 963857187447791646) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 3020251173) (lf 1008911880922333248) (lf 3020251173) (lf 3020251173)) (node (lf 114912724082885) (lf 1130534359360454692) (lf 114912724082885) (lf 114912724082885)) (lf 9224480056519836713138)) (node (node (lf 13959807116) (lf 1008906378532118582) (lf 13959807116) (lf 13959807116)) (node (lf 101716973625493) (lf 7527091332868290822190) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577667287) (lf 5534689829625983565832) (lf 16577667287) (lf 16577667287)) (lf 141304157438144)) (node (node (lf 1253401) (lf 7084333434206809341976) (lf 1253401) (lf 1253401)) (node (lf 417819) (lf 7896125297933001785398) (lf 417819) (lf 417819)) (node (lf 53332287299617) (lf 972891874627551264) (lf 53332287299617) (lf 53332287299617)) (lf 3473717)) (node (node (lf 319523) (lf 7527055295275178770462) (lf 319523) (lf 319523)) (node (lf 55530505150469) (lf 1130511268005314572) (lf 55530505150469) (lf 55530505150469)) (node (lf 1958119) (lf 1153056760375722092) (lf 1958119) (lf 1958119)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p32939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d0e08381509e83011470d4f1b8bf2112478d4ea1899a154a74ec48d082114162828552849717dc2248e9c801b36b4006824b1d413b762708d449d4336bc2e38e931b51092610282489d2f17e421f87a78baa185a313c1931ab500366d6824b001902062f98edc80ff01fc0008080880b0cbc12441ad835a3a5a125c6671b6d00366d68f431b5600346cf805704961c6c40e87a71d0610fc6d4800f87ee003a125c5f918ee01fc03d818f004e00bc7938d511b5210fc2ea8411083e132424285090aa5003e0178406801b36bc7a18dab0bf208141258da11d4209546a88249048e01540c7830f065e0a8c03f8db50e361c7c38c84ef103a1f7c40d87f10f4e1dd43988151001e003400182550bf21ae46d98db71e4210fc3308da9059a36c420286270bde3d02125cf451e8636ac0d285f9083a10fc6d4802f01021c7c3ef877504953d2613c83969d9b3b343d34f47805e3cca7a2c30f1e8636ac0d286c11b6a0cd46a8805500fe1c6c38c881d10361e9c39885f9084213b40a88003001e17e420e8407087e36a27a1c5f9089210727a0c6990b493cfe2fd8ea084973cfc2fd820504960a8c1674f3f87ca356a79dc02f00563cea79ec07f00f6060c0178f3b9a8a137c6d44ed383fe06341898ed300fd3ce63308db69e6f0aa41184f35855608c2799c3f70b96101a798c0711cf13cbe264850c9e5b014c6984f2b8312356a794c31d1e3d3c9e01680291a513c963ef871e836706cc030809c867f180c032841e867b0cf41c5833e9e4701640ee814e9e43174c30b4eb783fa3ada78fc1ff1e2d3c760ff82a9046203643b0872b90221caa78dc501083d3c660ff82311da201f278bc5ed00ba08ca78ac1ff020e0614189823302a21d8c40687349e2701ac20e4f118ae2163272fc0711cbd3c3e0af85750a193c3609784e89e1713fc20c4f099a7e2d1c1d28aaa9a7f0e7c1cd839d156d05ee0bb8d3f033635b20bbc199034a350200dc17b003605da783c52f0b193c1637b85908ed7203c3b54f038bc608a2780c67b0d293bfe33d85df0d293bf61c18efb8ae607b277cc3d907b6092a77bc94512820d144a14ef587ae0cda779c79510013bc633d8e489ddf04ec1854eed814a0092359c6d30dfd1abe35785af0d65044e08985529dd7049c0ea4ee990721e4e1c087a30f253b9e19188330f0f205c3c344d389a6049c2744ee589c60752771c5730b193b86265867e9dbf081c13980249dbb0c541194edb87a60faa76cc01d0b710056208801508cd3b5e10286010b713b560ff8189063a01dc769c2331da31fbc38c4ecf80f61d4e3a98ecd903a1c6a3b9c8110ee53b2e30682311d931fbc3fc4ec790361dba762c6b7199930ee65382ed187519f62dc86d50cfa154a410c34f06ae2d9a388c8210e221f8c2c14815904a1b34389c71310293b0e1cf86dc9d830fdc2024ebf862a29d210ac1fd04293af61d186dc9d770fdc2e0842708093ae639287549d6f0bb42e18037042d3ad634986e69d6711842aa84749c430f647104eb188161242757c1cb078e050c0f04ead83960f2c06b81e29d571a3c34585b88a770e9431486e088fb1fa43f5879e88ef11dc29d847c9d5313d4383c7cf0e810fd610180410bc20c0412c822687e70fd41c183f28e0b004438387048c3f187c2334e6b80de39aa753c5851d4b1bcc751c82d0fc11cde40b87369cd7142c7354ea1840a0cb412a82489d3f170c10a4e9d89fe107a358c6030cf60cc43584dc185c60e5a6dfcdbf0d7a370274dc6c90d7e370a74cc2db06713a5e08581789d2b080c02780249d2710fc7414e9184e20a5a747c81d0e59202640d88089d1b30842a94e8b8bc6013c20847ad8fbe1eb2744c81d0ea53a1e280844308353a162228e838bf21072740c5010886107a73fc10d072d1d6e27f86b08e1f1c3c3ad4e718bfe181c160473d9ce21cf273ec647058939ee24d87438e2a1d0a70fc7e10b091ef670f87bc9cf3181c20e4e77840a092a73ac10b02e912c6258858c9ce70ed47034e71905e1f82737c139024e0092099c12302660092736c271058939ae30184209cd3181c2104e67840a181c1254e6587560fc2731c4b109211c964088724900b0eb41f847bb905e1eea3d5c7ab0e5f203439747819022201238bc7170f011ba636986e89cc320743d34e5f8c0e09223e5c82f0f951c5638a87bc8ed3208c3b44e5d9c321f8a3e8c7eb0fa11f3e38987ce9cb70eac0eb4e598f5a1f7c3ac4e578f4e20743fd4e558772075a729c3c3079a2c22728c68707461b7a727c3ab07d5393613882c09c9704ec0ea4e498bfa1ab2723c6f11c8b20b440f4e4387520faa720c3671c1d38fe1a08391059138f61038209072d38de71b83e69c7709c414e4e3982ca070271bce0d0de538d61de8e229c6738ac1f34e3184320ebc14b4113822607aa3bdc8230ef538be037841c9c5b0b6c13883af072d38ae70c87989c530d5c1a989909c4f251c5068e25876204b40ea4e2385aa0c8a710c15d03d51fbe40d875c8f431c5c3d047038e061fbc2d24e1f901e20d23b6c80f0ed938762b786f29c37042c0124e199046208270bc7971c2b20bc39e4e13906e1d163f58744905b20bc4164e1186ca383e1d383ea9c1b20b441787969c1703341da81d69c130ee4703c12f03a938160e58563078207822c4c463091d161e2c485370b0d) (ReplayFast.packedGroup 6 0x107219fc44b09fe0cfa74ec5db1d3938b61eb8e2c8f231fac3c8440580c6094c20247678f2a1d9a778c10b004a0314765c46509253b2619483969d4f07fc1558eca9cd33b243064e5f8086115c0d94db18d9236aa6d7c5611d4d0dce1978372880b08142024d118c063c2a400c2e70239101e1fb85c1080d1c7e0378e688a0f0fdc203423383fe08ca19ac1ff0bda3d12198cd11066a0cc440085070e3e3544001850b1e551c7e0018e5f1b3e3cb421b818f00fe000c2f681ff0e3e1f7c3b28f1f04623ca418782ab1b6a36c43618ef11b65141e40083350006182428382648ebb3cac001450780063cac28386070e63000c3618f691b65141e79a80028663000c6888335086e20046d78f2d0a0e35440378d311b3e1cc43ae881b0e3234a46a281ad06623caa698c2051f21141e7968003086e063c72f8d9f0e62141c3ae4731800617b469887310841397e00182051cbe3cd61978f2b8d7a36d26d7c0030c1209946adc0711cd134a6015819b00f9200600183350d923682398c6070bfe367c6d8862783fe3cd219acdab1a5234440018335085e36a4400862709da13fc2808db51aa23cac79684df1a8a00ac0838d5b000617ac76a80771b3e1c641028e5f10360c3c39881508c4f34440018335085e36a46d584df1a8a189c6888dab066a108c001842f1b52200426f8d45005634a47968d5b1b5e354479ec06f083536be03b871f0fbe1d94698841f0bce180c3038db51daa367a698c00300e201ac6cf8f8f1a6120066888003066a10bc6d48dab1eda368219acdab1a5234440018f8b1a8a00ac19a8da11e5a36bc27684ff0a0236d46a88183020e01f438f871910021f7c40d88910eca1cc479481511b3e0c3c72f4daf9a2236ac6948f8b1a8a0cd46d0802b0c4e36ba796c0571f2608146cf480190021c826d7cdab1a52344479e883f12b63e4c03e8f2d0e4236d4400c795100236ba796cf2d00f93cf66d58d291a22000c0da8d5100aa01fc38f87df0eca3cb46da8f291b3e04043038f869e5b180c7bb8d9f040a0cbc72f43359b56000c7c481991e7a354403f8f8d1b6a180c19a8f871e593e3635f8002866b180c7bb8d9f040a0cd472f4f3d80063cf40cc802b00aa01f43018f771b3e01c42104f8b9b5634a46888f8d1b423e2c2808d511e5606ec292895a9f1736ac7c68da1037634440018f8b1e563544037810b02f20cc46da8f9589c21adc6d94f77800617b438f87df0eca3e1c7bb4f8b9b563e346d081bb1a52344441f8f8b1f27015c02a8d9f1aa23e461968e5e9f1734446d58f8d1b4206ec694895b087a36a46db8daf1f153e3e2f68f369f1b36ac0018f8900061afc7c5cdb50c063e1c0804f8989fe3cf27c3c06b08413e162e08f798bd218327bbcf371a613db600186c509ba36ca202c60508093cf635f8db49e4f18143554d29800618241328d291aa201b43038ef38a021082694cd111e5634a26dbc02f0ffe1f7c38f807a9a53344402a80030c120994694842300e2181c21e8da9005e01f43908795100236bc6da84ff084136be001843d1b52170421185eb0c1936b63908ef30c1934a600186091e62099263bcef30e41141e40d871900fd0036766807c800736b42fc800d0846000c7bd8d108a0b06dc79e40039b5a17e40068423000636da241ced100ed000e0018f6d00ae36b42fc800d084631dc18e8db51ef236ac216818f1b5217547bb801300d6104469882a909061064242c5070a09120e24284831a523c9c6d7807705123e0638f82cd0fbe1dd279dc7670b4a1e543fb4f1b8bf238be211841c8fe301bc78d40039b5a17e400684231f0236d43f88dab000636de7178d5080073db40ff80570be608cc3b1880d0e6a1d7440d871909de063c0a8800300ed1fc67b681ff00ae3e046da85f304661d7440d87190ebe20743f88dad1e763e140378d5100ee060c6a284e109be36cc6d486790b960fdc6db4f859eda07fc02b8f811b6a17cc1198dad1e3635447958f3b0eba206c38c8f6d00ae01da7c0c00d084636b42fc8f6d00ae07fc7c18d511ef236ac7bb806b1a620aa4116875d0ec6206c40687190e6a3e027c1c06f0a16107a7c0c00d1eda015c6d685f90846063c03b800302a23dfe27684189ef336b42fc8f7900193db66d685f9001a108c7b68d9e9017194c2d2880b103a1fc278ac05d1e293df62fc8f7b80ca10727bcc4231e153dde00684231d0636b27b6c071083936de2d28db70cc2199c7b64803903a200a394c81b0e513dd614485c708e218ba7b9cec705993dc600f80ee9ea707fc7a941b983723cf601f809c829b00240a6478b905e1e2c1c04f39899a0452006cdad001a01ac69880651a2201bc6a880711b3e014479e8dab031e01fc38f87df0eca3cdc2f88f391b613cf622485f91e7a1c7c3ef87651e6e17cc7858db49edf07fc154807f1da208b27b6cdb10c3236ba79bc1ff1e6d3dae1ea81e69ed319ec356400d801a34446d68f678bf2113420e4f65840a397a7b1c1ab01393d8607180249ebf06046ad4f5d8aea3d6e1ea81ec9eb3027401f81d28e5b2074396811a9eaf0eac0e84f5587220afa7a9c231059e3b1e763875c9ea316a43554f4f87a20cdc1c283ea8f4f17ec12b84590f4d3d3601c8107080e05443d28f4b90361cc22cec59d0b2a3d1618982329d3b012474e408183fe0202317c6190c5d)) (q (ReplayFast.packedGroup 6 0x11040ee813d086201947c189d5892e3f3a393c13d1a6a1d2c1058df501ee114c696829b1b2a0a140c581dd016235243938095036e375c1f289d51ed62952393c93d12de07a47af857512ee14444ba40b181420a14019805903fa041c05887230e4e1c043ac859b0429053602c87291e96053406c474b9bd237d43a580831fc236546f48df51f2e1d2c04a809700763f8c1428d2d01ee37c47ed8e809f2f1d2c0db8f969fb7139c7cac5470b191d2e3a58d551bea3fb46f88fdb1f293fb63a58d551bd2082c6fa80f71a5a0a6c6ca82850316254c04c80851fda25ba7cbcde90076173c7cb8df101ea03dc69a8d2d01420a1410a87550e4a02c27cbc74b1aaa37d46eb81911bd210947ca8097012a36541f2857f14fa38d45444f959bd237d4212874b1aaa3fac0788d351b2a07742bf8f9501323e5a7f5c4a11bd2082c696829b092a0a1423689708e9737a46fa8feb1fe234b407880f71a6a36546f884250afe3fd46eb8ff70e963fca7fbc03b0b9e3b827fac1b11bd237d46f8842500c23fd42028dc49feb3e7c6fc844d04be02727f9c3e5034607ea7f8c0610076173c14282150eaa1d6439287ad1fda3b042368fef9be203d405880a11a693fb67f08df49fd7082c6fa803f007a02340458d491a5a0a6c1428953032e36527f4c42b1fc53f9e7418df89fcb37142028fbe9f87016c15485ed1ea50a4614882228eaf108c220844d088e37a46fc8fc31be11cbe3ab872f02393f8e2e782151cb2141a7f0c425085637c47428df89fbf17ec2eb8fdd8492091c1138e2d04493f6e0c58d949fb3178c1134fd78aea3cba7eac3a907d60e3414e4fd38bc608927e8c04104453f3e7858dfa9f9b137c6f44fcb80ca3d9a3d5c7ab0a0d29e61a1833d062629e27e4c6c51bf93f1e1d881d49f8b1b246fa4fc38bda03c478b8d2c9f8337a47cf8d349f7f1b246eb4fbd8076141a7cfc5ed1f3d3eee3618dfc9f731c247dbc78506453ed601c84029f670af43008e76905f0af44174f179e2e3a7a6d5c3d107d9037e2c1878f0fc503761718daa800b037c00280dc9f631a744e44faf855a194a7d5c0591f553eb61ea83f09f57077406f4fa988d63aea7d3c38703ad3e9602e83349f470f4c1f74fa18bfe10827cfc5c10c1a1fe43f78eb49f3b064418b84ef134904a609481149d3f00d474f4f9b9f3628d40a18b769f37051c0a28a189f33395c2004f97937a3d7c4a34f9592763d7c4b14f93875607527c8c0391e653e3e1c181d49f1b08143008249004a0b8408a4f8b8706381a7c4c4e70a9a12427c1cbb71ebe28ca7bbc7c30f513db620885df09d13d7e2b981e89e9b019420d4f4580ca206a79fc465015538fe1eb8e3e9e3b0e441a04f1988da3b0278bce571d593c0e75685c100723be63fd8ee19cc2141a76ac5130a3e26ea75ac05b1f1d3ace2f682309d5b17043064ea78bfe107a74fc46d1d753a6e2ed84109d0f0f4c7274e818afe2a22733c0b50049390e4dc8b9303ea2eda71ac6fd07e536fe1d881d6905f180412348238072141a008c72f00212076303841e903717e420f4817830e3d32408c0551da9203e02d8f1c901b015c78c47f78bda3a9a3fac5bd0c191fce74d8dbe8fd7014c7c747e980ae3cda2cec05d0b391f7e0fe8e9e82ef067c0bb47dd8da63ad23edc4a51d65078e0e581e2842707f4109421783fa085a200c3f70801100e1fb840288130fdc20447d9868a38d20f2c1cb03c907860e581e0846b07fc11a422d83fe08b2118c1ff046108be0ff822e8f4710ac7a247478f461d1a39dc7a30e751f163f587c48f731fac3f447958fd61ee239cc7eb0e711c363ca870c8e431e54390478d8fbe1e32385c7df0e151d3e3ef874e8e4f1f7c39347b7901e1eda3d8c80f0f611df640b877c8f1f208c3c7470990461c223dac8230f691f1e41787c68f0720bc3c14777901a1dda3e1c8110f851d36408874c85b3207416c470190361c022d2c7f70b491f5e3fa85a48fab1fcc2d245458fba15123e4c7d90a891f1e3ea85448f8b1f6c2a2478f8fae1512263c7c9098d1e363e384c68eef1f1426343818f1e0e02384c78d07010b663bb82d880231c2400847018e020042385c70b00211c3638680109c0b17fc20c4db58a463c426d9c2051df136c61018f029b571b547704da98ada3ab26d0c3d31c85367e0378e869aa301bc740467f8daa19fa13dc20704f5091e10282468ec707cc7024229840608a2113c203044d089610182248dcf1b4c37342238406088a375c6d30dd51d763018f828e6301b479f46b180e2399a198c48b08210a860aa802480070cc41508061000636ac2258501083510161298d3080070a8400186c90d7a1b0c6d08db51b66142c35842a186621cc40318607083a000c2028da10662112c6d8429b85360e1c1504405866210146d5873100c6181c225841c880b0cc439884050eb91cd6220841c8e6335446cf80030bda07fc1988763084611046d485c10e6239a478b47319aa2367c39a8dab061e0c746da86030e613cae03284208f2315141c087910fb53b7621584069a8b180c20e47638e6a36ac1988065083a000c3018f2a8e6b0cc4001833f1b6a1cd435b8db31ebe3b7239ac33100ba0cfc6da831d00063c7c3b1880d0e6a3db40a881071f2a35127b6c33108960194276841a9e8b00e42034f3588963cb60328f0b8bfe) (ReplayFast.packedGroup 6 0xbc6f4802b1a92138c6fe85bf1bf617a430687fd0f8612ac25684691d1610f47ed8df49cf30ed40ea4db38d8637d24eac4e31f7511462ea845102190cc603d80291a5904360248330800b00140588d2319da01ac7df8df1021a000402a80571aaa37143f88e5f1bea10cc03f871b0ed239846f489d51b720f7c023804b1a5a39e46a449d59f7e37c40588d230fe237d4219820500d63c644ea8d2d1a9202947a0410d800a01ac78d8dfb0162348c0868d4900563eac03b87190fde0ae46e2871b1cc200140358ced0ed237a473c8d2d13aa36e402383de93ab02c4691802b0fd3173c283476980d63a4a086c0051f7e37c403580b11a46189c086802f1d2637a2313c0b11a4610cc2148fcd1be904366fd80051f7e37c403580b11a4601ec38d87190e3a39843f787730572371410286271a5a0294022810d004a1c8e0858d548c4f189c025804d1b723c646f4462799da3a0c21f8de91e3236e41efc2511fbd043609e8dfb05723714102800500d617e40528045021a39dc123802505c2095419d8db301dd0ae62f88626821b37ec0028ced05460b3c1ee8d9507ca375c08682b91ffd04360e78045014a01ac71e8025021a047c0928397056a028e1a0836e800b37ec0588d231a6a0ab40028dd707be1fbc39480a31b8a1cc46aa8ff1092e37c40388e8487bf00146eb87690162348c02987190e4601ec03b83df1a5a02843f48fab1a911fa61ef8d2d084602c469189d50fd237a24eac7690baa01342cc84111b7211a414280b287bf108c0588d231f56352402289d51bd2137c6fa84330baa0f7a4eac0b11a461fa62168df50fe227523b4c0b11a46009c016802b1b7235242ccc25b0bae0ba617f8226800b02c46918dfb201634b40028027005a00bc0158db91bd235242eb84df1bea0694174871900fe108c21983df866237c2174c0b11a461fbc0518dc501b701c474940a38be21fa2005c2ef200500166fd8ceb055a02c4691900b00a63adc38d87190e3a1dcc8048729000a036c005800901463a2416682cf073a0f941ef856f0de220c441b87690e121d1414682e903c2085c188859905b140268048dfaa01702c46918dfb055a014c01480a11d6e1c6439480db2013125c80484451be13ade0588d2300ee06940c68eb6a01302c469180531bf6401c6aa8e83031a01c403b8dc50e3217c43f787e8a00f01bc74150058b9e3b027dfc5f91f7d400e2e682169e33173c78c500185b60cea7ffcdc50be208c27fecdf51ff706846ca4ff98baa115430b4ff5862629d27f7c07b1f9f3b441184fbf888a3c4a7dac5f90892185a7d5c0b11a46060c0cd8eb79aaa1fc46fa4e799d0a37c42368fb49cbf02c469187310fe2375c0d28df493ab0ebc6aa47578162348c0c681831bae0bfc6a4472b887e1042392c607048d0ebe0c48d9485230bf414840b181620ebc032844b01ee03c46f88d3513aa0ebc0588065007a1d5c6eb81bd0896027412f8df904a637140788d351d6a1d8439582a91b2a3eac7df40b18162026405887571bae094c6e287251aaa017412f8df90bda09646dc8d2d00660a143ef87510fde3cdc69a805f04620aac7e740b180ca397c6f883af0eae375c0de845d01ea34d43928d551a5a141404e8d49008202c46dc4e5f875e1d5c6eb81bd00ca397c225809c9cbf34b402180411bd236e414d82851d6d1c961d7844b1a5a0ebc73c8e5f1bd200d40d980411b720a6c14285cf1fda1d543928fef1d6f1284236849514b139e63ab8dd7075e096412f82531b7237e46e285c3050a17b47f687551d121dcc3fd860d059a108c1558dfb0a0238123abcfcb1d6e37140318df9075e1d5c6f8845d1cf13cd67608e579cae183275bcdf90eae37c407a8d351b2a0f947e14757875e1b146fe84dd1bd23cd42138f171a5a00f475687fd0ee63adc6dc85e10eae371412782251b2a09f41f282d08eaf0ebc3628dfd09ba37a479a84271e2e34b47cf87569d6f3cd41d786c51bfa13746f484271d5a1fec7448eb709c2352279ac3af1f9637e42f48f351bf53fc67d58d949fdb00cc14282149fcf19846ff4fe380720bb410b4fc180ba0c4c1194fbf9aaa3e0e2808f4c9c5b16fc6f484dd1bf91d5e0788d348e971784113445385b60f5c19d43af99da37d42298db9008201947df8fcb1bf20ebc6e28f650e96181c1238e2d1f051d2e7e58df91f7e114c6dc80411bea1d2c11343af875e11047e58df91fc61d5c7e043af9f7e01942298db900820ebc1138fe58b4e10721d7c0651f963efc2298db900823f8c20e86070bfe37146fd8671055603dc53183af0b4e08921d7c3af1c753f8e03284231fce01947df84531b720104211809d1bea10ac2188de91be2178c07b8227044a04d41d78f4d053a13241c88edf1fc3056408a4fbf88a636e412e8df91bea09647df41b180c206c404e4fbb9f7637d27c1c2250e9717847dd472785fe0742229c74b08a603d43934e819d121fec306472780be11047858e830ce1114e3a58d350e4e35540308f831be203dc6968d9500660a142298df90fbe1d443aa87ef0ee63ad41688dc507ca3a02229c4531d053e0e3938d551a6a1d2c6fa8f831fb715fc6ca4f978c0e1cd27c1c0610882275422080611fce37d421884ad0f7e1fbc75a8fe49d0310146eb47278e9611043938f7d1bf11c9e3a58d350e4e37c46fa8d950afe))) (q (q (ReplayFast.packedGroup 6 0x563c5877905f1002600480b11a4634d402984db1bd200bc03d87190fde00546e28f3702a600240588d231a6a014c26d8de9005e01ec38d8e6119d600546e285ed1bf2168c26c8db882a7375c00480b11a4634d402980151b8a36540cf81531aaa0c4c7b7415382a602c46918dd71b2a067c0d7862703ba076c675810b001234d402984db1bd200bc03d871d0e9a01bc0bc85011bea198c1a681f883bb00240588d231a6a014c00a8f6f1b8906be0588d231bae36540cf80091a6a014c00a8dc5061e3dba0a9cdd7001202c46918d3500a6136c6f4802f00f61c647a587ef002a37140d78d5506263b4c19a85e71bf236540bf81dd038e054c2248f7e835f375c00480b11a4634d402984db1bd200bc03d871d0e9a33ac0d78d951bea3fcc331c0050afe37c43328dfe8c4f33ac085806f02e9002600280b11a46136c6f4842f1bf217d4211841909da10b46fa87f11aaa00546e28d3500a6189c38c87291e9636540c481dd1e46002415480d88c4f136c6f480b11a4610b46fa842f1bf21fc46aa802f1a6a014c78d44db99d6136c26f8df489b7136c6968ceb0e5637e42288df10c4e198a395c0b11a4610dc331c6630162348c7fd807e8cc700546e280b11a4634d438c87ef0e5a1fac6fc44db99d6136c6fc84e31bfa36cc26f8cea89b733ac26f80050bea10fc26d86630a923a0c20c806f0a19198e67585d5009a1cac00280ad0cc6124a716c02b085a141a6fdc047044933ae6a4872d1bf200546e280b11a4600ac69a8053000a3ad43b28f2500ee01ec0c1819b086a35546fa8df10bfe3542396cfe700091c8e2e682f300ee1d4c10b45a38096166226cc5cf1f79101e2f1804f1fb90cc62038de88523012c2f08305044d00560588d231a6a014c00a8331052112b66eb8fc509ba3f22198c331000a18040388723066212b46968049000a18040388e2f040a02c46918ced0b461c6c36486c31bae37f41268db9005a13642718d4903361cb40828107004a355405385530a1210822d1c0b11a4601ec03f802d034a3d046dc44ad800a18040388e2f066202c4691802900f61c6c74483331b7209346eb86c90e450cce2e18fec866302c46918de9085e00bc2e0807b06533b8438d42bb87a2390215bc0a70c3d0a460a68004802b34d40028015029b3f9c6fc40158162348c002860100a600540388247054605346dc802d0b861074211807b0e361c747448773042e0d4c167414d800a02c4691814d008e013c0258d2d1bd23524217819900fe1c6c6ff8e610cca3a7c6f8414d800a180412382bb04920d0c0a683850676077e21085011f89053600286010162348c67682a305760adc1cb814d031a35540368333049105360588d23000a18040388f65083a0b6c2118223066201fa00acf651bae02c469180050c02014c676830f065a0cac1948d55002a0a8c15b8241072e053401381df1b72011c027804b1a5a37a46a480a107ee10bc2e0810700f61c6c79287050ffe168c30641df804e02c469185c308421074276842300f61c6c38c871d1d123d2c3b98fed042e0b3c69682e707ba01141ba8d4902fe3d0a0a6c3991bae02c4691805319d6108420e84ed08460a446dc802d0b8601ec38d87190e3a3a247a58773042e085416782e704fe0f741ba817f029a05440ef81dd02121c243cc83e6852302c4691829105fa34b41118e2d066309f47c04015800a18040388246800b37ec0028df9095a34b400a83311b723f7e2e185e91d023fb2716c0291a63014c03d43319a6237d471683309a630cc438c87ef1bf602c46918d311b8a3f3602b82b89a630cc479287ff002a37ec0028df90bd23ab43068de90b7616fc364804f1bfa375c180824d044d0ebe1268d3086630ebc6aa8015095a34b46fd80051bf217a40588d230662014402b8dc500fe3f346f88f171bd23ff47edc501087a20727e6c6070162348c6a88ffc866300540588d23095a0cc27d7c02900f50ebe00a80b11a4612b4696802900aa0ebc79287ff0e321fbc7d78db90162348c02a80151bf600146fc85e91c5a37d43068ead0b7616fc3648de91bfa375c0278301044e093415c8dc49c5b3c943ff80151bf600146fc85e90c1a3ab471643af875e01f27ddcdad00f53ebe0028df90b8602c46918055002a12b46968fab805201ec38d8e891fd900567d580151aa93eae0028df90162348c21a8df1086e367c6fa4015895a34b40588d230052015400a8f1b875e01da00ac0b11a4600146fc842f1bd210dc6fa84351be2108c67687190fde3c6c7d5872f08fe10742d385ad00293c6e0028df91bf601c40358f1a9f57108c20d4f1b9b8a3c6c69a472f89fa13ec2a944ad800a37e40588d23095a108c21a8437085e37c46fa8de909161f0c74585bb0b4e177c6dc84df1aa237f40168d491aaa0bcc0c181070e5e085a2cbc0b100f6348a256c4ad0162348c7d58d3500a601ec7d58d351bf600146fc85e90e323c9440487ff1d5a18346f485970b763ebc3e184971be13eae00280f30ce13d061268dd69d6f3ab43068eb71bd13c6e1588eb29e33069403f4eb78b7e138c6fe47239bea10f420e44ad9bf600146fc80b11a4600bc6f4802d1b72178c3e18df1005635242f484e31bfa16fc256860d092e1ffc69a8f25014a01ac03f8d951d2a062439147c388760432256c0051bf202c4691802d1b72) (ReplayFast.packedGroup 6 0xbde1be827f05ed40f62308478a05321d420189eb1c0e0ee48148a312077031481cc12f03a540a651c85590a76207c4169028a06f15c42c8487590ea28e44a381f5146e40d61dc81d52067130c37b86e7206313842c94875928e07d451b840313d60f0c16589fd13b6130c81888751b6a28d42b38f61018a28c46e2cdc50a7540c643a8559146203147b0c1d3020603fc09c8127010a3d8240cc68705f11c5e17c86cd0e2e2062817c2411de918d631d86350b7140b60458102a057159c7a15029898614c46da858d146a156c813c69d204b0f0c3785023943240861e883f0a03f1a1c7e444f58e5613d280ec35f07d5406e3f09019905a405e2b08816a02b0ed406181d1023e04ac04180951dbe3c8a809cb95202315a4416900f879e3d0a806c4611725402e25c858ca01302fc05b8024a00708641304fff85b60c2a7fec54909253fee3e288289fe71a5c09e833c9fe315bc40b4feb8a9a124a7f3c59b08e53f2616a8eec9f8b08ac1904eed87463bb27d9c3c70ad2052c35081e506461e1c3a04f818bbe10427bfc2411ee3039c15f4f6f81ee0a727a2c6f71db93d0e34e86f09e47030c7914f41903e3942791c1d1053a0a5c0958f1a9e3f15b406b81e49e3717741134eed85f21df441286de9dc3030c72a4edd8986164a769c69d0d3e2dda75bc06900493a5602f80ee9cf720a472fc7b90b01352634f8d49102d100e1da84029c5f190470dc0c705391d0e34f8322893b1d0c24e4e0f8ae638823f4c3db0fd137fe28985869bfb0f3c3788df99c26078a6fac603083137c63de84989bd315ac2308d949baf19443794dc58d3a391a6dcc56d029639ec0f24db3906236b670c8e509b2b1bcc3de849c9aab391436f4d498d9a34d638988329a5b391440b47958f2a20da691c7c5106d33b61e983f099d7045c7c949d58d4a1bc2417c56b102f0f243fec69f0de11fae2a384e48ea715c43a947e981d23bea3abc36b07e51d4e291858e8e9b03a4162472d812a03e2395c7d1106d189e3018f7a8b371e54414459787a23992256c8270f6e11e2201c0c303ad0cc61e883591c1d07e61e781e50de2077e09e8697067506be11b82be829f173c7f640b1889a3d12006c05300ed00260cc8fe30ea601fa002c005001200340a6409f80ce386a006c09f087e37a40588d23005e027c0068423029e00142fa800900d611242228597084237d46f8871b0e3213b473087ef1e9606bc6dc825b1bae07e40ef8d55066234b419ac46d08050cc604f800d04a2371410180b11a4600bc0a78009008e0294012816901de141c15185950461077e04f800d04b6375c1288dc5040602c4691802f07ee053c004859d0626205c76081511a9211b4082804b1dda34b20d7c0b11a4600bc21187e8829f001404f85f5001a00240588d2300a2015402b8d551b8a397c15e82510d620534222843f1b7210842568df102ca02947f5409f800a02c46918df9066a36e404f805100aa015c6aa8dc5075e18040ef8dd6813f37e40d78d49000a17fc004806b1c5e02c4691802b0b2e1c6c730814d013e10f4198409f9bf206bc6a48627066a36e400285ff001201ac71780b11a4600ac2cb8f250ffe1c743b987191e961fbc38d842109da05340068df508be066c36186c9009e37f46eb824d060237146d881ff0bda3acc119827d0c1a0a8c18782d10b360f741b7872b1aaa041c0a7870503b6027c077472b82b23a5405281028c4f00142ff800900d638bc0a680b11a4610ec2218626835f002403580050bfe10840a68df9035e375c36485251be906be0d783351b72012c6fc80050bfe00240358e2f001a02c4691824d05fe37142f6872d0ff21ff43ff87ef0ee63c94119830f06de0f742cb802f0e551cb66fc800d066a36e41268dc50bda37e400285ff001201ac7178eb68e5737a46d8827d05a106be6fc80050bfe00240358e2f0162348c0bf872b1bd200bc2e081ae8e5737e40028009029a01ac2ff84210a5a2752331c0691f65189e6f484db1be905f60338f7102f916660168ecf06650cd6105800d0012001405885ff00d6108419a8d2d014a09ac1328fb3057a12b419580ef0aea07aa256cfb3057a05c407743359bf200142ff800900d638bc0588d23005a082c006833304d609943ac8fb31e4a0cb403d80551aa907e6004806b000a17fc21080b11a4606940c68df50a023552006c1f90162348c002800902a6371402b800d1b7200b403d8f250ffe1c6c730814d066a37e421f87e91bd10cd62f682b78b8618320fcc009000a108c0a6c06b1e15003600281f9001a108c785400d83f202c469180050012054c6e280570bfe3c2c210814d1a920a446fe800d1bf216fc256843d088614042968de91be2355401782b70f4a1ebc3f787211e3e0cd403e830f1bae1d5c1b842b78162348c017800519da3a7c7608d2d08d20adc39744ad829a35241488dfd0162348c002800902a6371402b81f91e1600346d98df8801b012c0588d23087e11242cc8de91bea375c01781a5001a3cca0a6c1f9000a17fc21084ad1bd205340588d230056001400481531b8a015c2f685c109b637d42808d55030636b403e44db805634a47668edc895b07e40028f0b009e178c21f843d044e37e46fa86c31bfa0c042564329808e040a0fcc06b0011077601781af865201f20cfc5e3089e04320a9c069105d)) (q (ReplayFast.packedGroup 6 0x29f437b89169e870c640e68403023607bc4b7839d07820acc53e89170d0e40342508db51e8626ea262ce15073a21441e081cb03a62b540ea80b5017a26fc1c28383070e0ec42ac89911c521f1c82484c505960b544c0895b133e41440d74dc5846e0b0a5bdc1cd0806046c18c81ef12de0acc53e89170c521bdc4df453b8b4e16b4322867086330acc0e6811b14fa245c29d8b910972031418c89aa8a772dec159811b039a100c5638a7d122e0f3c2b7853b20262e642ac87531b8a2e5229dc11b056615bc1e781cd08062b1c53e891709861bdc5cc85590a76207c41686f10d3a36d45ca5031810a0402809c3b90dcd2dee5bd8e4b8762392a5bdc2b308062b1c59e83a10d02046c0e68a7d122e2dec0628b91209e40c45cc86e31b6a404c40f5031a09e0acc08d81cd14fa245c56a86f72061413e159811b039a29f42618916a01b156425686e296f70acc0e689ab023629f448b84c306332e4c2b680ff1b6a033c5ca8145201e0f3c18c4a7d83e207cc4d54917972e07bc4de41cd8566046c2018a7d16f607cc48b903915ae072c1e08e25169e031405e8bb1209a413c1a9839d20920b545bc82cb16362a2411b80950399245e5bd81f315ae40e470381f3015a03145d880b5017a403448b8bbf0c520e7437188270f6e207c2ac81cb039e2edc2b684610f8e11ec26283fd09d5414606780e703ca009409e81149ee30e1c1c182391ee1245e48b83b915aa1b9c375811f0cd60094041810101ce0b2c58d500d83e64034827ce09177d40360f98e0707621a1c5a74b7ba01a2dea823c09502054036563900d0c52411a826c5e10451403680690479c122e62806cb97158e403482382c7894a2e4a161c2c7071a0b0a823d0470aaa209c3db8479015a40e2823c5550a753ba61d88ee8a08b155473d853aa01f15a48074e47825e139a53eca7d025e14c40e481d3175e00f406285471e1a3e0427345458f4215125d7c4c30b1929f67128e0914f92cce0628e5495ab0ee40ea4a7d96660d8c56a82b314f92dee81d8b9095ab2ccc1b184031a7e2a2c08d83c108062dec55684c320962b542b7869d0de220c470c8e510ab204bc5a68ad296f7046c1e08a6f0d0e130c8258a870ade1a7437888311c321b8c81d8a8296670acc08d840316652d3606281d296670d0c1b680950986040408180cf018a411c69f904b208a2ccc5a88bbd20862dea599c3c1175e2d34599856902960c6440b4baf87821a1c5d78b7716e615a434e8e470dc52ebe1e081cb05aa3ecc8248baea09715c4295858ca0931a1c371881f104a1e2c3be82f6a08f2b1c59e8b9916ce2e441d286870ade205c72286e2a08b2aec5568ad520870b547d950338c8e08ac1e982c0a047155c728502189a204523b6c56f079e1a943b642b39f360aca7dcc6870d9938761e78e1c9f370eac7034ee9825a074273ec5dd04491ba637d86e89aaf15643704d2d8d3e0b5477486f099d708e4120837094331a1c776487584fe0bd240cc6cd1a6a1bc23b6c14b0ed71bd418cce1303c90ace201811b0ed60eac0ea811710ea25bc37e8ced137226042b680d7079e19441378a19106220d441b877b0eda1d1415981e51c6a0fc44ad834307a20d94819899f132226fc18c83a11031286637e89b919da375c4c048758806046c3b583ab03aa21d437d86e7141b130c81848758756075437e84c307e2164c2c883d10ae2006c3578f9b0276138443a869f1aad21d65bd8b7716661a743438e028ed71dac4de8ad70756374c5d8856f10ea2efc1d286290ab21b8440f882d102e2de41e883eb06be2a2243ac3ab079e072c37c86e719da0fcc1f881d516360d0c18183d104de2d3c5bc83a10d3e050c16a8fb88ed7072c2b181f112de0eac1e78dd3136e15543b589bf0df21b9c67683f307e207544c0830307a209bc4c8899f074221d416a8ee88ed718a41d283ab0dc2207c4168817133e0f441f5835f12b51c5e0678e7c8237046c51287170686283238bc11b144a1c5c4a38d2d146e33ac2b0876b103e20b440b8a191c4f0f44727476b823628943b58a390e2e34b451b85571ca2389a696c9471c6a33ae1b589da8e2f046c5128717141b283471a8a36941b100c4f5876b14720e9408d8a250aae408451883ab0c520fac1e885610dc234b450c47178236289438b902314311c5e08d8a252086100c4f5876b14720e9434f8a0d19d61a1c16a8716a087147c28c8a37146a1bf43a94a0d941a0d944ed5041846e0b023b5c11b144a100c4f583ad0ed60e847258a0ca07f1be41f950298bc217743755021823628946e9c0c51cb51dae08d876b1062374c51b8a250df60eb48108a1907921a7c1f883d313fa1bbc3288a329ba71dac418811b144a0eb47038e4b03aa251c1d68dd313fa1be46764dd3941a0eb41e686f90dce138443a851f06aa28646e9902386be276a43ac5610ff91dae08d8a250df2046c51283ad0dce046c51283ad0ed51eae0568e548ed71a043bd811b144a0fcc1a181d5022e0c0c50682f905aa408a371c6290ab21b8a2a1c3b90dd10a362ac853a823740a451b887502fe100c4f5839d025e381c71381d307720d4c05680c5147228c42ab8e510d0e18a440f8825104e1df43b587b705960f844fe89db012a0bdc146820b041a083c08d82d5143208dc0e6c36304c1046e3c58eed0a86073423d87ab0235) (q (ReplayFast.packedGroup 6 0x451e2359004a28b180c356512fa25e0cea8a1c54f09cd45061818ad49d5315a47544d958ad63652817c161205d43c68788a7e87df0f541f751098d2e04f4884513f8df218fc2a15107879e15bc8838e1ca27b1a745c55125879e449289dc2db066d44e60f5806703d944de40f882d13a944d61558d96a26718442dc51318dfe363a897c60500d2091a896c5f70d5944ae1e6902aa25301840bc5127869e26ca892c271057e39340678647224a4222124c063049144967098e1ca247050c1915121827a0d0288fc56f1d5d44761de834b07cd05be0b781e8a2370e7c36f5119819e371288bc53f0de10df61be86eea22b15ac378466f8c8e19ba889c6970c8e1bd2888c2190535443e320829a9baf15ac6eb510d80be019c0e041b5836a07aa885d0d91071442685d91079c2607820efd0bb03be0782882c3c322091c5e70e87172111441640f882b220742dc86c42a182b60a82880c1551e7143fe29384c91e190b4e169878a86fb0df41578320a1fb386437040ed8a5a071a075c0ed01d5413e205904ea1f7049409b8024a1f30d5c1a689a6a1ef0f041ab9085215943d620584949ddf0ec477750f39c2e078a878c35712c543be82881ea81d703ac012467f8242009216fc2df0cfd1ce639c879ea1db0b7401250cf8816433c27250eba1160c32874c23901da0b0a873c2c121c60b12872c04908bd438e0348248a1c342147574f2b9e56117a86fc40b091d437617f829aa1b70d5c6ba4e33877a38ca86cc7a107cd435e2998e46a1ab0f040f14e1b876a386a869c35707cd43460a5856903c1433e2a6848e819b03340ec50cd843e09aa865c277035d43261388298a13b195432b85b89b730f1c6dc5015a1624052391c0370e451c0602b8700a0ef17b43fa491794fa245a82cc39f20b141b602b907685ef0e8417b44db8856136a7f4c03b1fd13c5e2138f169f3f109c7cf45cd8b9a42720e6c4c9039940c607390309ec312947b04f37805641b26fec56f1bf93b5628d8ed48f1b016c79b477787f61e32263c3fb0eed0b661fd84c68403080416c50bb8ade42ea4eac3c913a9401601d9004a18f10b47a346e3874a1b8a7edc06f1fb53f4e1ea8efa852b177414a46e9809e3f4a1d6c3ad0dd12076038881c9b63013c6d850c587aa057a861c1d503ae029473750c18272076285fc56f103e385441681e3217b0ab470e50bb879e1bc285cc2371de927562b389d4a16f15bc70a882d03c20c5c37850b58ac2160a859c23904c6098432d805f058542c60618ee8847708ec32b8e4ca15f1f842c14c039806154a754cea903c100c61c68383053100460508031002142b62b4814503c1201637c8804a157160c854cea30de106be1eb81aea14f14e429b83c30d3a13d437850a582ba0f6419b50a383da046a75bc2c1058a029475b4295808e0a5411443278bb241ea192c32706f20c92759c0571d65116622c8f7c8357018408581ab02f14286290851f0a322eea84fc4ff0d5d427617982169cd339a4118509b80ce03ba84cc5c108561fda84bc36b04c139662e7803b1cb1425601d85cf0429424e128908a9cb33b0472c82148013173c0044fe38b9e3f8a7dac2551f69424602b87f6a11f11a42e08ec0a11b10ec2448e8aa117011c2ee829504493b3e7668d28902317cc408472984b63ed2380c2a9031a0c4c0068ed1045916862e7803b1d9e08520a4c18d00fd03660ff87290fde08c411680d90b42052438050898ade078a7bbcf771d81421e6d490859c2e0f9a392c0710e49420e2b78ff11c263aba832c33320ca0b327b9c2ab1ee60ae208ec33706262982008c0110239420601d85cf029e3964760507f8882053275cc2ef14a1120e02b8483057102ce75c80b2a093012c824507d865a09aa83dc61b1dad41e619786ac889f176c2278489082141de0d2807ca0eb16b432250738e1e1692838c31514d541be2218f0aa0db01540c18076a0d73b04834cecd00f5419e40387ad1d8141967448770a0c7158c18c5061855a0b32763c2ab0be2015c1668ec70461417e27f833a9d1b0aac746505d87820f9a740c441087e09923eec09904c918e674087de880f0ecc3ee41c58c0e01c42034135826a0da40e246338c6618e42dc505b8bb6176427250598aae38cc3705057840e081415f40a9815202942a990558712075a829ce55008a2b52828c16902de00922c4c4b30c7a1324292840b082613942c48eaaa09f132429284e6a0930c14826503d84ee0b127b0c55520791a4631b86310b711a3634686910b713d0e2b090171d46160a5bdc3d90aea05c40f54a0d88be17e4210485187b205740f3415f8aea057c0f544c587b205b40f3431983c60ace39e8582839b149c723411b86320734201811b03de25bc1ce82b314fa245c42889b7137215b42308a0d137e18a4146881f104a20b4262877d022e04ec4c88e290d0e413c7a14a0d823607341598a7d122e2dec56a8a0d20252dee18c81cd023607bc4dc811b063207bc0e682b314fa245c201896f10a226dc2b6846120922dec4df8117051a131440f4851818a12e442882cb13023d844ad4b7b823615b418c81cd080607bc4b7839d08c241244df828d103e20945bd84c50efa04ec4c88e290d0e413e14282fa96f711845bd811b0ada0734201831903de25bc4169049137e3d0c262813b1321412608d82b3039a) (ReplayFast.packedGroup 6 0x1b541c7839304061a5c19c923d0b72178435d8ce0a47f0a8c32c523d991e0c541ca838f0bfe0b0466f82ab15fa104c04d844b160625f466884ef033a31340d58c34a477323c65086d7072a154436a854b071e0e4c10185e3088219f42dc8ce3067217fc18a82c119be0aac57e52278dae15442a58203246a178c33e9226a46b48d46438c9b0bda3ab291ac6d70aa21b542a58203246a19f42dc85ff24761afc65e523b9f0a48e635f8cf4a46f339c7c28cb6a46b17742f087f50bda48ce3628c948feb1fd4918c6c519d148be35f8c96a44f489c916c6c90d7a32aa913d227193e32ac26e922b8d6e329a913c6c5244e48a635f8cd8a44f137435f8cf8a44b17042df8cba9eef11ac2e38f77095d488e1438214a443016c1548e68a43f17d430082649cd317b4734514d8ade0f346d486510e8a4532905c3c30aae482a90ec1eb0235486e1a6917aa43315cc1ea81eaa2ab050c757834722a9141e01785c70a0d45c618091709ec7018401f8f62a427031424a4807a426201a90bc02d00f5485602b807aa0cf11c401a90671ee947268e49024a4271eb420450a98ac242a2908c51f0b0d43be1ea90eea41f050c1e382b2a41b0b548ce520b873e42d485587e30fda38643d0911b0d760f9a904c8152235481e1f3847d0b0d48162c3847d2329190e321868f0dd546261cd9188a40715742898582a4030f3c0f251ff8d3a13da8f9c3cd215546ee0f791f2a2bb0f1c8dd4d3586c634d25e5c56117950fbe1d583eea203048c8804dd7879a375a2e6c0370b9907e62b781f89d6f457475b40d980b20362696c3c91a593c8e1da8f2294f304f453c51fd85fe3f1a8edc3c915f542fe1df90be9d4b15847528582883f140420f4d1f840a476a68bcd17084e347a8dfc51f237d47ee28f893ca3f30e9436f5105a20a0a328fbc9d5142d43f61cf90fc9fc304847f051f589ba0c2a8f9c3c1215947c68e88616883f01bc20f51ef8c0e16e28f6c5010a6947ae2d3841ea393472441b50a9a15216128f4c56120490e2e1c583830611479e1e18daea3cb10d47ef51e3899a04a26efc42f1bbd478631f916aa3bf43ec0ea51dd8bba19127f0c4d11fc1476e3038632a3b3147c4db51d78ba6175c18451d587661a3437550ab8ac242aa8e8c20323a10b7628d8b9481830304012412985ba04a28e9c5ab0b6a19127f0c2dd1fc141d62d39074a3a30814130467f807e19fc04e42b38ac60acc0f051cf8aae155452051cd895241128e5c5570aaa2e82876c3b11c7a43b41cb4d65855a0aa46b251c98f7216128e3c0c503ad471670c828ca387158c1e0873d8b0a1cf40f151c1a10a078a8dfc51312e946f616589548633158c1e08318a01b18a41d2900c8e2f20b470a827107ae1c5a8ddc569029607928dcc095020145a60f791689e370a740258f1aa35b391437051a185aa46ca8c7c5e10d29461e8d08b648193032409581d0843b463c8d68b4481230da410e809104c1032e09580ca9a6b055c8c346cf9a6a1b3a8dbc14b1dcd43be2ba90ee819b0ed406650c1876a0324860517f87ae45fa8d6c3dd2359465e1cd82f88197032c0e9514f83fe3cec1175117a29e0be21bec82d222e0df27b4c39f0dc1376e41691970a7e205a33dcddd1bb63da433d91768cfb180c33e51b5a23e1d043c391b0a36709bc1d08708a3631a7c89151498ab2394270dc6411c35448e16a8347224544261e79149205542e61eb8237079e15bc85c9109067146be1d58faca35b463c1ab8998a267184c8994323868e0c8a8d5c3e7235338347f842f5822e0bd28b4c3cf22d138de1e18e36a34f057c35742e58daa0b941cb51a59c2a20b438b4bcb8ace15ac5e551a38736465280ec3d12039465e16a9196a3430d145c7519f84060814131519d828e3b9a8cdc5ed046546661ea83a907e1465e34f837ca32b0f0c8c451938f2e4646416902a9f8b1a7c7e2518f86a60d544d94fc587920d2416a81cb0ade42ec6fe8d2d1066033c13687871f8a0afa1f6c3d106be0fb2342c6850d1216928c6c5f90b71462e1ea880487031df41c0518986a60f9a8c3c2e1217144be1af83f29dcf0f243528ee713a94296428815d225e42928c2c2e1072d460e2eb8226a3033854844517f9c2a20b40ef83910e2d45f6722902aa1eb12cc87a517b877a0f9a38bc3cf0e2d45e616a883110661dec3c3871305f20c8c0c386cca1a30f1c86851778b4e1a528bacdb31fe13f660278fd8a2e7174c34a5171808e1d2a89ec69f227945be1e98804a2db15bc1e781e0a2d70ecc34986eaa16f0f3c85b5089879e4222893d12722d545461d8812d22a23ba2893d0f9224d11de23b859b051945ae87c8b6e9ceb39d40ea516987ce385c88f516784ee02ec79f5165878615ac1f38e0d102d458e32380cf0585458620584e686370c6c40f515f80da0b0a8aec207040a0b026fcce1d079e15bc6fc4f498dae3d228adc40b09c90c6e416831b0c8e387218dc3c70396385441690890636033c3c5826d058905b60b6816700490c6e1e4856f21760c6c0f05141a282404a8acc4c909d613a42928e9c8e571cac278515789a2154a777c6931ddd45563a08737034d454e722912aa2a345446fd830683bf15bc1e78e15105a077a8a8c3070bc20c2a8a7c11715a9453641b86f4a29718f43755149906e1d14856437d878a20b43c1837d0f15))))) (q (q (q (ReplayFast.packedGroup 6 0x493e1518cb90dae493a92ed225231f17b43064f9da42a1c6c730800e9a231b54369914e85ff015c3e185ed24a20ae47ce8d1106020bfc6788c390b7e00ac63bc60d18ee4852688c0570572178c36b85510a96080c688867d19e9344602b82b90daa1b4c35b8d10a29f0c048c74e4981e63022688d18f19e11f0e3e18f9d24a2096c04d8be9196a00bc3e18d11191e39243b28f252429392602b86d71c92338c2f982310546493a724c6d70daa17f47248659061e0a8c11647c3a29e3444928825b01362fa4647805719be0ae43b28f250f8632d492dc02f24291f0e647805719be0ae43b28f251f5e30142f187c2a29f3444928825b01362fa46478057229e337c15c87651ee63c9413e807b005e00ac65a8c3524af0bfc6d8514fa4a2096c04d8be9191e453c03585ff029a1084922845f09fe32d42808ce3005e31344088c64a29f1b5c1ca838f057e493a688d25104b6026c5f48c8f072a0e3c2119257196a10a42168cc519a249641608cdf0556323c2f883f7071e0e4c6cf8d11189a0d04671831d16021a643248ce5229e171c3358cdca4b31b5c1ca838f0bfe053415f8658a4af4914928825b191e026c5f492530bfe36c466f82ff186a00ac241819318c949560cf844f0539494e92285ff19be09f47635251a49a026c13448219042267c1a689aaa49b080c2eb918c8a07140c355518d8dae1b548c6524b8dae15442a5867d1979317e8518c5ea4931b243628cd697eb00a40158bf4a48f1b1466552438d8a2fba920c6b724921374653523d88e23b02896ccb319aa3e762ff92448d6b015c36b86d5040649142dc85e1225a3e7435a84ff0daa152c2a786ad0a1944b689686d5189a338c65a8ce1031a1ad4017807d09fe1c6c915ccd11cc2431a896c6d5225a338c65a86b5085a13fc668512d8daa10dc2178cbd0eb632ca313c69d1605097636a912c8137026c211862704b9318e6318cb3084e330a60acc1519563e763628cf8982b1afc915425d982a026c211854b0a9e09742868f4c98c710ac2188cae98c3318c2188c6084bb097404d825907123e7491d84272452137c0ea523b999a48ce35f8c9ca45332f4913c6bf19353e7612c825d07120e3c1f584c30d663e0e65686bf19f9305604d8423182a39ae2808f3c98ab48b46094c2387ca317a60ac2590136108c3ae825d1826026c21182590eba48b412e4c13a452327a608c10d053910066478395071e0b0466f82ab1821097612e824f191e026c21182590802304c15582a919be053460e4c13991e3284626831307260e3c19b8423072a304c0a682c11821304e6478ca1189a0c4c1c9838f066e0e5460a440184ba093c64782591942026c2118395071e0e4c3ae8ce306720c542008c13182b0afc608cca107120e3c6084c13880209741278c8f04b2328404d84230eba338c18a8393071e0ce41ca838924960b04608c3eb18ca0f9457d440184ba093c64782ab0552337c9258c1c81370964127825d071e0e4c92087ef013632846478401189a304419f844b19c60ce491e841e9823026c12e92410fde0964650824f191e100462686d518223074154805b0f1a08b404085e7061e308c6714c1184ba093c12c809b247649043f78ca1191e100462686d70aa2152c101924b19be17c4155822f0fe60c5433e8ce28fe7153c92144018dae01747e083130572179c116923f19bd026e92087ef04b2093c36b92270ff639843f9809b0bda3ad460a8c13188a304402f8e6b18aa1b5c2a8854b0406180c33e92450bba17846238c4f18a6100462484471e2539ae2a5854f0d2e0c54286822f05563e846284c159d6a17b460a8c4518220cfc62a8315045e0aac225814d18a130562f686d7182701747e08f2904620ae46528cab0546491a04dc7f3049e310c12c8c8707260e3c19b854b0a9e304c3018c97182a323428684ef062e3e7404d8b76982b152c1c7844b243a316a609c6d70daa080c2dc85e124651fce1278259244e1fec73087f30bce17b473547f3a4821fbc36a87f318263ad4119830f182a180c611c50b0d69305692087ef057209646118c1524963292611d2410fde0ae40408c23249633d2609c24f04b2321c91387fb1cc2304c9174e6b87260e3c127825918260ce436b86d50a9e080c92285b91912178464a8f91185a06ac28084e498271b5c2a8854b0406180c3ae867d248a111c2ee85e11912322c648840119291fce735824f04b21fcc6094c218d02188436d47f39f0630843f9524b871e09647c1825d0dae1b541c4854b040617fc0a685b9088e177433b83eb0b1a1aca610cf83184249246554c219f060c543648cd898270e4c1c7824f04b20ce400092410fde1b5c1ca924b057e49346098eb50556493c6104c138dae304c156924f1925493604c8afca4970e4c1c7824f04b20ce492092270ff639843f786d7072a1b54101924d045e321c92582c10bfe053483f85b9088e32242ee8c8b1f523242925d24b15f9493612786d70546493464b82ab19ea493e2ff8658a49b09647c19248a4973e0c646854b0136111c6458c5b0b1a15fc0d189a6a4931afc35e8c9e9f07112c7c152418ff2096412792272481491e2fe8658a48b1b5c36a82030bc616e2200c5c508d61002920c25d049e096436b85510a96153c101923b2482338c33e833f24871784272524184ba093c12c8ca10dae) (ReplayFast.packedGroup 6 0x1544248908b091d088e07b9054823b3134647838f0726047465041ff86260f94539410588460bfc0ff809b0082019404e83950aa2080c08280f701ea02ac01282231fc23d32111c09b072a0e2411182270bba0a72082c423020a0bfc0ff86a301360104032809d1602318c0de833f24512c06211809b072a0e2437487679c5e3a2a351c09b0082019404e924d196a1ba48588fd885ff041492682ff196a169692682030bc647bc647809b24a61ba217fc105086a10dc04d82ff0dd2169435f86b724823444665925519ad16962a582030dae15442f1867d01361ba466c925519990bfe36a8cb3082e0bfc65e44178d7e1adc64d8d1119750b2636b85510a96080c65c85e30cfa137467a82358d6e33c20ffc203020a2f8c2f1854b0dae154433e8bf1084649345f4823503fe2f9211ac43117ce137435b8bee83ff026c37485e3072a0e248468c10820b1b5c1ca85510daa152c1c7839304060fdc08285c1085e16948f7867d0b72179c2ff876700a201bc0358065082e2f641a082c917aa2f7c5f88bed063a0ac40ff8b03160208d432486a31e751d9e082842f040616948f784230856109c3b38bdf0daa1b5c2dc85ff0a96154433e8bf117ca2f9c04d838f0726367c5ec8341063a1d6e5f68bdf072a0e3c3ad476784061b5436b85b90bfe179c8f7809b072a15441c9854f00820274112827d0ece06cc0dc81bd022a009480480ab01ea3d346458c49186232742768f148ecf330c66a80f51836323433fc05b1ee51696082842b085e108c2f085dd0b4e17041fb8f131fca0144037807100ca2f645ef8be717d62fbc5ea85ed24b22fb430c82b10b3e496c5f8459f83fe19e418e85a50ece08d2200c09b072a15441c4820301ee0274055829d004a3f841114105a49a108c2cf8be900ca3f9404d924d0b3e2fa421180650082027436b85510daa152c1c78393040647bc33e85b9044e323c67185ff002233142128cd1036606f4626833b19420c5c200401183fe0b9c04e817f07ee0e542a880f501ee307460280ab00b6009433f8105002230d22cfc42d0852108c04d8395071e3314668925b19c6367c626859f1eca323c18e92590f87337c3adc2c1055629822cfd25b071e0e4c7988340833f1b54301875a82933d9482f881c8137067c04d84231e61026e101819f23de178430387c30b3e026c921824d04a23bcc8358149033e094412692430136080c8f785e10b3e1f0c3038ef320d600bc2a5838f19c2313402a807b0e3639848638cd108864874632414980e205246538c4500aa36dc7c286c3194a41bc64f41498d8a314c0a48f250ffe3e143648cf120de335a779cef320d733149238c9c9de7153c6a884e48feb492465386c3193d1f0e2cf819f049a09441018c9b196a47bc2f087c28b3f067c10190cc8137067c101809b0bc247ba04dd243033e0934128809b0406167c3fa860723de49142dd8ef320d618343fd87ff1cc23c949188c9b0292311a835ccb5189a00bc235805520d53bce03886071de61284303807108be1072918c02f1f511fd60cf82030fea43362f191ee8feb43342cf9243033e093491885dd194632dc3fa8f270ff548c60cf820323df1b5c36a91eea19b067c12886d70daa080c66e86072199167e921819f049a094404d86d70daa080c2f392450b3e48c48668cdca463067c128824d2486179c922809b0406167c36b86d5195643362ee85b8995748c4651459f8bce1b5c36a8b490b3e43342dc4b49993632d43e1c6c51975167e2a884a10c42123c2f385950b3e00bc2358ec10f521ebc3c087210c5632ac2f58b49194e33e43e186c909fe335a5a4c687169132ae650807100fe06940c68cd11de631325a4c54f16921a6c27285250f86338c3628caaa487067c126825101361b5c36a820317d22f8430385b90bc2490a8fac4df23e949461c4838f0b160fac359509f8cca3392793ce61213d0c1618282948f871b54793419fa4a21f0c0cf914fa29e32346888c9524b61adc64b525b8daa0bfa8a7c6d70aa2152c10186bd192e19f42f0914ea4af152c10185e30dae154433e8c971a22489635b8c94a29f1b0c64a51458daa451210fcbe508622f9a0cfc09b033e1f0c10f872797de1b0c5f386d50d6e2fc417fc60309fe1aaa10fcd1124a1067e10f87ef0ff21d7c73087c30bda494436a86d3033e0bfc393914f1d8b178c36b85510a96080c76285bf19ae19f435e8cf885ff0bfc393cd11244a1c9c8c7ccbb0d8632ca84fc5c10e4f10bc00742ff8daa1b4c8a7908d0876178c1ca83890a9e0434274829d24ad067e10f87ef0ff21d9479287c30bda49441c482031a220bfc2f1909f1d8a497c0cf8726a25b1adc002509f80ae16f42df925b19d210d47d7843d1d3a302a762cec5086a1832762c6d70aa2152c665867d1d890bfe9288d11043e1fbc3fc87c3244a0bfc8c78435085e32ba17fd2511a22087c3b28f2500ae1f0c17f802f085e01ea17fc6d319761adc6608cbd0b16427c1af86fe843f015c3e1925105fe108c21a8437085e44b46889261043e015c10182b924b21b5c2a8854b19e219f4931c6b719e9498675a82b924ba497c92c8cb8a4bf49546d8525d9992053460c5255809e0e541c49254a4b716f42df8ce9211a332a896c2b922590bfe92886d50da6453c3e182ff24ba1ffc792925b00ae1f0c17f82b91d66)) (q (ReplayFast.packedGroup 6 0xbc2e3846b002300447604027a49a00040828027196e337401785c1006a3244110c5ed18ed00d601382030daa1b5c01a8ce70bfe16e42f08ce9000232dc017924d19ba041404d872502a60a8c60f805300f61c6c38e8e610ee6431c7c882cf0d6e334c61b83dd000a32ac0dd8372806b009c9268cdd040600d464891ef0bc233a43618cd300e2181c21084ff225900d60138cb7249a33742e08001020a4242013c027249a000400784a105fe041404d86d50406422c2ee906b0c6a47bc2ff803508da30146048bfb0b82424201ac2030bba49341108cb4804f003c25082ff01360e541c78203004e32dc24885dd0c8e47bc16080351911009e9268001001e128417f81050daa080c017802719ba1774835863523de179c2ff8c8f19be06ce1558c10804f00040178073249a003c25081b308be04142e08ebb0f4a39843f787fb004e3de428340278002009c64885ed00ae08cc187869f033e0012013c20323de178401341b3801e128417f810501362a0a08ec46b15050006926800f0136000408e81b317d62f8c845850717a617a478b4507801e026c36b86d50406422c2ee85b90bce17fc78b8c0889231b5c36a8203196e32e42ee82358bfe16e20d9c203046a06cc00784a105fe1b541018c1b09221b0c35e8ce919f241ac301863489231b5c2a8854b0406334c66b85dd0d6e19f466c41b38082003c25082ff020a026c2a5838f0726112c19f8507092206cc90e8f6508da30fc5b98c5b063a31b2248c041020a026c2a5838f089606cc90e8c6721162fda08ec001001e128417f809b0dae0e5436a838f0406337465a908b0bba30148f785b908da323c2ff8cdf058200d61558a648003041436b86d50a9e080c01a811d0002337c2ff85b90bc213942a5838f089605348518c64800304142a5838f000232e4248844b029a317a248c2030daa1b5c2ff85b90bc2463a000c04101360e3c1c980011eca1244283c06508960cfc04e81b3037a0cea248c20300021fcc8f74001801e1884250810501361b5c36a82030ce217fc2dc85e10002325424886c319191246032854f089610060dc84ea829306f404e40018bda17fc2de86d70c1a1fec7308fa9000248fc734411d806a1b5c36a820317d22fb42ff85b90bc21c9a01ac6210c8e003c2508670801f0414837800f006a04749268cb517d2171c07b8db70801047692680350292337c65a802f20de003c2e3810501360e541c79067180a124408e872501e60b1208ecca119be0e541c78c8f058217c4155811d101a367c0d28cd0892341bc01a924d0292337c65a810501360e541c78d110ca6338464782c100ae0aac15c8a630ebe110c9154149806a493484f906e806b41bc01a8149197219946604149806a41bc0a4840117da19945f94401820a152c1c784471e5a03d48518c68829300d4837800f0b7a041404d81491a2210046788491192641dc3fd8e610a0d12467b2832f24c5100636b85ff0cb20a8c3298105229e0c5e02b8e68829300d483784010886105c2218609020a026c1c78393194a12446a88149066e31446498a75062e1ad2248c6032471100601a906f0dae1b5410184010bce16e42f08f3b193e1b1461c4401801e16f40828e57001e16f408286d70daa080c30687ff1e4a100466a85ff0b7217843328bd4880304148638f190136326c64f8ca70f460a446174035a0de003c310809b006a0104032844701ea124420091eb044900d683785e9001e16f40828203006a2f8c30687f90fde2024644860700e247bc20e85e10886463a404c2ab1d65194e04d854b0a9e181c7b28071075e0cbc20e84210886143201ac1051f0a1fe440487fb1cc241bc2f4800f0c32026c1ca838f0a9e141c7818eb717ae194c14880350886139275bc2a305561c945ef4e7d950a00d632386511e620b0453140119d9a4852007c10501361b5c36a8203249a003c65a8cdd2116177460291ef0b7200d464785e70bfe337c1558c1117d2010403284470022089a608c0571fdd003e36b86d50406003c2ff85b90bba199467744179e624962013cce90d6e496c002400f882e003c0138ce7097641aa013c1051f0a1fec7308027182200bc01a8beb01ee301a608c027020a026c60882250bc23ccc6744c118712012c02381d8804f041404d8e7d20d6009c8474417840608d665b85dd0443105c925400f820a1b5c2a8854b0406003c91b8f850bba47bc33e923519ea344411a400f8ff21fbc3fd8e61020a026c36b85510a96080c0078ce72116177460491ef0cfa00d46498cf51e5231446cf8cd50f463ccc608400f8ff639842e08105072a1b541c482030442180c31a829d01ee003c5f542218ff21fbc83c809b072a1b541c4854b071e153c10187250c0e3d9403891ef0c6a08847988421053a3adc221816b0a1941e61ca8389071e0b0483c866b053a324407b82ab1d662faa83cc105013632641558eb314c6111c5f9506fa49a331482f924d198a1b5c2a8854b0406178433e8d11247541ae36b86d323b9417e6658ff58d6e1b0c666925b19853f9620b8cbc9edf00d491e4f3b8d861b246534ef3866e3fd275fd21d18dd181636a860520f136de8338c0498a70ce475f42e980960ba261ccc1b19ad30c635b8cfa9837026c1489142982333c41488c3897ab33047a38cfa960303cc0eb4491872a0e247b742ff8136) (ReplayFast.packedGroup 6 0x3f7c60742c99982000464282c919ca10bc2138bf3199e3cb467b80f7181e3dec3038c9906770aac06042c980023214660803b0496336c3f88c5704ba2fcc2148ccf1f7e19a46128cef0ca61d64792800d031231ba12ec5f90496336c01a854f00ca097c0dc8f2109d5092e0288cfd0a960e3c1c9854f0a1e092c660825d18ae1434277881d19320d0418e8b77085610b467280b117e509760288cfd0d7a401c672424b80a2092c2fc825d19f9092e0288cfd0496097635e8ce484971b5c36a85d51db21072028c54b071e1d7475f805119ca496c66d86031a8a1b5c36a80651db22fcc2ea842d1981014630180511ef62fca028c75d18ae00d492d8cdb000232140168055031e10dc03e87190fde18148a28c99061e466a01ac035195a014412e8cfd0d761b0467d8cab19b5014665680010daa0e24369839319ca0b243628f8319b633ec35685a7067d00d6200881d006a33941648f8309fe336a01ac401040a47bc3038051195a0004642803517e600b41c783930ba6175467d8cc100161d643d690c719b6092c20f833a88030e3c1c983390eba0cda028c38f07260144038806f066d01460388051228a33f2028c06f195a0004642803517e600b464c805101021d947928c57031a01da01ac06514f200d4629854f1956140c3d382570801140e36a838f07260ce419b85f70a0532ae00086d507121b4c1c98caa98a700d453c800107121b54369839318a632ae655917298a7097467e8cad0d7633ea19fccab1e0100d653c833f006929e653c8f31193129e6629838f072608ac19b914518ae08ac66d8001195a152c2a78cfd0a1a13bc40d826314f1314e66d8cad0eba1b0467e4113871e0e4c34b8c52821f043c7c781129ccf0e441c3830681830a1483240b9817203024acc0bd1ccd255e7b7895906a6255a7b7c35506ae29b279dc5dd20f53cd66eb8e131b513cce1cd920488a70d742294f03868645fa766c0e910a13b261cd835107cd3b161ce905c9d77125c752474d87b61d3218cc319055a3a9275bc5750b49395e1e88e569c030f4c7264dcb9c020aac6e54ea381860a5a73dc6bf202d396628f85809caf0d648004e279ca2144c73d4df99cc24012388c7110dc136de28f85829b570d7c7134d1180020a1c0014c39872a30e2678ce45051932ae27083068eb70e9c3ad4ca7850e3962651c5c100763cd263bc0cf1bf1169607485a498cf46b470e4c5fa026138456a4c3980020a6261bc001072a0e2414c4c1f8f6e1f9a60dc4e11b1d11f623e83e6982712942c24c0d8982025c0804bfd8b022fde6d687e297eb1f842c34bd58c7a150a5b9c0011fb92d2606180fe951f030c71d4a8386a61a1c1cf8e511dda20ac1bc90d894cb43747ea480d818a36fa3f9ce451c391ea6715905c8f4b0d941f947a3818a076238ec3c30e391d9e1dc81d88eb70d646d547278d3a3aa238ec39b23264652374c4a520891afe75185808d6b0b548db46a3878e46d233ec4690811194e14390948b4b0f6c0f64507905a375a282c3c307cd124601e90e489171704244c42f1f390cae1958ec888af018c282445580a610d403d43fd80aa00b40c6807c86e717244018e890c5a084c36c82e70d290cbe02b8faf1d9a0412185c3ab19d90bfe1d590c28467383c8d341c588da4202082c5c71edd026e2e49222804f0714000c105004e08cc6618001248a026c7ec830b193a0c0466586c30d720bfa185c6c10d920bfe66685f719890b2665686c919c908ce04d80010dd208cc2608e8a84670e541c4848b09120a72082c105013600047ec8389072647d2082c0270002026c3748395071249540828cc508aa1d9a082c233004e026c00086e924aa33347ec83010d6e332a013c00101363f64374804f07120e4c2508027020a115c26e84df1d160c2c0de809d00be031c07f4105820a08ce0008603248906ce66986c91945041608281b3245a041460981b3804e00042f1809b0a9e08ca082c02700020ff422086a2804f00041b985a5040600042f191ef004e495c00092450bfe026c7ec83730406178c2a586d70aa219f4013830105fe12842f386e904fa0ff40828057065e01ec79287ff1d8a3dcc1644027800249142f1809b0dae15442a5838f0726080c0138be123de19f42ff8bdf06722fc418a875a804f000492286070002169417f809b0922422c3048001248a179c04d86e904fa178c08286d70aa2152c101867d0bfe009c2838ca50366321a283d22f00ae1afc7b98cf48923026c00086e904fa491464885ff00ae3dcc673437389420bfc04d8beb2116040a197c6090002178c04d802b004e422c0028c370d7e0ba465140278002178c04d802917ea0ba401342ff813600043748621072a0e2414e80010136030c374423387ea003a01acf8319c9009e6028c0d0d7e2ff2007c2e909d10006101803523de16ec0388607004e49340008073001e12840828233196a00bc2358ec10f5e1c84798842108be1404626805500f206246324233806a026c39282a3004e000400784a105fe0414369823324621ebc39087a90ee611ac01782cf151e01fc7bb83178a3e07d49054233840600d48f785e1249a2d2401a809b1eca0cbc7f24035804e4934000800f020a00d42de82331912015c18b87f7249d08ce0078027020a00049268035246239843fd9077229e48d201accb5191e))) (q (q (ReplayFast.packedGroup 6 0x463d8be9180a337c64782851d8d028e000839507120a5c74e8c3880a301dc000805118f6331465a80a304fa06d45f484290b42015c7988c8e836b0e541c48001052e09f463d85cf00760c7464782150ea21fbc2a5838f01e2319460e90a30f1a10942f98cd124b6338a051c07700a232d466281fd014610a45f4806507121b4c20e91c720e9028e03b8051196a000463d85cf007633140fe86d70daa1b4c2a780a3036a191423490050f5e1c3c10b82e70d2a13920dac54f20b5028e2a5838f18ca046c0da838f0a96319490e800118f6028c0de84691bf21f020dec0a308d212bc2bc91ec81471b4c83a841e80a307f401a8001046a000c65785cf0cba3324028800100061974664833f195e173c01d838f0726318c217925b17ca01940de846f0666085c60082e7007a027407882531832322c7a68fc30a020f74051446f8002000c2e7803b0dae1b4c3ac87ad1fea332c2ec867d0c890cfe0008003195e00ec1ca838904fa0a5c3ef87551d121dcc3fd8f85085e2f9418e8c8b05560b3211ac1fd006a08d4237865d084e0cfc2cf854b071e169c634433f867e17a421380011e2e2fe4000854b071e31642d3c0f121450cfe2f48427067d167e0008c7f038a3022237c03503fa08d401a80771e6211ba028c0511f0911be2138001072a0e3c132846f0cba39f4649446f884e17040008395071e19741608a63055631fc5f6803b044108d60008c750b8608d41428bff1e6232242378be30a0710d4277c02d044111be644800118ea170c237922101e2305a237cc8918c603c460b8fc307ba1acc2918f4c863b00f41c9854f040a094c22b8063036204548044235846a2f8c32e8f311972000463a8c89055619fc0608c1701e22ffa11ac00118ea10d401687df0cba3a2465c87fb042717a415b41fd80ee00d400083950aa20e243698299091e08d46578c75196a32dc0fe85c9050e084c56c8ad3115e295c311846f17fe0c741328be30c0a00b465e87df0bd61a64839431d84a613ba109c2130b4e32d465784351ef62f8a109ccb5000231d465b82870b9232bc36a86d30a0610d4631831d17c632ec032869505ce084c3aa877305a20f7435985231d4e19c2281ccb5000231d465b82870b9232bc2a8848f072a0e2414c86d70daa2b4c4568a5708de19c42dc921f17fe3b5c277c0f11912488460b431d98c6496c35b8cbc846b1544247807700020c7427785e50a0608d482f823500021b5c36a846b084e10044888671190216e42fe86b7190508d6000839507120a6436b86d518f63314143846b116208d433845038aa2123c000839507120a6436b86d50bce16e42818c7b198a0a1c23588b08a0708142f585ed0b3e322c235891089df01dc18e8551091e00041ca83890532140c27785eb0bda167c2dd846b15a60a1c641860518e116ee66686051915167e2138c6324b63332281c68100020e541c4829900ee0d0c2a5838f18f63314143846b15a6109433886d10c8e053440981ed105a38744f644ef8b8e15442478001072a0e2414c84ef084e318c21780031a222f9401d87df00ca06f43a887550fde1e042818471180203c401e8c19013a1e341298c8a8a07344452c862f04a649743c68c8a89df171c0008401000611ac7cc860c8803171c01d82870c710c760008cc718fa33742e78427063a17ac2f680050c0a324219fc5cf063b3ab4028c0510ff501de798807685930a245fc4077806a198433685f90a9e01dc1648e971e421392164c07700020e541c4838f04be199c1608299063a2fb466a8cc9059210cc45684ee863b0004200831d18f232345f3833f19a51006000800319161004663431d80020c745ef8bdd17d610061558287114213ba18ec00108660c746488c7d06e70aac2f880571f9e485a18ec4ef000222b44648287055631c203bc395071e496c200825f05820e4c1c787f106821b542a58503063a322c6498c5b18862f7c90e8055005a0624214807719121c6c2ea84df1d12199c6168c910b9a1864143837319290c762cf831d18da33d45f8802d0312120a2cfc7f10a960e3c6288c3f18922f6490e802d0852120c623819309be309a18ec31d17da31a401688108a070e4c1c78341000231fc6388c8318820c76155831d118a13be309918c8803496c1c9838f0fe20d042fc8001072a0e2474b86671e42185c87382990b76100463f8c7118fa320c6208c7519020aac2f8861900ba0fdc2cf44018aa2123c1c9838f068210046458c9719223224143846b0d3e2af2200c40104ba017418e800519ea0a1c7b9425d98a20974627440194c2294c15582c8867f0a1c76342c9800231fc1438ce684bb0aac1438a4e8497194454240519cc23ef201ac05119fa00d436b86d5071e0e4c1258cdb04ba0b2467285f90fe2175426f8ff918ae3ed476c85b9187a097c64c834110362fcc18e81830a4e2132164c24b19b609740288cfd09ba30c212ec25d17e60b240008c851982173c01d824b19b60cfc67287f118ae015403d85a10e360a1c7308cef1d8211a41258cdb006a1b5c36985d11f6a196c3228c9919ee09f47b9433f84ba2fcc1648001190a33042e7803b0496336c0288cfd0bd608847568c990ffe2074792850100f6015462b425d8592330412e8ce5067e333c0008c850a960e3c0e28c0f01e2428c637433f8002321479680f719ee) (ReplayFast.packedGroup 6 0x10a48a3407780ca1cd2028c04b07bd00d67678e2c801700d4028807700163cc404092511cd60e3c1c98337033e044c26e81b5199a109c65e41b5836a109c91941b589ba489a089c38f07260cdc0cf8c1481033cc403b860900a2000413181b501020144798854b071e0e4c62d8c5d03da044c4ed8837079e15bc3a281e1027a3bca089c0511e6206d4040854b071e316c62e81ed022642ec4ed41b58102014403b8f310016143c30480010da606d41338a8b03fa2a242ab8c5b17b6316462e80570b86044c8f98e6883fb014403b8f310c1200040da8267019e0204005838f18b62f6c62e81131bfa31b44ed823312b61b140cc8c6b09c230a20dcc5570ac21c420dac05100ee3cc4005860900020e5436a83890da60e4c02f826303720c1c53781ff0d2a176414c821714ad020679880770c12014400082631122152c1c7811b227248741c4808103a906ce016805500f90476283881e80173cc403b860900a200d4000839507120e4c0da82670366087c08e81fd0016092c5ee8be717de10ac5f185df09c619ac086830717ae2fac5e9829f0445092e00083950aa20e242a583930a9e10dc2178c7919ae32cc2ef84e30cd604341838c3319a60a7c601822385da0a2c52841fd993e10dc5f0411d97be10dc646400b80020e4c1c4868106121824133838f00162f74177811d0eba0cdc5ec831314d5002e000839307121a04184843718f200b4111800b03fa1d443ae87ef1f4a312a0d9c07700a200040da86d3006a0e241c98c550fea06cc27183071dfd06ce00081b30d922f9c63c8c8d0b8613ba0d9c001193e31cc5f08c87193617b402b90990802329432e81b2836b01dc3048051006a00041c4838f0726098c17881b51ec60c1c1258c5918b63174614875d05da0ce48388c6c8497014400080770c12098c01a82f1036a3d8c1c7838907d60b2412e83e504950976000839307120c1c1c786d30a9e29cc536833904ba07fa164c38900020e4c0288307071e0fac03b82f3059229b2179c34d0497327c218842b0496327402184bb067506d61c7838907d6000430482630a960e4c19b81eb05e60c5418e8c9f190e3114218805d193a03dc332866b036a3dcc652431d87ca0cfc18e8313189610c4624433f80020e541c4866b05320cfc52a43158a9629cc4ec81f3175e29ea179c38f07260cdc000860904c60e541c48c61187e316c62e80f70cd60c4c14b81b514a50bc61c78051000201dc30482630a960e4c1788f63066e487453a8c3f18b60c4c62e42f180a200041c48393060e29bc164c1ff0daa1b4c2a786950bbe139a12eceff09cd088e64f82ef19ad07f61c9838f0672327c646907119b104765f88be1071e0e4c1118bde80ef01dc028803500021b5c1ca85510daa0e24369825d05e245cc164866d0cce0a6417981fd062a07fc26f848f023a000c64e82ef1995047608e84170852326c1778cba882f1b4c5458a570d0e0a1c674411d800231d463e842902390c56000839507120a645378a51037a10a418a82871d2e31d218ace97196d0bce8e8913283fb00045f08bdd03fa3ae45f742c980a2153c36986d505e245cc16485d509c90bc61c4839323ae0b268c685b123e109767be80768497308c64d4235869645a20ffc00103fe31cc64082f1185507fe61d82ef05e630ba03bc051006a000403b8f3104c50206085895903ad01de040800118f632841c4838f072608d403b82ed186a3d8c6268f3118ca0fac647833703fd08d6032800119420e241c78393060e00fc7b1809d189a39047988c65191e44ec0ff40778daa0e3c1c98f3100ee323c650838f0726338c111c33920e102060008c7b19422fa4016823519c2002c3a887ef1e622fa46508c8f00ae02041118ce2846b00041358be91942092c66282351e62323c111811319c5092e1c7839304963cc41118338849700041358ca11eca088c6478ce3062a00041358395071e08ac33287c2846b10cc2148cd109ba32d2111c6d5071e0e4c03bc75d0c060cdc3564051806a01dc02882350496088c5f4424b9e62323c02b80730002099463d802d072a0e3c20b82c119be0aac2f8848314c61484668858b0d660f747a9423580a201dc01a80011e6211bc039826504ba19941ca838f0582298c11a824b192508d60008057046a0aac63f85991c91097621784af0b16199433586b307ba0e541c782c124b609741648c9684bb00041ca8389053217b428182ab19ea31fc6348d9f005a204412e450380ae3d4a257c437000231e46468057082e33547b982870cd6334a237c03500ee0144798841708de0e541c782c100020e245ef826517da0aac335829903fa293a237c22300a10cfe07b81b48593322426e9224843f087c21a8437198505261298148814747143cc405180a2028c74e90548147028c032807705910cee2a78f6c863b322c2188c8c85933c2c33842358aa2152c2a782a91d19085e07881b483fb00045ee828717d5028e01a8077014601420decd11198d028e0518671029a04020dac001036a0b2463e41b5850e0a1460340a38146000436b86d50da6176c74e86450cba347c13281b5037a000c6008cc90676322a0dec395071e0b040de800117be31c464991e517f506f600085ed037a07f45ee8c7f17f210d41558029182107f62e182850a062f4a0deca57149e10d41558bec836b)) (q (ReplayFast.packedGroup 6 0x62430940b3868602cc257884081670d5c00588a8806700cc05982148c270c1c433460580ba0ae46cb8f291b2117de770800a8bd70d1416a919686070c0c1b745e5869a22322e9c65f0585172680c8796871f0d6c1c745bb8a62167a2d3c1ef21ed16863cb8e15105a0c1a2cfc4c31dc5153e2ab81f30a070e7c1a987a91ca113be72e920287d31fac2c643e5850a3fa21b5c55722350d9e28f8f42860f42248b18e1c84132104453908310cd06ee45e82cb11a1068670c9022832b158c28f818b8aae160a0c4c205040e0f6c0ca402387360e74452400b8b6e002c1e885b10d5a06840c483d307aa0eec102801d0046062c1b2836702ea21942b78889107e1a7c0a18d5305520aac3b5418b8406002c1c181890412062a0d0c18900160f441c18209040622341b2818b82760c1a0c4c00b07a2062c446836b0016062c1e983d511122194443888b039615bc1d281888317002c1e883d309de231446c88a707ca0dac36c81bb0b5616dc34a81a107d2467c0d082030cce140c1aa818b1099140e6d282871ba906861d28205040637340d082ab0fe61b72277c36b0db206ec00583d307a216c42d585b70d5a1a5427788c306921a7c6ec83e91c0513be2d585b706d61b6434a81bb001616dc1e885b10d5a081434f8e031b960fa4330919e88df155c8fc43e586d606ec00583d307a20f541dd886710da21c443582d504de0e940c5883b068e0f9434f846e87cb207c3718dd310f10dae0dd800b07a60f441ea83bb07ca219c441886d10e221ac13782d5074221941b5883b068e1a7c2378779222d11be41687830f160c8429f846e86d70dac81f43e58376002c1e983e511422354277818b111113be1e883d3118a230c16a83bb108a050c1a384ef0f0a1d0a277c3d107a623141a382d507421dec88b43e580160f441f284ef0a06153c79a88f48a9f008c1e8801d07aa05d42db85b10d5a0eec2a788490d3e050c6a7454f83960b548d991b51081140e0c584ef00160f44281888c831702540c5450380160eec44581cb0a9d13be00583bb0ade0f9439f81e307a616d42d882050cb235921f2c5030396002c1e983d107aa0eec1f2859f09de16dc2d886ad0b6a007401086fb0ea6196407785a111ea23dc32880d70d3a34da2d0c1cb05aa46cc45a85511171167e47688d90df61d4c47188e50aa3194406b876c87cb0f9447481f11f3621221f2c1cb00160f441dd83e50b3e1d5c2a8459f80160f441dd83e9095e1546446854f85aa46cc44344ef9182468448043e583960f948d084ee8a0715bc00583d1077620c428188d90d3e1bd432888e28a07002c1e883bb0a06153c2a89035120115463c288310ade1a7c37a91230ca2215a2a7c00b07a2153c418856f00160eec3fe454f92021bec3ab888c8a073e6c3c2883107ca46c480b885c89df22f40f8884087cb23f40f8884c837b0ab41558d32837706ec34086f9202506ee005841b0376374c8e941bb87aa0f441e98dd30b6e16c435681bb037a18a400286870d3e23620dec68711bd06ee4768883120223541d081cb0ade06261378d2c80170f9436983890aa2392c277850307d6002c0c485a1037612cc49284c1037a129449641bb9c960f9436985a111da16ac2db869509de0e241f8859f00160fac1a185510a9e474c3358eb1091a13ac2728417037614941af88611266483448045a187ca392c2d585b70da61a54277838907e2140c2cf868707d606242ab83a5001615442a785610b4e474c33585a11d61169e34383a5001615442d3862911be12ce25990de8b4f1a1c36986e1103e20b420b881706be23622d0c205040e18848e9865d0dc21234160881f09ca230c4168525225623922cfc00b08461b4c1028203190232541428287181633a48e9866708d212346708cbb0bda328a0c4c5ab0b6e1b4c34a85b1031222641af86ad11fa1a7c67c450387ca002c2a581a289df392c2d585b707ca1b4c34a841b19f61bf472583e50da6221c460800b114a22f42ab85610c2a39448cf881f06be20b440b88a6834712fc78341a1850e36f20cac0e9057d064e6d182851a55062e1028203212d06264748687126d05de0bb81970342068c681417782ee344c0ca8d0482ef05dc0c98d468303062c0c08189032634f20c0c18b1a0a0604684418b832e06840c58cfe895f02548e8448f9c563b22237c2ab0de9100636984008837229434388c0882f222c343889c88030ee471e433787060cda1f2c3ab1c790c8e16a8322853f0f5c13882c5076a0e5c17082e320120a7a1c9c5f91f0d0e3e11b8e98867f052c1a486a1078e388a19dd08503c109261278248848b09141614327828a1454159431d87b603a40f343159c2e36a2188c35720b90c2628a858285e70e9431481b885df0eac0eb82ef03a90bc60f6913921850bbe90c82331fa50bb63d58f60853f09c414f42c984e239b414fc2bf1c763cec14b429383521ce41f3428f8ae63bec04f81ea851738546d44267878642aa12ec68706a64822125c4bf0b25024e1478293072d02260498089004900460178429002108ce0528045013d088e2168f18843f07b410bc38303ad08062b983b903aa075c8298efb03d6029404f41ff864e186c34586448367060c0d941fd80d6106a0daceb51da20032084c109062208043998150833f12546d880028227187405384668103) (q (ReplayFast.packedGroup 6 0x19746ce402781b2364c01b8d5f0bd2061479287ff036a361421a860d0b7e009c6cd824d1ae61b2426e8d8c836b013c2278d8d0d861b246cd8d73049a0c020c2c0d91b2600dc6af8d43013642346c2409b886a3cdc03f8d4f03320ebc6b94037820e34bc06c8d931a8600dc00885c31ace0614687809b000a176c0da87fb1d120ccc3ef85cd1a4a09f46cd848d01e607fc6c2871f1b2d082e0798d24836b00446b38d930c0e06c40da8607057a06ce30d86588137343c0088d671b2600dc105809b0eb23a2479287fb0c0e06c415b81b30bd2353c6cb815320fa198a0d8c4231e2506160088d6700d23e5a083c1b1020e110468741078362108c0838d5f0022359c06c8d931a8600dc0298d310b32061438d8f251a4a001474487ff0bb612343ef85cd04fa366c0ff81b58426365a0d8c1071abe004406d418581b2364c0838d5f1a8600dc04d87591e4a00446b38d311e6e10dc6a78fdb1b19041e0678d43020e00ac68781b50309041e0838d0f036206d612780268363041c68780cf030b359c15480d91b26178c0278077088217fc74582c3036235cc0c28757088239aa0c2cd731ace03646c98d431a9e0cf40c283130d8a25f46cd84dd038506c603282590362089411391e31dbe0bf471741078bc6013c06c8d931a8631b408381990306066c6b98d4f1b1a0ebc6b38eb50eca3c9422a92151b0a108c26a84fd1e79041e0da8d67020e009c21e824d0e963632083c1b501b73cc46b340d99a861da469784591a1e00ac06d8d670022357c0278e9300de353c0c181070e023cdc6b9871b04b63a3c40091828183004406d8d668067110429381fc8023004468780331af611646c980d91a5e41fc6cb82ab01e2030469240d98022343c0198d7b08b2364c22082a91d6a03043b08d250ee63a741668287000900ce0088d0f006634bc06c80f51b0903660198d2f0022343c06c81c50ed903660088d0f00ca108c2138e831b2500ce0088d0f00ca00cc6c28f9f1ece364a019c0111a1e00cc050c0f71a4900ce02d85cf0022343c142814f01421d4401987ef08da0ae46c2802d8d6e365a008c02d083e35ec21f8d930bf2004421684291b1a36146a88fbf1a9e34bc20c80d91a49004621f8d93083e35ec2e7802d00ae3eac69284191a5e3efc6c283730022365c235861e887f107c6bd85cf005a122220fc02d00ae107c6c985c3087e0ae475a8d971a5e05342118220887f00b43af87ef1d121e34199809b0846349474e8004883f00b402b843f083e114469782a91a621c6c38c8e890fde026c11880050b2a3a747f68d2488a305341b98d96883f107c6c6843308a2361220fc43f0bf200b426f841f1a86353c79b81830e36120c7448d970136187e32d800488330aa420c809b000a187c6c9865b0cd2365c6c2842906e5187e02b842f1d661fbc3c644198552015c63687510eb21fbc79282b9046234c46cb85e7084610b42148d8d1b0a187c397841881b300ec154814f014203643a844519f7e116422880f88f1b00b438c807a8f031fbc0788eb51a5d1db60788d248ed73b447e6471f8bd2081421a8fbb0c1a01543ff8d4f1e4a08cc03f8d4303361c7c2808d8c8ebb1b146b947578d9236323a5c6c91ae51d0e0cd818f1a8608cc6a744778c5211da30fc0a70902187a39cc5570d0e2054728463b87721baa10bc21703cd1356208847f09aa154a180c3010e95001e01780071fee1c6c03e400f87ea0964007429f87ae415c13882bf048218ec14f45a18b42417239acfd9092918ee1eb8271057e39b436a86d7186e18ec76b42c987ae09c415f82410da60edc164918520110b261db86d307ae09c46e082c88e67446c35c91e88e2318f425d92128e1f159c8ff46bda1623c8a049c0010125115e2b0902680a30004028440980721022200c34724190f7e00083de84031004100425384a6115a243c56f2401044e24381128d6f111c79646b3869245e233fc3b123bd19f60f991c28c730f1c891462f894e188e28e85868c27129c2c345b587a220122d0d17f0f2d12be80887e088fb09c470d441b88fa160a145c28b0fc10f8e063910e87c306f469c82a91b91085628f81b8802f005c104c207040606ee1da8ea2802f005c44340b38b424172011c205040e0b0415f864718ed005e00588a90166005c01188a1041221040f781f510ce06ec2b984c31dc6164428786f71b6a22e434e912b10661c4c725841b0d99082600588a9002e0f841f18023114212bc1b18369114a081445382d50b6a16c42db88b50d5a196434f8dd70ca233cc6e38839054a1e4a011c0170166002c4548023114e062443381f303de22f44208e25114a0b5426191b92096033c7d988b88047008c0c488668047002c45481ef10820d8c25740178166081410380171aea467c6b084af0cc235c415588a103120b041eb8208802f02cc00588a9040e005c453835b004608540d78189019e219c45a83c120ba15b48794215802e229c1ad88a5001622a401180b311420efc1f387971c2a20b438e88b916f6219c010d0bd2111005e10a800b061e0dbc00b88a1061e16d42d882050b6e1ab434f8d67055619646cb4017861e16c400b8207003a16dc01082090d5a1a7c1ed8c6d21d9085600588a906c60da44538023114a002c454921b0f2e20b470a82d5077a02cc10a88a106fb1a7c1be4215840a) (ReplayFast.packedGroup 6 0xac3ff8f251a6234bc3fd8e61006604141054033800a0024687800f1af600ac3fd8e61001a110c6c690c71b36176401587fb1cc2003c6bd80071b2617044118d430012343c01787ff1e4a34c46978e89004e359c102807f04461d0c6b98d2500ee053c6af402b805636340138d67000e364c0078d7b1f0a365c30080091a1e00bc006844300e23614019807b0e36398474f8d25020201c430082bd0cc602942108b7b01dd00d603d803380aa10842808d4e8057001c6c9800f1af63e146cb80271ace0024687802b000a1b246b9803300a601546978d4f065a198a019c0071b261b0c6cd86c91ae6009c6b380091a1e003c6bd84db1a8600cc6af85e100ed00ce1438fe88057001c0078009001a143c32f845e804f001c6c980091a1e003c6bd802f0915002600680071b26009c6b380111abe00246c2845d005500260048005004e359c0088d5f0406001c6c985ed001e35ec78b8f9f1a4a34bc052829500ca19fa004c0071b26009c6b385ed001e00246bd4027801a001c6c9800f1af6018c01a85e7088e112c6c28d8d006600dc002846b194e357c1278b730bc2009a01bc0071b2600d42f48184806b003c6bd80071b2600d42e08ef90c1900d60038d93001e35ec01c803b1a86357c12782911b361d741fa8d9b001a001c6c9844b006d00360068d0f001e35ec0038d931e4e1fec38d800f1af60034687802f000e364c7c28d311b2e05346974033800e364c0078d7b007a010469283e51abd003600680da805b0b84810400d800e364c2f6800f1af600b4697800d01ea349478b8d84805b003c6bd80071b2617047cf805b1b0a1fdc016400d800e364c0078d7b01ee03c46c28f9f1a5d00262e0860d0ff639840828d250f021fe2003c0071f96343a003c0071ace003c6bd800d1ae600242168d8d0022357c2eb87288013003c6bd80071ace00cc03c8d430012015c01a85c70c3d01e60068d73000e359c2d1809a8013365c019800d1ae6001c6b380570012357c2d18d430ed634a2027c7ef1f9900ce0038d67013600cc6a7800d1ae6001c6b38057001e35ec01785a304b6350c0c1807d0e361c6473087ef1f223f346cd8d9722e2196c692832f000900ce3f88d8c801b001c6b38057001e35ec0178033001a1d7c3b28e611e4a41b403e8d8d0332350c2708f471b3500ce0078d7b005e001c6b3842d085236346c287f11f7e00cc6a7400d800e359c02b800f1af600bc83480091abe001c6b38057001e35ec017804f1a9e1fc40378d8d1d0a431c6c28d9b00f216542e38231001a001203cc00f1af63b04411846b08da350c00283051a49013e0038d67001e35ec0178fc10b3a17c47608d970cb600142358d851f7e00ce3808d2e801b001c6b3865b226900260198007801e35ec003825704a209546878d5f1ae600bc004842d085236346c287f11f7e353c697818d001a1c6c74481508013003c6bd800704a2357c0a980091a86003c6bd800704ae343c01782551ae609446af82051a620ff46978d4f1f7e08cc0278d848013003c6bd800704ae343c01782551ae609446af81991fc61d64792800d1a5e3efc6c284290011001e04080c11a1e003c6bd80071a8600e40588d2f00f21ebc390800c80f301e406c8669000903660608d0f016234bc02980790102001c6a185fb001e35ec2e38e2d1b1a116c7908d9b08121c8c2388d5f1a4a011c03883de81633efc03cc0c11a1e003c6bd80071a86361421480791ae600246af80b100d20ca41ef40b18182040203cc0c11a1e1cc46a78055001e35ec2148081000e350c01c80790e3639847c88d9b016234948b880d88163003c19a8d7a8103030468780071a8606640c18d730e62353a003c00709da02040588d0e8103041c6c2800f1af600bc21481a51a9e01540408d5f0b460a446b98d9b031a172c03c871b1cc23b04235846d000a424c6924081820e36140d28d4f00aa003c6bd8429005e01ec38d8e61010200143338d9c834b001c27685fb00da10820a9cff70e35041e222800709da2072003c107000d05460078d7b0cd2194c00241078cda3672003c725000e041c687844d04a5041e6c2800f1af6001c2d18d5f0b9e1cc46a785fb18da015421481071a5e438c15a832b1f56073c692410780e601460678100800f3cc40608d0f1ae608140078d7b0846112422280711eca36346c28051061e06946af8107038a349411182330e32353c7a58055000e0542083c00f1af6173c68781a51a5e014c0ee40d989b2357a060c44d1e61013e0e28d24801f003c0278d9309be03046af85a31b1a35cc27186c71b35030602780c11b25026e0088d5e80ef0934174404f801e137c00784e31b3600de3618d8c806700446b3402b9b1a1d2c1fa80278d86366a007c027006e357c2f181071a5e03646c98d43088200ac7a68d8d0992003c3a5402b80ee181c6b384410bce017c027803303fa0274276850104b2353c78a8d72804f00dc6af81071a5e03646c98d4318da343c01580270136108c21a84371d1636146c6847f0e5e07f204dcd0f1ace015c6c982210b7a01ec00287190fde20247598d97054617fc0d9402781b2364c0a98d970bd2009c00285bd006e357c0838d2f1a86181c0d881b50c1a36143ff8f250135054e06c8d93006e357c0838d2f02a609346b9814d087a1d5a0dac43b1e25009e01381859b2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7bc18087e90806233416588ba861b044c08743058ade1f1a128c50f04a20c34291830105fa0ca41ec83048653096c1e182011c9624d44738559091e394201cc30f00710c4e3578004861b143c29583010ae63884182c6af000a0bbc34f88f886030bbc43f42518ade143c298852305fa09441ab82ff206a24d217fc1cb07f60fe42ac854505510bf6177885a85e31884340863a84a315a412887072375096e28c82ee80a30ad41788051110a096c1e184bf00a2100c006886910fe40ac17788310a32386441e828d207621ea178c02304b60f0c25f8051001a3d1443f850f05790bbe1e182bc80731abc01c42bd87f61a7481585670e550ae66eb856b1a45088e11187cd09e5096e15c8051057a061444286fb04b50af602882b907ee0fe415e84031cb6374c43480ad10f61564174c28d0c520b2641387b708f50af60c282b980a221cc15ac4bf0ae63c1a14ac6810dc21884867424b96662482028c52f04961bdc02841a38dee164a0c6ce09109d014612d8051031a0a3c02a8934832315a48dd85190e821f3c128418d8ade1bf40c640558a32088402a418d80a2068c1cf852f0396063411185590322051414a828f12410a56258840b0a9203147314191878207bc15a418d878207bc297873f0f3207841548191031a0fdc14a41a38a5e0f3c25f84030b1a003445585491216068c418902a8347386414681a3120d0ad61ab833a852b0a546bc42a9873e417214ac4411a1901560e583fb07f215a428c878f0f9a0942028c0510a5e015425e85930dfa213c297812f0ade072c2c682950a8e403c8b08831120e156411142a19f36215212dc52f049501562b7805104b612f429782990ab200342c6854705520a843108ec3103e20b4807805510b50a862a484bd05420ad202ac05512410a862a484bd078214bc1fd84b305421a74815812f10661f3c27c813d056f025c0e042b5a1be2152154c6811e1a456c42a429983960fec1fc87c70f1e207c418911b0d7242ea0d1c0c51d610146431892f034615c449a852f097e025c02883cf201e20d438a88370e8a15b41fc849f03ca194409e88d703820404148c0e301ce01fa12dc29104b60a3c49a429184b60a4429782990ab612f42c64299897e0a642ac8055054336d44904299897e072c1fd83f90f8a20a47288db51c4a239a14acf9b1b6a242a148c25b10b60a3e2b881a284d30e7c88d86bb20b908861298220849f1e3c127425b8ad20fec12bc69d04a613c212acb33120d094e3e78833201d09461fd814509e5093e3e680888493147c4d742338d021b42118d16b0d2643aa116c2db1ffe0c341ad8dfa844f09c41c282e1053238ec0238024844b0f5c11b82c101660e441a190b880433854416802084470fe41fd878e844314e429b80898d3a13c202ac40b0a6604bc86b80551f121334265809b01760224109c60f08bd082e3288d9484130ed45474207869a0d3c1a4898e840b0e7c719911a815705b47d380aa840715cc08381ea83ff155c6d9901683bb0f0c1cf920b0aae0f9c36086c71aaa47a20e2c5610b09043e0878552836b19446d741b381d20b0a02dc2a900b608b20d8c5d90c3a01da005c00b0591069600582328113002c044419980160a3a0c4c00b05e1061600582ee82db002c4ac40b9801602e204fc00b013d054e00582fe82a3002c877414f80164752099c00b21f5041e005816c820b002c15040eb801603aa07ac00b218503c6005863481b7002c84e40d980164142060c00b026502c600586908143002c2c4409b801618ca040c00b0d1901fe0058e6e80fb002c804407b80163bc203cc00b1d5501de00585b8804b002c012405783e2483a02ac4b30a9a458200ec5570a36157c2538bfc8017002c00e82050406015200ec5b1003a107202ac6150fb901063348542807b392c1b740398d42001200bc0cf1f65002e0058041002d008e2b98052802f00f400b85f7111d005e4328039040a015400b82cb111202cc01183d70bc901561038203073a06ec443403d913a219401e800b111d00f61048887073e00e4165888900460e0c1eb91c7111a441444940398b6216ac10385b7040600e4005888f007a21940f7883f1c4a06ec44588871c12227434a84170986412c44a86ab201e1a744188dbb1c320a1c75e405389863c12020c403110e223c1658189111100e601e800b007100f610382030016223c0c481bb0079002e104800a807b221c16588888073223c43281f3113100ae4168e150ade00ac0f040378d3e001201ac69d000900ce6aa900e805f3854416916d00573fcc85d40278992148c2864011873e08d2007c6750c3619da006c5291e21002634e902b0a321b3a003c2690082098a002c0071b26003c6bd8009085e343c2138d850d6e365c006875f1006367433580051eea0282006c0071b26003c6bd8009085e343c2138d85001a357c02086b700ca10ac6c68423002214046a786051ace181c1278f1304921c9404e8453053e3f42008c0071b26003c6bd8009085e343c2118f4c801b00240078d7b000e364c2138d85085e343c07b8d25000e364c0078d7b001210bc68784271b0a1adc6cb84230b823fb400882850eaa359c3b9860720c23c4c6974009804e359c0048d0f001e35ec017802b0ffe3c946988d2f00d20034003803308be181c01a40338012343c0078d7b005e) (ReplayFast.packedGroup 6 0x1142ba869f000a180c271850b0d5a07a4269837a88bb13fc01b445b8c5222fa22ac57500a2115422cc189121911561ee805115aa1bfc22c845510bd11662938d8e88ab0f740bf90db16f63f1c1b744538ece456431d44518aea3d741ea8e5515aa06940f5444f89921a4c09d84498a4a13a2223c0b501b111162af86e88887155c20181d3015a107221fc3fb07f2072c2b181f101bd10f61a888ea887715d40c4412989a205a4094424f8ac6155c1274417873e486a164c35311d509461fb83f905923da2044c417011201447cd812f1c1239cc7039039070a0e0c05e80b5084e094420f89270aaa24e220fc0510aae15644914251815a01441fb83fb07f2094449c8923110222fc0e585690c5210263e387b308f5094605683fb07f2157420f81cb04a2093c3e387b3081109462ae890f03e60944481843b02c210f40df416182ae05840b6443d812a227a21dc3430321107e20f8884884f44041bd810503cd085e1bd8216883f02b405e80b501861074082831d083e241c45982cb1195107e1fb82e9114622dc3ed87951bad0ba61fb83f905d110761fb83f9083321a4174887a88130fdc1fc88ab0812241a20bd03b01110eb60eb838306f6079c10f815b075a04121bdc0e501c20092128c3fb04a1080688681e681130224028885f0402155c431855516662152177c25707b2079c0f681670a9205b405582bc84af0394262424f87f60fe40e581f301bd06461fd83f90b060dec3f083770f8d02260c88147028a02242ae825705de04f443988f107b2079c20b890f080603940708333115601fc483824f2089105e1dc83f580d603d21f7c55709de39421efc39b06a20dee1fd83f908360dec06f4257828a15741fb83f91ba60fbc43d85551cb602b412b83df0b010fbe09e83af875e3daa1efcc1f08e90ebe035815284ab138c6bc419181120ebc1fd855d09e61f3c3f287cd1c321ed41ef81f507ea064412a8555040106466e983fb0aba13cc3e78833032221ec72a8ad5016a01fc07284c507dd064672a80ad15aa0ee41fd855d09e61f343da83f707f2155423d86210dd63b942708cb103210fd61fb83f907ea221443985571ba6100c72d887b10d202b4204c62908f50fd62ae83f5121e392c2ab840311b6160445583a309420a3437089070c42471c062833307063ff40f643f58aba10241fa8580881315542ab833487eb15f410043ef93aa23ca1efc089075e0fec2ae84f30f9e1f942c185550aae0f7c1f789271ba6243a1f7c3fb0aba13cc3e787e50b0615541fa83b90aba0fec27987cf0fca160c2aa87cb10261f4c39d83ef120e392c46d914b07fb1a0434e83fc87df2b5408b81a706861be41f743f590f6374c43943df811215741fd84f30f9e1f948538582875f0fec2ae84f30fa61d1c0f8916c857b01fc0e9408980a2159c1fd82bd12720ebc41987cf01110ebe2b3869d00a21bc41e183cd121a45bc46943ad8a9202aa199c0e506510af60288e4b11d60af4409869d08110af62b383fb057906261d583d503110af63e5808884af014444084a510f9093e48484a5169a241a100c24f06f60af2086c255121d0146180805107ee04341ef8201122a3e6c725885b0666239c1aa8257126a1a1c6a488f907a2225c1af8e4e84af396c37d83ad18be3a746f34201821a08041ef80511f36392c12b83f50a2e0fec34e83af09e20f3c3e5883d10de204c204c3551f710fd608d88772212214a12bce5b00a20fdc12b86fb075a317c74e8de71afa145c08d4257923622141e783ae84030614086c301021a01441fd89051216145c2b3869d09e21f2c409825710e6392c46d83f507760f2410088f1121e383c343884f07fb0d5436643f5821a0c044858051075e241212bc301021a242c2b383fb00a2241428b825687cb20cc85d43df8602159c2b7818510fd093e1fd83f90ace093a182c3fb07f20c1219acdd3124d096e70e84972111088e2b88bae83470fdc1fc85591fce0a320c8c3fb04450436086825b06ae0d4c725884a821b06440d1805107860ebc19a84b7124243fc0e690390bbe043219ac1a320960bf681d892084b706440d1825b10aa12dc1e18db5075e216a12dc2fd04b60c062618db484b7096c0d189210602045c5a643018346096c49084b707860644290839f238e03141c18335052607bc18085731df644e4194433580e6040a17ec2fd032212dc19a86f707860f7a19ac4b7032216442b88bd5066a24d217ec1910346249c1e183af0dee1b4c72a85431242044c2b8855309f60bf21b9c4b91b690ca6070807f1699064602881a31226064408d85730651064602881a312260644194d00b0a1e0bbc2918914832301442b9857110ee24540c8871d06510cd628b82ee804f15c401342518296434438384f28347130c19a825103450cd619a8373098609442c6855b1b6a0f0c02883e50ab20ff448a885b10fe24a419981ef07e90ff61e1825b057a0a6441e4373866a0dca1fac4a31afd0dce1e190391ce602b41b984c307cb014448d83df9b6a24d41d7c51705790dce02883f706e621dc4348477094621f21b9c55900a20fdc1fd83f9039615bc3e287c910521edc1468475115e128c45b433584a2167a199c5170a42216a197cdd70ca215ac6f842b987f60fe415c432990a6389446e42fd8dee163a128c5230a1e0bbc128853105fa)) (q (ReplayFast.packedGroup 6 0x45bc0c6415f82be147c2898e0910b5057e289893481130134044815e8417381c81c8385070602f405a842682bf144c0af41a3969a0314065811f0759057e28f885b04960bf2044c0890ac2155c1fd83f91c0e39cc81c90ff07060e64056868102be1b7c40f87c70396031420e4191868a08120a8c08303810226026851f011104362ba84c9024e04e406f80a9082a009206fc57505410226026808910aa037c20188430c52068a06fc089049e2152044ce0b238e374c421838307320ec4427884b011215fc06f883d0aea44e419481ec81bf0f0c2b0855707f60fe40e587c70f2e207c154846f0dc20bac14187908113374c42785610aae0fec1fc8089107a072c0f987c71c3d02266e9884f0786471c1c183f90aea3adc0f6884710b2033c105404d81120944086819101be01340a883771cf2210a1bbc04d169a054442a8561208a093e252885882a32d342ab856107f60fe40a883770396093c3e3881f1c0e0e641da83ab0dc222ac314890686ef2d3422141519f1e057a026c15106fe0134093812f06ed0dfe0e6812702720dde427824f107a0ba62ba837b054307a4223821e82a3155c2b083fb07f2374c0a881cb0f8e207c150828d06ee0734174437789c643fc174c4031085037e0c882e901bd0cd6264844885d3155c21f81518aae0fdc1fc8dd305d23d5c05680c3017a0542174cdd30aae0fdc1fc8e5b015a01140618151816a054420c40df8aae10fc0c880df03ea392c43988db16f607fc47840df8aae10fc0c8856107f60fe406f83770372482c439857505d2241c0628333043d0ba63148403115506462b0819105d22482178cbf70b050ba621e8403208a22ea125c5571ce640e405682e9117506462ab903b10b6374c8e3890b076207d41ef88e6821b0224128810d126a0fb442d824b0ac210f456a811702760bc4473410d87da0944086819108a20cd436983ab07ee13247c98e5520a63bac12a80b5004a18ec22c84e502261cba19ac56106fe07c46e9833510a90dfe2b08dd310f60cd62aa86f91caa02b456a83f707f60fe4809854309c6188465f84088323043421d8885066a0fb443182510aaa10fa086c3ed04a21584086890f10c607d41bf89270aaa06421bfc1f5078615841bf81170276049c09c88ef07363b241a887970f361e7c71b8e150e6e1ee40d38587027a10e48448497125d10e6442857506f607a21bfc1f507ee0fe4827891b125e129c2c387e10fce1eec3d8849b0872033c03980c5097603f2086c3ed04a22b540868b33078615841fb83fb07f20dfc22a85550b021f843f187c70f6a11cc310863b09c61384658445590aa07d42c387ed089e1e8476488e086ff0f0c08b856106fe21540fa844f11c20d441cd8ec91c6e1e5c3cd8e15105a1cdc8f481a70d2e04f448f8497094e4224489887b0a4a3f5a1bfc555094a21642b081f503230d5c0c8410d87da2b5408b82510ac2213c086890706fe113c46d82f186aa0bc21bfc4a512110bc62aa83f707f60fe42c087e10fc61f1c3bd87b506ee0dfc23982f105f10436234810c87db0fb40978ad51f26243a1f6c3dd01120fb422a812f15aa0144293913087db094404481f307da11567048934887b129449443ed8592382444242c99f16057a128c08900a224c416483ed10be10f448680511c1224e481d8923083e40e402880ad0186116c128443d80a2022449882c900a211ac1f6c05107da24e421e890d080622fc22a845d8876220222ac05107ee0fec1fc81cb0ade374c491841f0c521f1c3d9847b08a702b472d443d80a207bc44085750b4a234c1658403117d0fb60288ad51caa414c1f6890d03de220405a857501b207a4093837a87db01442288881089e23ac1f288ff0df20ee402883ed11350f9634f82ff8c721e1c1f242c980a224c417f843d0592217c1ab834f06aa243422988fe85930bfc0288f9b089e0b24486443d80a224e4028893105fe10f47cd885f069e23fc1aa8453866223aa21ec05112620bfc486843d110215d42298e4b11d5114e0288351068a217c71088fe887b014449882ff07f60fe40e5856f08a6033c844843d0e7d114e2b781cb00a224c417f83fb07f2114c3238e1d106210f63c7843d083d114e028893105fe114c40f892b073e014479a88d308aa248c20f828d0dc222fc310820888ab014444d903b1b8a217c1a588fe887b014481d80c510be36fc21e44538686014470a90b711fe24ac6d4917f11a50bfe0288455110215bc22e890d08a624e4154839f05fe1e5c3ce8e37124638543d890891256033c323805107ee36a424b88d3097603148b382c301fa01cc031843900fe413c48c445380a211744868455110211b43cd87370f2e385484480cf08a60fdc56a825589c20952229c05108a618ec80990ff022e19ac42f81a900e60402227c4c9089e1a4c8b5813b1b7e3a74275446d80a241748d1839d11d6478445f445d80a21174235cf9b10bd11767c9805108aa22042b78117027623ac8aa88ff08ba137c6b6835f1135117602883f711360d7c6b5445989c618ec20a8e9c88ab01442ba845908ba39541e183dd08aa045c2ba805112720e7c1f387970f3620b439b813b025e23ac42f81a7027a11b4797869708d61bc2236c05112720fdc27084df0dfe1a1c6f5446b8ad624aa22ec05108aa2dec47f83f708ba35e40288b7b11fe) (ReplayFast.packedGroup 6 0xe742cac51f06ae481a2c7c39d0786434a2c4c555049515f60948b4089b3043c10f84898af21bfc09484d8836b26bc4bf89ad043e15541e681b488db15d406f80e501c203d415e8383017a03640f5421f88da07cc0fa821f127e100c165893c843f15e45bd810f0252081c1b786ff1b9e07a62ba84c901be02a407280f3057904de4b581ff12d1043e2bc857d021d037e2ba80df017a087a094c575025204dc05e80b506f603640f441378aea04a409b837b043d11b62368b7b091207c451489fb144e157c28f85550ad30f3432886bf0de512264d6897f135e110c4a242af855e0c7a09bc3b1026e0742236c5790ad207c42368b69144e147c2be846b021e472a236c5690ac2155423684838ac2120c244410f8aea1b4c2a18e5520a6044c08782e88afb1bfc1dc90531dd60ba22b4c561135a25fc4ce89af0ca2405c2308df08aa7285c292c51f08d50b9634f899c849b2dac1248f42809704cc3b340478452012c0238766844f09c4113423b8a4a35fa078c23b04e2093411c8e91219201f417280f08a9b405c4d142278482089c1cb45459422291c0ff8a1c8a5726e45ba90831465089e1718243044d0a5e8fe82968a530f548628b7b06e20faa02ecd4b1ac635dc6c08d831afe017484c450ba02e25f2273c043007e139a209c41300f1141e503902313ed06763538076805b05ac016417b82f63404685819d1a1914062ab8555138d13fe33a800f0cb106f60de8dae89fb0a742ee8296886f155c2aa8b24885710dc2158d1489f7160c28387e089f301bc79744f383ba291a277c55f08c2129424d41cf8ac2073a275c1dd1429137628d8a3289b715848e444d996f613561b782071ae9134e1df9188899b38541cf81b0897b158c39e4207899a081c25e44d19416394451744cd840e1312265c17302d60092262c35706a6263214dc29b053a093478e44bd933a0d5459844b78f2e38dc24b918089670f0c3f091030fd912c60e68f8121fd127616d8340891f1aa43538ed889170f0c76444898de611ec328901715f5120e1e691da88ff19ac14d447ba02e2daa23bd017171111be0b1846e88eb18fc71d44738c7e18ea075c57507b607b40f5816901d511c608b8a1888df0564012446d8a3e1afa221c3cb01ae0baa21ec159023e070a195c32b087a036c160440981b60b0a189c4430625044608882be841b0834107840888d7158473d445d8aaa2f1a21cc27108722db222dc5310b1903261da80c88813102420f44598aae161472e828c88ab1a7c560444987aa393a223c69f0c4d110e34f8b7e887f15ac71b443d8daa370208ac115004910e61eb91a4809b01343424427809a1c3220fc04d0fad107602687d4883301343814409809a1c2a1fdc04d0e090fe65518dd715c50ca61d8832887ef193424c43f58abe27221f6c3550e710f7e1988f4316fd00de01b8b8c875b0d2c8704295852a1b7a1ccc04d074a1f843f1882d1c32387485d91f90dc219e42f785c50c4a202a1bfc51f215d0dde4c38f3513910dae28f8056866b1a7c50f432983ae0754022820387b2080c0528efa860b2b540d28e5485fb166c7b0422781e2089a175c651094a37a215cce45202d093e2b084a508c236a406b865109390446088824e8543194471b429986ae106a127c06d02f1092e252865123cd073e2c287ed0f42468a0d8c7970fc2207c1f3818b0d8e0daa0c6c2db06b642e20b8c39f102e383490d415f8dfa0c2a01bc6af006d04361c681de8113033c24f4055899e0b7a028c6b90dbd01360448051009a01540af8881021a1b4c1dc90130a86381c345885f0a3214844988919099215d42a984130361043604480511272057c440804d0a1e0434498869d0a32159c42f8e071f3604bc1c28383076a0ec481c890d220222fc4759025039e1a1c41889231c321b8a086c08900a2057c4408055009a143c2ba817103122434164885f0a420d5c48c82c90aea06242648e4b021a2dec19a84e706de3bfc6ee415f81120144026856f02be217c0c689391f36243414c903b083d063604480510542057e02a808900a2013428c8521126224640af89392026150c34584130161057e044805102be24340f7804d0a4224642b7805507ee0a6420f840b1af9057e02880890756057c125893882bf014404483ab009a148448c851912623954775841502d90156044805100aa057c498405580a202240c68881049e24e402a82a19c12217a0afc0510112093c49c844f11d6063444083b91c0e217c0af88390f42094437c890c84a307bc8d1415f81120144127893907722b5472a815f1dd6063444090bb1c3a1a7c32388ff1256375c46982c3048205b20c6c0510112093c49c83b9009a381c42f85190a4224c40c6891882e30224028804d0a1e1a5c34f8fd702e223fa127c08900a2013436c86ff1f36217c28c893108ba014436c86ff0756092e02880891c96075c47580c5083e3d040e583048403045c3b341cf819602ec05c81050401057e0e783f4814305b472a408981120134287856102be028428d851f1236218c097904f124e15547cd890f21fe073426483fb07f2392c73988ef1dfe34fc1a98f0f110a072c0f9854520b90286704804d0a3e146c044815f10a6028441e818d821a2b52050c04d0a36147c429856107f60fe40e580a110aa15543e387e110b20ae4609884703e6))) (q (q (ReplayFast.packedGroup 6 0x141c3f08e1522da04f441690bb0d2e0f441d58dab0cd61c941a08391086e030c14e443794d20a34527442f86be1f841e883eb070a077a211c3f30833392c1b844139b060aac6b1433b8676104c20c84a9094a147c4dc44198676104c01483b30aaa0f346d786510ac216143f0918b00421372209c02907f71be48098c1b1f250ece28f851b13010e3e28f893e867700a419d84a10df244fc7c98e65202641241f983d122820dc404c861504ca13fc300867485bf020416f433b867613046c3437d879a24fa19dc6f900510c9e2af817a86230e741cf8ae085d70f341754231876608c20bdc555182505de0bb817a807313b401c419583e206520a4c06302910a9e0fa848a852f0edc23a427587ae0e3a125cda104e20ea414b41a9878a0df208cc3c10675043e0f88326805306a401481190496043c0fa89c1094e26da087c24b021e27040d48b1f077e0a9c51d8563058e2f0c2278b531d9200843cb410f8352092c08c8029094e2c541df89b70abe0b1c5d9810f1e6a28c2125c1a9005212a408c84a50af2390c4dc851f0496482c5dc424b805212a408c84a51372147c2bc8e43162e15540878a330ac6092c2c14119835211b4209811903ea07cc4a441198232104c23681a904ea2c7c4e08a3b17860efc2b182c78aae0b1a13ac119082611b40d4855f04ea0f041fd8311086e0b1c5924311878236a470a87971d920b2c188839f16b214f457043fb8782157c4c189c7099a36a213ac94913fe473c52083bf058d08462ab84c68233104c23682751476158c0d48b1f077e24744e0842300520d5c2278b5307363b2419d8e370f2e1e642558141027e193c3258e15105a1dec3e087bf03c647a4068869907f6106408c82110d120bea13ac55f0052104c0d4842f078211cc13a844f1e6a2a7c5788357073a12dc764447388263cd44c1442f882611b40d489ff059609d44f64413805206a423684a50aaa11cc209848909b20f04217839f043e2ca2217c3c10ac610ba26cc4a51402291c1df82cb073e0d5c4f783e70f32386481180c31b7e2842263c39f083512260d4846d0052129423984130aaa252c4e6839f0ac626141df81b1105a42fc399920a88e707d40f9894a8827155401484a508da06a41e1841308e628042b18299073a09d45504473882606a401484a508da0f0c2aa827508e60e7410f89ee88e71584217c555053110761ce8298843f147c10f4413835200a4252898504ea0ffe165897284eb0ee431f80c308e60a7413a8412858f0e7c14cc51f05310a9e087848885170a2c5cd84a717210a2e25482c6835300a40d482cd054e0a2c01442b985720a3216cc28d12d90a2e5bd828b094a2e845b4812903fe2cfa145cba716d607fc2be4215874a18a410a41a9854e00a40d4828a855f0f2c0e5911f02860b541a3873f0e82441c3848787055d0a2e06a82d91616289c5d08b9b0516065216cc4a5174e28a40ca87e31c32408c1468b410a7a2b2a0d4c02901aa0a9c8e581a916162e6c2af851f09f506a625281a8854f00a408782a7059b03540f88a27094a28a2153c10f054e2e6c5138f3516150a9e01484a5021e03545148b0d079e1554124821f83c20ab48314201810e04020f0c51f1d4906a65bd824c81ab26b4039c4a5135d00a610f80d5005201cc26c8437035207841e085630b0a1fb43d08ec90402077457c42018ac616143f687a1078214f40ee8599154d078621b89ff140e0f0c2b0858508b21f8c3f689e31c321e840618f691d9218844fb911113ad06a64c5893f0ac2136c2c287e30fda38643d0826880e700a406a821f040201cc2aa844f0a3e3ccc5784073840200a40f083c10ac61b6406a821f0b0a19f48f387e50fda033c39b87130f423b24227851f06ae16541ce8a99018611cc3b3868109c6045c36881a900e603f4166863f09821dc45798aef09c2200c324860b085e18b46f242018052035410f89830aaa073c227897a83c300a406a84d9043e27fc49f8555078615842c287ed0f423b2422789f68053035410f8561161615542c287e31c3200a45898459153a2c4c811853d15d900a606a897f09b227ec1e7821f0ac22c2c2aa85850fc238540f0813f02821f9439b87e3215236bc2f784bd118e13b428f8699089e2bb41aa8b0d0f6a072c2aa846101a619243c782d9098e109c20e811907fe06a401487da81ab035426c821f04020a9c2db85b1239d16de2d885550a3e113c7998a0e8b63147c279c02117e90a9e10084d9043e15848f385850ca21f8415380210ac216143f687a109e50a9e10f8201077e03542b0858505961f848f386510042136410f85610b0a1fb43d08ec9142227bc4ee863f054d080626c821f040215545138f351735080610f82010ac216ae2c2824b80421f82100c21f09b215842c287e1034f20b46eb8a2882d704f40b581a702da08020dac02d02d903560da84d9043e092c06a855509a73cd44e040d5843e13640da824b09da035410f81b509b2092c269867d01ae16ac4ca44d38ac616143f687a109a516ae165867d01ae25cc31f867d01ae257c153c0c32221092e4a485550496252a06ac3c10ac616143f08e1503c21fb43d087e31c3219f406a80d7039627341cf86df0552153c15387930d0604222d1cb71051a2ae229ec0c31b7d12b622c828d0c5214f4256459d935a26d422c896c8b33) (ReplayFast.packedGroup 6 0x824078865d1c0100a61e98e4f07560cc4014832b13ca147c1bcc44514210cae1e98e6506560de4238c3ab1cb63bac0b643798aaa09040b980e7057e0b0c1c886470cca0d040808697010e046c23a84a9047d0cae1e98e4f068615541958f9306f211c21b5c01508ee0dac00a447f879e0caa125c0c3049511de1e98e4f1cca0eac7258e5b1dd60dc40b68ceb01ce40c4228c66505850dae1e781f1065500a6061802886570eac2aa8e5b1dd605b412080e70586191c0f041a986d62cea03ed017141101762aa8db6805309c474884fd00020caa00ac05d005201f400a898303e210ec4ff4015802a10ec0144015805206a403e894903960f342288ee112e209bc770897115aa045c1d586f9100a0fcc37383d10686450434089a113260b541d0801488a306a403e802905f3271c725899303fe26846d5895c835301f402e81f10052114437c913f15aa201480983f313da045c1e886810686450450d8a0f05aa0e8417c81a90ef1114603e805d03e228ec0f88a41239e375c4188e191ca2392c507438f880647ea03ec05d005201f41c786f90a86404c89f8ad51caa18843408117015a11444b38e6507e60f441a1914112fa25ec1d082d505f21dfc3db847e88a339540568ad5022e1be480986810a86188489f845103e2278c73283f307a20d0c8a089f913ee0e8416a82f90efe1edc7b08a00871f01f4014843b071e11dc4c5447f9ec2261223bc40312ce0a3440f882d202e25f46d5895488e744840f2438f80ba07c403e8a07071e100c4f18445140101f6014807d07671be415cc3f3228206f209bce4b026d01f6014843b00fa100c01483b3057211cc4a842b988e624f415c894288e7110c1d4442f8132254a1d9c3b30886104e6d5895e80fb00a421d841300ba100c0f88555085e288c03e846b089b1294523442f83e210ba21bc9e703fe392c4f2442f879a1584217828d103e20b46eb86f10d3e2872217c55513de47ec4f38423894a11aa209c05d03e2100c01483b396f60ecc03e82b3148d0ece6d58b7b13ba0acc6eb8cf123f50ea64b989cd19e2153219dc4a512950bce043811a856715542af829d894a15a211fc5610d7e1bb211dc29d0ced087e1d580c303763c6c7ab421b895212944dc4215879a46820dec5430c6e44fc02390130c6201e41d58e6507a20fcc72a8eeb06e205b4308823f010a09920b4c7e31c32408c1988a0e80bb01740148169037a260c592918b13fe1be4841859715fd06f60b4805d005210ec0de86f9042a3cd44a4851f18be363a10ac9c11476420c2cb8b7c837b2f0c79a8a4082d30174014816913062c7c2af85570db2147c2c18f430fc21f8c57f8e15105a386410d916d2176408c09e86971cae2bc20b4c02900ba06f41ea857516f607ac7ae816906f60f342ab82150942087c32884a71d4a08ec8ec421f93820d9c5be4215879a15842c28daf0fc21944416901716f906f6014805d079a155c0de8949147619440f041bd879a155c79a89c10a3e420c0ca91f305662df43f18697027a386472b902316a5017610f81bd00ba129419d8985042a2ca210fc029037a017419d843b094a087c523814d05e5087e1e684a50aaa0e9c10f89cc874f0a34010881e837b017419d81bd00510a7683a84fe837b12940de840315cd06f620184a50aaa10ec02bc9ef12e6065428f87e300ae3864198829c82931554256407d8a3e254202bcabf00ae25ca02ec07d067600a40a4805d098206f41c783d50aea3d7407081eb01b208ee04780bd0205086e70c8b7b0662141a0dec21b06620ea20a4c02900fa0174260855502920f346d786470ca205345bd86b10825053628f894a8293053403e405d829a143c0a485550ac616143f0882d00ba147c285405d8fc220b470a916d027a38743239089019e130421781010e4a1134220805c829b130411d41498ac615542d5408d927e14744fe407d8aaa00a403e808d076605240de84751eba1ac46b482ab029a36620dec55500fa02341d981490ac60f2c2c284bd0fc2035c23f414996f611d41e684bd019e3cc40de408d80fa00a419d8149011a0e9c3d28422874f122410d408d829201f4014833b08e6161c3f18e190fc220b42aa8dd7011a11dc7d69199074e10da0a4c07d0b2e00a203ec555029201f41d98561079a16146d787e10ca220b428f854c88ff20b40ed852b0a3a153203ec14900520cec255807d04360ea62aa812908d627e210dc5870fc6386421d850680fb00a419d81490956161c3f0882d0aaa375c03e8561011a0f54708881714ed02362358a1c80fb161c3f0882d1bae11dc2c387e1105a375c3f18e19096e0f542ba8f5d227207ac0b4843706f601f41d48529011a086c23f8102896f161c3f0882d1bae1512255c4731c9612262aa84ab0b0e1f8c70c8403091112ae4c58057160d12262aa828d026e015c54d44738aaa161c3f08e151b521f8c70c882d0a9a11dc02b8e511c962cda0a4c55516f605241d98561079a36bc2c286470fc211cc23ac51b0a3e251a239ce1521123cc46b2414980520cec2aa8149066213cc2c387e31c321f844168b7b1bae28447288a46886f0a3414ed02315610526014833b0b0e1f8c70c8b7b0662141c1e88e4f0fc220b470a83dd211242ec70e916d019e01642f7829d1afe03fc08080bd02923d4c6b1429d8b0e1f8c70c8b7b0662)) (q (ReplayFast.packedGroup 6 0x2e0c8418a40838b005406a814f03ea000400a809306220d5c02c8505239e05ae0da8796829f0424000801502d607c40a7416b802a3adc0848001144e0424000816b21062da20b5c015021200040da87e1032a03545d0414f9d6e289a084c001002a45bc17c801507a604242ba8f5d2272054a084c16b002a45bc08484a100020a8c078847101ce053c08084a705e505ae000801502d60f4c73286f905f105ae00a8eb7002a11dc00a83d31cca1be4078810900020a8c198814f094e05ac2ab81c5176505ae28f856102d6160c5078a41034306843f141c5882a11c20bdc3cf1d76418a0b5c3cf0a3e078424b906282d30d9c50d410982120c2c00a4109802a3adc37c800105f21be4000816b03e2473c52085610a3e04240b4858082d7005490884770662000437c87e10fc638640b58a412046283a0b5c1b50029053e5e18a3b123a2b6c2ab8399032904262928a1a80e30e7402c4001800215d42d2801480b315841e1829880af149455c400b8982026408140018016000402b801500b2395405a8ad500e211d4084807e80e3395405a8ad5067615542358071128501662b089450786254402c893d051a207c41686f30c8e47a419d90450af21bfc23a86c11c96130433a8dcf0c2a0dd202cc555067609f41c7809308d6250a02bc01522de0054005800112a203c449e828d103e20b42b0833b00b2205c02b894280b31164078893c800300040f9800b002a01648b782cd1caa02d456a916f03e6155406a899d08d6146c03f8a7d0213039c260820081ab395405a8ad500e301fc03880e7202618ec32e822e816304e4121822e80b300040f9800b00b2100c4b689b5051a207c41690bb10521ee441387b70c5215542bc86ff016215fc124851b0d82392c7b08a7d015a13040818dcf01320dd202cc4030016016425284130751016600a84030002158c005847700af15541988dab00ae2594314828d104e1edc4af84531ec1015e4bc8969204620a43dc85810a3611c420a811a805b25e420b896a8003000400a8057001600b42528059105a06d42a640598f2e03548d1844f132900b601683cf0ac6072c2aa84ed0b0a42a425e87e10fc61fb470a882d0f6a1e848b68059036a0b941ce905d09661314173869902121e2c2a6828305023d82016c1d90aaa00b42528972805b25b41e785630b0a42a40e787e10d3e25a4016896a8003005402b800b0aaa000413e816b0ac61614040814e8003015c005855502f612944b984a500ae00542b1800b0aaa00044e6824d02e2268a0bdc3cf0ac600542c290a90fc21f8c3f68e190f42053c38b859d04d225e20a7c3cf0ac616143f687a10fc6386485482e504d21a7c4d44057802a002c8b780f100ae053c0b5c4a5139a0a3440f81b50751053e1e785630aaa161485484590fc21a7c09bc1b51351015e07885630aaa25e409b833112d2015c8118e5d02f505364fa8e5113c901f633986750ba21912014c3872349002e014800b03ea155402dc51f2169002e014800b00b600543f0882d0fda1e840fa83c31d9201f40a6844f0ac20f0c0fa8555083a08b20a6c7ed0f4207d41e18ec9018607646df84ea805300a402d800b029e406c50b400b82d607d4005805b0aaa0714252814d216908b64fa91fb241505ae0058029029f155428f80b18ac2160c16685808017002c0fa87ed0f421f9439b805b002a053c2c78ee103ea47ec05882a713c9053e0fa8555012615841e1841d03ea0b1c4fa409387ae0ed413880c3037638ec14f809301c6039c17090c10049002e00a802900b6002c51440b187720f5c16d804b1e9205ac0a780b1099e1a9c16f416b85b60f5c32b86a90586127419c80e7068605aa005c7e31c32155400589e9051a28bc3da822d05d9090e093823381c6039c012422d8fc638641468a2f0c4218ec345868f01b62b5411780e300e1002e1eb82710412002c0dd809305b61342113c2330c7502fe0f885630aaa02fa0d4c2371e3a06ba000c3d7076a09c414f91250376038c000822680b700a400a805b035207640f885630aaa0a5c6db83c103e2158c3f087ed1c2a1e847578ec9089e081c7628aa8810306d43f0404b8da60ee41eb82db072e09dc7a482430482053c040804b026618dc11641a9802a016c0f885630aaa36dc14b83c103e2158c2aa87e11c2a3abc0d4851f24160a641ce8ac4835307c41e087ed0f423b243f08e15105a0c1c3f18e1904e2030c10486211ed206a47188f64852f07c42b18555036a0dfa05fc7e10fc602fc70a8e191b7e3abc06185a280b700a402d422f87ae0b0c81e824100fd07660618296836b0f5c70a882d234a0c1c1c38277048201fc0da81d8817f1f843f18e151c323abc5b88e511661016e02d801480e301fc347868b01ce0904204405b83e215e402d86ff1caa02d456a85630aaa01fc03887e10b0605ec12440719c2a20b4038830680b707c472582a309aa12241878237059e35a43b787ef00b608bc2f98dfc816f28bc82289e880ab185404c845f1b620992016c82d1c2a0f5c8d290bb060e09e434b824301020154058814e80171b4c1eb8271076e0a5c00580bf016e039c0128e7f005912261ba89571ae90dae1988dab065709c410f4029802a0dac8b7855500520cac511844d0a490cae8b780291b562782014c02908ed03c6138824b043e0f4c7278e650756) (q (ReplayFast.packedGroup 6 0x714009814f00e200540008059073a478456e414f80e2005400081c5029e2d52038c3b9002a00040c4816700e21f8441689d502d2462c02d8b6882d301c43f0882d021e289c0b486f906b244ac7d189fe8313005400081dd03c201c43f0882d13aa06248c58b68831300548c5818883c3462c5ce41dd8772073c28a810f00e2289c50787e50df21c4c1fe86e6839f0ee45ce8b55147a1be489f916f07e22b7459083d107420abc5bf40138026005400081f5038a01445e340139c96004a0c4c035039d059e5ce851f07bd004e0c481f1002a00042bc81dd02ce2cfc50783d51c9e03d400941678a2a07c400a840103c203d40b38b82840314540b341e18a2a059c52041dd80022e745e38b55147a05348118bc1023a2c820e7cb0b1bae2e6a0c4c001002a062403887e1105a275408781cf141e2cd4895803515e1073e0008015031201c43f0882d13aa073c1f78b82839f00540008189021e073c03887e1105a0fbc89580351649073e1f78a40831315845e38b550277147c178410b82da075a07ac25705de038407a82bd00fe0e1405e816d020e3ce2038c55d0611016e16d813b1b7e3bbc1ad823080af030c1ad82191c62399c1398133010a08f48014015802a07d42aa81c508060054000805703ea155402d81f50aaa163c0fa8455237e099a02bc10b002a00040c4851f078607d42aa82671d4a1a5c323805700e2012c1eb82c3060a1272038c1f500e22a8a02bc1f50aaa42d43f18e1904ce1a5c02b827514b60a3454a405780ae2a8a0c4c1f50b120b2c571405b8f3e1ee402d410b802a07d42aa8001021607140c4855503ea01641ce8ee11565042e00a81f50aaa000408581c58a2a1a74133410b878615840fa810b031307d42aa814f87360162085c2c716c5042635284f4816f0d0c34e873880af0a34596403581d20bba00ac001006a00540f8814f016e15842018109063a03a417780571caa2b5408581ab02da040402ec06d0366174c332854280af14542aa805d094a160402b87e1088a20b44ea8b7080bb11ec722805c821314540c4824d0211062628a8555090620dc3dc8581094a2dac2008e4b168104260848b0d22a60172084c1091626111454e41678d3a0fb205bc001006a07c400a814f0ac2059c0f885150aaa0b342a9809301aa02da0b3c1f10a2a27ec0848a28829f28ac2aa814f01d22e8c17784a50a4a2db20a7c51f0ac22c3c5d181098aaa0a7200ac035000200540a6810908ee05348b781f11b56278419885150d3a03c41f6837913c905361d58edb19da03a418e82ef1f2606ac0e781ac821345bc07881f113e2292c28f8445148500560f88109002a090c0a6401386e2100c00991ae829b392c1ea8e4f080646bc2bc8371002706242388547002603940428f6b020201b4260866d04ca14d46d8904d09c900560a683b303e2005451184011c96285200ac1f1002a20c470c828d080610da00ac9d5002905361e888051b5614542ae81f113c2100c1988555029e160482287e31c3205320a7cdab094a2772084c14f2316100c12185550ac2042441888371c321ee40b384a51cb1059e571828d1799042680b8108829f147c50182b3148502fe18e874d03660e1c1968eda814320dc2528e5e80bb2e9c1468aca806b1554000814f00ba158428f85830fc21f8c4168e19017e03a418e8403014227540b38e5520a602d4083803482cf100c17785a2814315545d18acd1e8611145b68bab04ae059c05040bf8aaa00040a7805d0ac2147c2c181c5017e155428f85830fc638643f0882d13aa043c4f48a17051a035451740bf8fc220b404981d9017e47da0e2c5550ac2160c3f18e190fc220b470a8a2b038a3d0c183827d051a2db411b8bab22fe012c1ba405d87a6399402e80e9063a3e4c72d810b02da01840e7c06d08a2040202ec3d3100a03c42aa856100ba14542c187e10fc620b470c855513aa043c0e78a23051a279a0e7c555021e0cc46d5814d051a278202ec56100ba1f8c70c83d3100a03c410083d3100a03c419881dd08fe292a0a7c5790002073c28f81e10aaa053c124824d9caa02d456a825700fd092620186ff1b1e14d42608e4b0476185424441e18aaa00040e785610a3e160c3f0882d03c228ac587824f17450786087912b13f5073e00081cf2316100c0f085150aaa0004121814f8d5e053a121c25708e107862b0805d0fc21f8c4168e1907f20a345968dd71799073e0e785550ac214542c187e31c321f84416810f006a0f4419888052256141a0e7c561080601743f081e1100a0f440e741e18fc638640f082018d5e00dc002828d08a907863f18e190fc20cc40ee8b2d0042292a0eec28d20462aca0e7c6af000a111c0108334806b1abc01a41c594562b347a18438821f0f3c087414f8ac23d0c2c187e1105a00d4084cb031bae2e1200ad12b13f100060a78001039e113c4c980151d6e25240e28109135a468c3cb882d036a405c4d041cf829e000408489ad0a02271c02881c5800204240a789ad002a07cc75b894880a30e7c1e18561241607740d88799105a386402891e8829f005475b81cf038a00540ec8001029e07840fa820113da286c1ce822d8b92486a100c5610002053c1ab81f521062af41ce8e370a0a16543cb8e152112125c5be41cf8002053c0e281ce83c30ef41e08a1a839f07d42b083c3058e) (ReplayFast.packedGroup 6 0x274c4e281f9134e33c441741f996f60cc44e789990d0e454c37141bd8312462c018c94f031206f40fc89c50ab208c44d38ff110623864728899912c608641b28e11006230841c54231929e0cc44cc8e51103e20b470e89cb0ca20dac4c441f9938a06244bb83a50c5215640e5824913321a1c371881f104a20ac70a882d0efa258c0fc89a7078e0d2416a82f70f2507e61d283d1203a0d7c1c2838703f2319c06782ad0c8e0b144c441bd8312274c89f89d312ee253c0c4856f100a0f444d386f907e60d0c1dd916f1312072c34f89630f4a266410a82d510621e1437a82ab064106ce2b28461094612620c4c4030312274c4e28977037a18a44d9839f0ab206cc4c48eb70dc2207c416803500b506ce31481b3136506f64d9894f0312274c4e289770c520e7c2ac86e1103e20b4165898912c606f47f889a6845708ac16141bd8ab21b8440f882d1c2a0f5c11b8c672176191c34b8dc50582033c1c89121090d06ce2ac839f0dc208c440f41899dc206240d989b301aa269c87c81bd1d6e1abc34f8ddd080e0dba0dec9b3134e0ef487c8977073a253c2a18ad52026072c08b868120920c0c6d3827f12c642cc092899905aa0e042f541b3831226cc4bb89cb0ad606f44d390f90d3e4094419878712c608e411d831d027a1f641928999045645ac32e81b2847726cc1ce869f204a20c43bd894f15aa04940e581170476266211cc0e7206208e4228423b9a5a0b5443a41bd81aa06261138976813b035c6ca402d880600b2025c97d0d4a261a01cc9cd132a268c2ac901e805b00b4025815f0072260c37e81851cca27044a483d10312453201cc6fd098602740de81850b22250c2b88039129906f604e8e35037a10620eec69d130d06f671a8365013a0f3c2b786fd098616442b886af000a06f411d861504be05c40808559019e078c39f8dad040a25ea0b8c69d13a1027637e8596805b100c025802d013a1fa44a489ad098640d44e381711b6a270a0b8c56f02e2268438e8993031a257204ec4c303ba25b481a89b50fd225142b783cf051a207c70a882d21120c1c8158817019e26c44ce80ff0202003411b8241017a02720eec1dd206a25e42ac87e904cd07761ce87e9098640d40ee83c3051a207c4158e15105a1e841f38269024a468c127426981ce40c4080893b00c60c1a127c343040e45fc4a0412587623f1c092810a83bb130c6da8e4b13a21c744cd402d805a01c64d689710596260a016c04b03ba093c2ac802d12fe259c1cf862907861b8440f882b105a1e84815921b00e204a65bd897c805b1b64134896d073e25b4139897516f604a4016896b040e25a413acddb0f2d09ce38e803912d20ca44b5426985960a3440f882d1bae26ba127c559049e25fc4b3893f073e0f0c31481cf0dc225f4281881f237a25ec1ad8fc7076200ac09281d7047a05b2127c559049e25b4133c93d0a06051a127c2cb074e2512102c98d132a26444cb846101ae128c6dc41dd809640d40ecc9b512f20b2c4c5404b8806012c4e2897703b208144cc916f13a60cc44d3824f129e3adc0ee424f874a0f4c18d828c840b012c0ec89c5040a093c75b814c849f253c4e9855913a625dc1d083d30d0e3f147288033134e207c0da89ce840b012c8b781d9809607644a783d5040a26647088962840b07644a789770096271410289d313121a1c371881f105a10ec89589ce840b07644a7918b009507664c48977009627140ec89d3040a2664124c331134e090e6788ff0840b25dc1d283cb039609bc34386e3103e1e2c16a89a71b56258a0ecc98900961be40ec89990eb6269c34f914d139507664c483cb039616d44d3834905aa1a7c2b7821510621cfc3c286f521120ac419041cf873a4412025c04b138904268d491a28097073c025810913a615644e980930409042602581d9039d012e0e789b312ee0e7402589d3051a207c41587a12436269c01a894f1e060aa2025c9b312ee0e740e782a3009609344d3921b0f2e20b4084404b936625dc1ce894f0782012c4d39127235505ae88590248097253c0e789b312ee0e740b58999031a012c87880b282d726cc38e91a302d6273a0e7c22712ee073c4e98559048508164d989a7224e14f410286871331090e4d98e790a7a045c5418998839f089c0e74231905a375c4e5422793660786165898883bb00e44e741cf9dc225da0e2cf35135d062634f89a082d337846f6842d1a39051e725896882133adc02dc07113aa016c4d34071939e1fa44c3405b8fd225f202cc6a10e7100861e386a11d51004e02c807100b200848c580150002004c02d851502d20424725871d214e051c59a41098a7214dc0848b6882d303d4010405b81ea0c4a010c0590026000400a80210a2a0fec0b4818900b64424853814714350626884871d141d05a68848a2682cf1be40de40218a6e28f484183cf16fe016c5aa81cf054e0d441cd87971c6e385432381e3019e059c0108b2082cf08bc56a414f8c12199c11340598026155c00a8001178e01640f88e4b14822d6407a8401170504264ea8147021101660098557002a14e402c8a4100022f1c01c80f5170501660008015178e14540a283cf0e4d004e009805900e3392c000801503ea07c4038814f23162cfc126840116d1053e0f881f5002a289c5078401100a0f4450d407183c228f202cc01300e2))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c55842659c9609bc00080131326265c13282671dc20a4a137c2751666382c13781f505270b2c4b4426f8abe0efc11382c704dd09d65998995062e2d7a137c2cb156d099e5ac8015133509964ca82eb1bae19440678831106a386438a828d036625a44c884c116910986252823e82bb144c211409d87b20b6c428835d02ba429412b809c849b15741fa424984322be2113c2191335087690191910fc108662ab8050841b144c90542058af23b5429a8d8e818f12ec06386410e6a0f8a0f0c2d5078a46cc7db41df85a6077a0c7c4bb018a03fa0a0c3cb1e3d04fe81c812f0409048e25d80c5208d045604581b7022904860719166821b0ccc06f408581a60212084c12f0381034e069842b02d1034e212843108663462047cd411a76063c68040859a2e346a03ac08f010e0092001cee1000500ae70a810d0056422411e80cf01723cfc012406989820402001ce4b1c12000a02ec0e32079016e1c2833680ab0b840918f38809b09bc3c5400382ce000a020c3a10ef621d4384400380062ad40268ac305aa25dc89383b90082414c8ce8eeb05d22ba2020cac3156a25dc56789f303de0422001c04d15aa395482980b50006010407580e9063a06ac080805d00fd010602081a914fd0106020804d1caa02d456a90130a8618c402d4041809a000c72a80b520a62b541dc8eeb00fe0dec04281010cda0922001c3b90006471c02a804113be07bc53f40419caa02d456a804d06de011c03f80850492098403481010cda010202dc07900fe18440428248800701341b79127008e01d40018b4513322ce4509839d0469000e0268047224e0dbc03a805b024201d41d08003144228b41de917b0d3e1e5c41691151489000e1d086a3079e15bc5b788fb1c6e04641f380b3028204fc3cb8b871c2a20b4324864d211242ec06984970d32083400184c11e6104864d989a70212253a02dc04d008e449c1b7807500b604845a240758da639548298d5904d20a1c2ba82e9061a35ba02dc22707420134893805b144228b4502827522f5016e02686a304ce0b2c5b7404d8b6a035402d804d14fd016e02d83b9238e01d402a41a98596299a02dc04d21e2093402d8ab5154a27cc1cd821880b7277c1ce805b0f2e38548448a6701ae2a42068c3cf1c2a20b4844916d019e04f46e291130351013606a821d008e09341dc91c700aa395405a8ad5009a01d45888a2d173e0f345d280d70ca2118403f823d010a099430a89170946365203ac24d03de01d2026c24d009a2c445168f35174901360268075940a0b2c4f9404d8786011c2b781e1052e2a944678af7073a468c3cb87991c6e046470a882d0ef6050409f8b27211242ec32484970c9a034434c820d0006130456a8b1b022e148417d8293009a01d421342979e6a0b2c57241e183c225da140cdb1092909fe04b8533039109ce35986f084e3145c27b426b81ea0dba134c6af227a0012133cb050d462bda12fc3bd03de0eb210cc21915c9034606980d1164d093e1a98a7084930dbc023826a83530f5c0d4423b9eaa0d02023c3b92052011a076c09701d908c63de81b284330c5402d41d1848e0d02060c0c1038102760708095013a06fa098c35d0261032613886bd076a032406181d10e5a047c119412b8256074a102c161037d07ee16a8345236d04361c8810c83f3020c012413185b64542090c2cb15ed027609081310049016e82e83e7077e2812019c3cf06f900c634383a3006500b602a80310dfa130c81b80550062061402a80310dfa0fcc1a18edd0a1e086401689c31292271c34e900f10661c4c366868700b500e6328809c805b00b401880550dfa3b74261852f023600e44a5894d09461a746fa8df2807300b401880550dfa3b7410c852f02360fcc1a183dd1cb63e4c0af8e651c9607ec056811707a200e43a781f908c2128c3ba82d1059e4034343820484331bf415c41f9939a27444a8898b0aa226a20eec9d51c264572094d17d025106f61e78188828f40ac4188e191ca2392c4c7405580aa051c018418999e240aa0a3c4c3135a40d44da8db5136206244a287e912fe0f340a34189879e26b481a89b51362051e201896d074a40ac4188e19028d04a62ac828d1ca225a202ac03100aa04a43f48983077e15cc2618db50b1a270c28785670d3a40ac41988350f9e1c544e080898ca21c3c278813d0a8202247af4129898625241e0840312e240d47258db5138e264c4e184c320561a1c1a9869d106220cc70c871305963af4365898312ba188430490310ce2195c2104055880600c4016812900a9047608e828c8253008c3f481bd0312259c4c5856b051a207c4169025105e04a40ee41898fd2008c0de8e4b1a7e375c4188e19028e06220dec3ff1309015626181bd00aa0e7c0a3881f1b6a20b470a83c3205625344c3856f217638747f886970c8e26941eb8961046e371416080cf072211ca02ac1bd206a262c4e684c300aa36d44e8405592a215bc261900f106620d43c387151c96266c19f89a912ca08dc0fc811b0a5e01520fcc461094606cc24d8647223106f60de839f028e207c4168dd707fd051e2ac828d0dbe1a1c0a341bda06a06261658978817f44dc146405b9c96264a018c403031200c44bb81bd13a627140fc89891d6e273c5e5869d051a207c416805b0dda191c05f41f9831200c44e58977037a) (ReplayFast.packedGroup 6 0xb42175c01707fe005c6eb82eb1062033c70c8101051a10ba160c979059626d2025c001002625fc4c5896700960b0414642cf8002004c17842078026054416785810a2226044b782cb135501d607a83b91caa414c77580b506f6081c2608074840f392c10386af06de15e429a8ed51ba21a74178c98713620b2c4ba42ed930612944c242b7879a0004009824d0b021f8441685691f621bc213fc0010026262c713898684e3392c0508940818304f40604261a31238ac811424b83e64702060c5330181005e2018016806f157401b41e38002078a047c181011d086e2b28270803f07cc25940198032007a069c50f01a5064600a821a82bb092c195409d9d9a02720a8c501005904560a48af6802b11a400a401382fe004a055c56b07ed007e00f80aa802f3e6c00b40218ac6144c0ae40178042005c08a85130a362b341868ac6822b0084725801715563824568902310521ee410589e90ac640ec56485550b061604254811b061a09fa00bc0212076392c00b812f03a602f408a827f04c1005e81d812f03a602f400b8115861a12c200bce4b041640ec01080171c1205448e5812f03a604542c187e31c320a3451782ed00aa05b4041813f06c62a020a8d1cb144e2cfc5d0856305e101662ec8694802f40ec0a88059002e00841058e4b032209fe2608097025e074c299827f038205841b6861508be36c46ad8e808323045408d82612399016600b80212076082c7258191023601641868b9c80b3025c725903b00422cfc02c8b69025e074c29981610381064659f801d1735005e00b830d002e40ec09781d3017a12c200bc0210416392c0c88097098238245178b47175604bc0e9853304fe07041a1816116e20db416a801723710646105903b004206442aa81150236098425485810fc220b47048a2f0363403c5d541919c122e8201bc4a9006d04562ae8563145500de28890448043064401b903b1c96382417e80210aaa392c69f81f30ac604543cf87b90b0a160c254850f05f20c0a08ac2b70043392c69f83c103e6158c55b81b11c2a04bc0e98763027a045455980210a262aa41088055068605b4041813e85fb2abc2a78ae085f3025c097827f03820d0c17c4191806e40ec10589ed0aaa392c4f282fd13e20c4470489f5060a1a1c54189eb0322045c04b852d1c72279a188c03704160bf44f88e09060a046c186c12f039a04540e9840d016a11ba182c20b006e392c4f289f5003a27ba17ec037041640ec4f685551c9627942ae8e0913ea389c25289ee856f0f040f99188822b04bc29384c91c0e074c0e181c1070a02d40418114855f05b481c4037806e087681d8151825e149c0e681d3009202d4258846f056d00de1058561073a40ec72582fd025e38240e982af078208741828051025e074c7048b63006e0d4c02a8161083605b42878150843b082c81d82fd1c1204bc0e982af1c9608742ab85550e3a2d62157c0ad1c96473c15743058aae117217ed03b0416392c0f9812f1c12074c8e780ad055f0abc1828a3d05fa290a182c30d051a18a440f8827105a1edc7b08304861b283c184c69d0a260972157d1cf0ac2292c2898457106e1ee41578580860b115c52142af889a290212dc25b0f2d056e0e5814b02b5055e157805582ae0152112ce1d0c8e089217ec62905fa0a3212dce15105a096a181c54f15b10be609e811883c30b541a28ee682b70d2435081e082ab1294713412b8b4a0c74074854902b605540b680ab0256009202cc51306920162167c7e10fc620b470c89d5059d0bce40a91f885df33c440b42af82420abc07380b9205a009209ac09502690bb65d5802116e102461b482db046e34d48178091004a038c86542e99756052c5b842e580923e0216fc06722bd0b768eb861685b31b9c33586ea85a71a844a142d185b226b2133c0010a26099a10ec3c104390b3e4d0896b051a26a2166c4b51d610b1e7388f86858339148f442458cae0912088c39102210ae62e38619100e18aa159c33b12910086868814b1c2a1f846ff92030a7215ec01042af820203fc04180b885573f840968ee9016a02f40b6846f010606fa0fcc08b03f10a8e79a89cc85330e341c18e2e852703fc74a810284cf004c4a6426587960c620f1c0131361052614980a113ee05240f98aed1f36099a0a4c1491ce6099a0a4c29304ce09941338293153202844fb856307820e7414c8af9036238540f1903b2072033c57880ad029212848dc8a5e853338241334297895e480a149ce2504cf392c4bd80131ba6392c4bd80a113ee07c457680130782158c1638b3315f100ae1e7802a82bb1afc80741298aaa0872050c0a10252057471282659f362bb20aec12904ca05744bd8dd3002505768c58331101a000400989830a02261c4c2815d12f9068e2d791768253100c0948f9b0252392c0508aab03462cfc5a08dd7106238641468e09168d04a620182652316392c6e9843b0026264c1338997079a04a2132ce4b0142263c00984bb04ca09d68e38b4d018a0e0c07a8333024e079c137d12901f5099672580a1131e043400942618a260b7203ac075020109264ea899c8143392c130826515e21554124856105922bd457985130142115a132c1a304930984725897b03ea004c599824884c3392c132826f03460b2432882cb08062acc55785130d3a1554130426f8806)) (q (ReplayFast.packedGroup 6 0x5603a8014808f02bc010403b80563cc41834015802a02dc01040158056008400980370042005428f8013145e017c3518bab16e22e9c04d80990fc2184c5cc401580560084009847d1c9605fc00a83b90c7a452c02386430d16036c28f8ad509c209546ae8d890076362a04dc02b0042004c2b08037145e034454040218032005c03a8e4b0042266c10c898e80430004015803700ea008400b802b003a0e6c1e191a3045a09843cb8951026e274200ec0750002005c4da89b1013226bc00e89aa8043005c1f78020805700ac00b808d80a2000203cc10d04e9014608684bb04e900ae01580510ac2005c49f8149000201d44fd83c306a2002c5998a03140e0264046821080a300ac725807500a2282c10c8e4b00560144025800080a3014405b80510ac200ac000807900ea00045998a2e80f30e6c1a88e370ca22ccc5234051802e00ac00c89510aae01d40288944805700ac04d80ab00f20522055c0170aae01d4028897e813700ac05581490002002c0638099019a122c3cb879f1c2a1ee45998b29163a026c31140cd800201d45998b12818f00045998b2c815700ac00b8019131500ae725802b0156155c0878f35000201d40638b5b16820264132851d1695031e015807901573cd436c80171c9601d40e290bf015500ae2b18e4b000201d479a8b33174e03545af839b09160d4411a879702322e2409e802b05962b9a015c82d21761a5c00080c50c820ed406690c1018e0a64093829b0055035600b82a28133031404c40b78aae158409d40af9c16004a055c99520460a8a01dc03b0571028641b902a808301044da4099859a119404c409b894e2c746d48a388133413c20a807e80f306840ca40759ba60002039c17d037d01c604d867280632ccc00940218e3a26d2005c021001600c4034800100e2374c725820d2212282a038c0010042002c01880691c964424025c0c500962852034c00103e207d46e9880d1415002e0108201001501060f881f5145d002e0008dd300820b9c27680010af2031400c86ff0015017e38e9109145d002e00b820500161222020c0011ba600840fa81f1003228bc20080f516e100860008dd3002e00847258041131e0064113404b8c7a1c4431d84e30ecd01060188021002e010428989450d3a0f3c11090aa8083008438e4031800212ec0184021800200846e98001002e0104406894103e6263a020c001014200de074818e8067031425d818f00be040a018c001238e0e1c1c18b4d018a13b41998f3f03ce03ec0d5803f020d00860008dd300022d3400c84bb00420a440c7402180022d3470580c509da005c0ec8139024e00c401080f5066609bc10b40318aae07cc1e781468043155c1848944803f24f40f9896c80332ccc000c0170026000400c801f1c96265a00fc01f002e00041d58013004227440ff89a5203a258200cc021003e00640098017006603c47258071006e005c00f80331c960eac76d8ced00620dc411c84708063007c0198e4b002e004c00c802100e2054423880e71f2608bc3238031008100ce01080190026005c7258071006601a4025814880d3005c0098019004205442018069006226a40ad897880e305444c98031138d00ce20180171c96008400c8013006600de4cd81bd12d100ce00f83d11c9e0d0c2018017002600840a880190a2601a40098151006600da034c0311315012e22189948043005c1d9801f8042004c00b801f0096392c4c980010e3a270a00fc069002e012c72580010026007c0388996803f006400b800100260e6c03889c9064e1f8400f8961105a08944d240718aaa0a5c00c40698032005c025800100260ddc00b804b0032004c03484d3130501a600c83cf0252012e00c81f30043006400b8013135a15540f18073004100ce0008013049a0a744e6869d0d0e0bca00cc017006600648b7801300962544000894d1c963a1c4a08267016d012e00b8001029901060098151000227340b884a50a2608fa01bc001002609340a8897112e605544bc40198066005c0008013003225144a4894d08060f0c49e828b1c962504201893d128a0f0c4a68ad501aa045c4a18ef706de1abc16989d505aa32a40208830803300cc00b8001002616941ed80e9063a152409e84031c9603d400c8111009600dc4cd8993132e25a405f898c806f005c009800100e200dc4e189ad03c2268201bc01700260004034828d103e20b401b824903c500de00b8013000201a414688270f6e207c3c187bb0c5201e40c88037139226941e184611ec20d1416a80ab015e0c7c40784ee806f0a3440f882d006e01d203cc4c101fe040405680991ec2257a03ac9d5133d01c64d489b503c22742034c97512da07844b5404b87722b547a481ab00fe0404122807905b100ce00980170066012c2508471056603947b580610201012e0198017002609c4725800108e2012c4a4894d0ac215540b38e2712a1012e00b80010026462c072824d02a23dac13f82b700c201a476a40338806005c009800100e201d40258949127a2534019828b83122542025c0f5002e004c17684a10096064414582cb12e101c6201807080eb01d44a2893d040f0b2c49f4071802e004c000824d00e2252449f894b0aaa099c2b44071802e0004009824d01ea01d416782070982012e00b801300e2005c167801300960b0417582491c8a) (q (ReplayFast.packedGroup 6 0x3e4a038c08d02b6035c08a401d897601c2000c1f50686024c00e800103ef025409f41f583ea00b40aa8353101a05120fac35706aa392c09d41f387621e8a0f8c5d50bb619da0f3c083012a091a0f1c68702890006000824e835300040d440038002000a016c0010059077e000826883b300045c541d5800223ea0e6c001129d071600089768387000455241c1800228120dfc001131106f60008b2e837300045e441b380022c120d8c0011671069e0008b80834300045bc419f80022dba0ccc001171d06560008ae8832700045dd4191800229220c5c001178905f60008ba882f700045e84171800207da0b4c001146d059e0008a3e82c30004510415b8002284a0abc0011459055600089b282a300045d6414f80022e7a0a6c001172d05260008ab4828f00045ab4145800226620a0c00116c104ee0008b44827300045b241378002273a098c001134d04a600089d2823300044de411180022b0a087c00115d5043600089f28213000457240fd80022b7a07dc001159d03c6000896281b7000454940d98002299a06ac00114b9034e0008a7a819b000453f40c780022a5a060c001151902ee0008a88817300045e740b780022e1a057c001152102ae0008b228153000459540a180022c9a04dc0011621025e00089ca81230004522408d80022d72044c001149902160008bbe810300045db407580022ec2034c001169d018e0008b1a808f000456b4045a07204bc02a8531016a05840fc81c0807f00045d68047007e148c5d5403f80022eb401f8a2f0fd22c4c023850f0ace1a748958833106a2e9c3e78715011100fe031800117422eb426184ed008a00fc0428075174e10442ea8e9b0cde01a2031cba700c626d40a280470a1e02043e98747028202345894063808e143c04087cf1066018a042c001008e2eb42c580450109011e0008097145e02445d58ba70aca01145cc8bad0986026c5d083cf0a2e1a748158833106a1f3c38a84f10e1e1504023814505d22c4c0ab89b4813701145cc8ba7094600045d684c301222eac0228b990a2e1a746fa8dee812f00042cf8bac812300041118bac808b00045d684bf008a01dc5174045808a00041478bac811b031409091c7057a3dc45404085973202145d5407597322eac03a80858a2e01dc5178253010300045d6870f028a14c44da40758002145c03b8a2f175a16342a3900f10661f3c38781451c8e26d2022cbab079e01d4050403f810a00fc022810280ef01dc0408085817a074a040c13900ef00045d680771b6a2eaa03bc00100ee2eb4771857308b6392c26b89b5168e02041ec840116e102062b98efb0152066203bc001175a15cc0e98fc703aa080c5a383831dfa2dc40f580a5020a03644da8401175501d60008bad097e1d141e7856709da14bc78385930a922e9c04080970d3a01dc58980751742437c205866704263caa040c7d1136a05144da85190e1d01a60008bad098601a4517869d00ea2c4c1e784690ace1bd44198835106e1f3c38a874503662e6403b802d0a3205143874077812e303406780e701c603040f2407580020f3c2348567175a194437a8835106e1c543a281b302822e6409e81450a5e00b404b810880d300045d685730fd23c1c5898b99079a1944118902a80c700045d684c3209606c202fc6d50dae01da028c193050e0a24693404b80d63e82023c5670ca2035c24f40418ade435201dc12f21fe40e429381cd05ca032c0e081d3017611ba01bc12f099240e429384e7096210f40e18163017100c604280d3006205a42148de2806310d46ef402b8002277a014c001172e0d4c5a740218002461a00fc56b0541007604881308033000453d80bf1519005e89b86de802b0d246ed4013800244f2005cba50003000400a8037002a004c00581f303ea005c0008121169a471c03f8f7112750056000801700a2004c0008e0b002e002c0fa81f307ba081c00f400b80160004062812100660af2005c075002e023400b8e4b0026002c034898e8017005c0058019002a1b640099023003a207c0f881a68033004c4bf81f113f5005603a80190026005c000800b008204345d540138042147c0108013005600dc01480150042392c00980310432012a018c0210026031425d80751c96005401880471e1200a411a803b00be2cdc59d8557037205ec3108287033d017e01d81cb00ea392c00a8031008e3c2401483c30ac200ac1eb805f0372062c10882830fc20d0c0ef405f80560084009800b006200547258b6316be02640da8b510fc2184a01dc0750042392c00a8031008e3c240148235001600ac2b08ab715662aa4040818a805301d400a80211c96004c0148075002a00847258031168e155c2b08013018a00ac2c187e11c2a20b40578f090372188401b90f50076282a014c5150a3a2d0c04c8b3c802b0084009802b006e00a400a839b00420d4400980c5001612ec2b083c3054e38dc3cb87990c8e20b470c90250d2e017c2ab821120b2143c28e8621052a3ff43388a3509f23a0a02fc02100260054153879f0f72002c02f8029148e292c04c862f1471017e010851f002a0084153879f0f72161c25080130ac21e6c3898351073638dc323863d17aa053c338403180620082014c015073600841a880130056158c1e0905d04961e5c0679167018a12ec07e80b300c601fc3d183830051) (ReplayFast.packedGroup 6 0x1601784c30dfa399481b83d1000900be03a840300520534027815f02d100a60149035005e0c04014402f808e00bc002806900c62a1c884895a80d300bc0148069073e01b451a89bb0fd20d5c58c801f176901b61cf802f017603644a3406981ea28e2031c02f000a011c0318bbd221226fa031c56f008e00bc1cf80eb055238dc04f87970d3a385406890d5055a2c62023c029005e130c02380450009011e8258028805f046c01780a28053000c014806d00d200a4036834d00060f74042839f01bd00a6201804700060f7408c8085073e05d4014816907820204031800107ce1e6470c828d207601d2040c4030596011a014c1191d9a0274040802900c505d620180470232046c76682cb00c500a61df800307ba0464042839f0052421c1058168823305d4001808502320e7c0b4817b0b4e064a0bdc003010a0e7c08c8169046a01b408d83c307ba07d41f38797036a018c79a808082eb000c05183dd1c96082c714817a82bf009c02340bb873e1b641e183dd205620e43d080a307ce07d471483291041028e08d806901ea01b2034c11b00d2028c20180bb059616ec4b740bb8fd216ec4c040a380d2028c08d87e9080602ec58e82cb15b102ee1cd869f069a0f0c34386b3102e14dc12e81971f9101a634f834d061e046c1ee86ff0416392c1b780690cf5028e08d8e4b08061fa457782cb155900be0118002804f009c0af87991062076c08d8003010a0e947f8806d005e0534165905d0002018a017cdab0175009e0af81db02361cfc8b6813d106215bc1e78e4b021e028c0c48ff1005e1bc40368697004e2e541d5901d150d028e3cc873f03b6046c5a891a3014636a45dc415f9c320a340af8e150f2e043c04281db0236072c7258b5123462e6405183ab042a01b480e8a8a82bf386414681db023611a41e7810f010a130c6da8bbd000a42b4022802c821f40d400140a3963a057c5cc402f878600bc05140eb87ba0d5c4108e29031a260479a89b8805f0d0c14682cb039e207c0368e15005e45fc8448a63019e130c11e91b9024a38a206cc5670d3a0d5c04f406d80da0c040d0406d800a03645b381a102361fa457e82cb00d90366027811b03421bf42619037000901b62018aba80bf01b46ad840500be056406c405f880a1cc4798845f0c0e043c02f840f1ab60cb40368e7701d6043c1c4832d00da39d2089c3c30145043e6ad8731080a1424303832d00da39dc2d28175020604043319157022619c206cc16d020500163578ed3000902a62308ffb0dc5005e34383a30db20b9c06c809b021e0d4c07a81b303020b240be80170151060637f81b306de1a7c33d417b8dfe35d4105826a81b3013c0e081db021e0eac6e980ab0ab245d40d9901d01b1043e0e0856f0d0e0e8c36c809b0dfe0d4c0bd81bf04a207bc3cc85031c6e38642ac86470dba02ac310810e82f705f40bd8403038505f62ac903b015505ee04d9175036606a40b7c36303ed05766eb80ae829702446eb81c0802b1a7c1e4834905aa20b43c180150f161bbc19081c104da40ca087c4bb0ce5039634f819e81c30e7c1d280fa81bf02040a69165034100de01b803a8043000c06f81291c4a000c07080df025203940bd81510042066416480890ade072c09c82d502a20e6c1de869f204a34b441888330ef61e1c19082a5037a032408782f70d0243fa072c003033203840a8802101be04a409c80e504160222072c6a12086052c19f80cf0f1230343e881810109038600180df1f3604a206fc00301be06647258139080205ea06fc17d02ba0224072815101be038415e8eb7037a030c165810e81cb15d4072816e8303086c05c417d82ba000c027808882bb05740be81cb000606641e38143030204e416a834707e60c2c73281bd071a15bc0c3831f0f0a1e2410a8745021e079406181bb043e033c12c80f8830f15bc0de819902860f1c34f83230f121e1c3a2883303ca0ac437a418180061e94063417d800600fc0f790830331057600186ff0df2066434f82ff1c9604e2030c19f080205f2003c15f000e060403086970662374c0ae804f005642ec4188e19030b060c8a480c0830705241468146800f44bc1af823700c20cc41e983eb1b423d3c1c381af2082038c2fe866104c6001c11484cb1ea106060018dab018d01860af8060811b068c79040618616018409e818280c3060404680cf03060cb4161866502020184238408d830202340c1c47103020d841988ceb01ce05aa046c35f011a121c3a288371c3a191c16f847083030f5c727417187ae3dfa0b5c3d70475054e2fc853a820f0d2c1a881b080d301a4343808481470e7405183e6820b203409d406f80de0d042478df481af026c05081bd038206cc1cf856d04bd023e0c0808f01ae060c0cd8d4c81af34340c38d06807b00f46ee409f878605aa049c149038a065420081108093012408140798972082c03c408d8056013e21d808d075e396c05a80bd020a024c7c981ab0202013c8d7401981b6006406a409381ca054a046c3ab03ae095c01a83ab203a0f5405e816d018602d4083808d05c209ec2d985ad0d560742027c185075603d4009804f16023daa027cf930d5e06140ef84490cca076c1ee81ab035a01b425d802d098205c429a90a10e9234846e1804f1bed02361ea808d1eb607ac04f8f92811b0f541d5854b1cfe)))) (q (q (ReplayFast.packedGroup 6 0x1d48188035018a0bbc027403581fe038c15e401f80b2002c2b5804d00020e7c0098003006a014c06182092222035c023801e806b0164000839f0026014402781f5006901460268023018a2034023836f00a101660168023018a01347658013169a063c1488292809b100c0098003009a07141658075002200b40908058809b002c2b5840300020e7c0098003009a014c02d82cb01ad016e090801100b3031401190310579014e009810d04be0442026c00b0ad6100c31080010026014c40f882d03ea01340854053873e355c027c013034e08d40b3400b8016025c000839f00260202008c0f10002004c01580d300220332026c001009a07bc0888113034d013600080e104690126088828d034d01160008013033e055c0a7824301f5003e186800e80030084001803f0172000400980891c4a04a40f78f35037a063406340018042000c0098089007e00040f7812902de031a000c021000602e40098089008a000c09c80eb0172008c001803f0026022437f800120ba096c6c340459e6a06f201ec10f002711b410580f500261abc027805303ea00f2021c043009100e60bf80d106a203d40ad402986aa0d3c0d8400fa1fe0114007800302ca149c37f82bb000e0d847a781c70346079a007c03906c60d743a98003011a068c0118675005213fc0078f0b0b520b8c1eb8f3100dd00e6798875302ca016c19e86a70d52149c001802300520b6c09a8ef505ba13fa014d17300b219da011c4c3000612ec2508029004602e40dc81bd004203d405a40238052130c25d8403004600e407a8e4b041607a404940398942029a011c4c3004600a425d80390016053c08e809a807300a426182cb1c9601e201ac28d006a044c0cf403590561e8440f8e15223a447c0ab40298986008c201807f0042038401a84bb098212840148039029e069c11a802d2072389407b8147007607ec0c54039898601fc0108403009a02dc0888629051a166c01c404d898601fc01085590942100c25d8023006a00a472580bb0942100c25d84c3004600d403f8021048600a201cc4c300fe00842ac84a108c211e405681d303ae0a441c1838701f21adc162402981c205840ab8167021a02442ac8629051a11847258825104e056c3be87b7068a0b5423c80ad050a0bd40e94023898600a418780210072013401a8022809b030426184030942013408481c308c20cba026c039098600a4060830f00420a3440f882d009e052a01cc0c1098600a418780210ab212ec20184a103b6072c1e38e5b08e2392c7cd856f015a02bc01680a702860e94314828d103e209c70a87b703ca11e4038846105aa01340504029898611c47258f9b015e00e4027802902c102be03f830b1d0e08e41b840399c9603042618003094202bc01c8060815f130c05b8dab015d030626184bb1c963e6c0a3802d01b2069c6d580c081b3013c1f28166816b00e404440a781fa042408681c300730f3c01c4081801602dc11a809080ff01fc079829103a501fe04084c107ae05c415f82c5035e195406c80a7099203e405e80b5099601fc7c640d981ee40e47ac40a7806a130c2bb80e901f20e240538ea102d9020625d84c1070e0e5413b827908ce3e9c07980e9048203642428080821f0f3c1e181568217205c0b0403988c200e204ec09d00c1041e02581531f0d021604a80848197032c5a6818f1c1612ec062811f0222411c11982cb14c103ae1cd83a302a103a6775810a81bf14c481c812f1c0e44340528383070e0b1c07740d99bea381479e8e3e80ef01dc0664069804e1b42023c04701a2055200ac69f0d0e0e8c00a402387560f4c0b08ced00d2073401180d59c96056a034ce4100d100be017814e81a3011c0cf8347027502fe21f8090800b12343338004817745d40a440a7814e02ea030c061022902ee240846681473d340fe8100805f100c07e80a3005a0d5c26183c3021e392c6da8ae1155e2b74343802e8147028c55e8e25155e0d4c07e84c320962b7435a85bb13d9028e02280fc810b02140db805503f202d40e9409d8dfe0f82042c0851c4a0db2042c1b71f25011e0838046810305cc073824102d501e600b811480ef06a406a407581ae06fa028c27d05020142029c0530dfd01b62b5809080d3056c03681cd00d21b647cd86fe80db0584011806980060222011c69f0db21a1c1d186ff002b008c29b853f0dbe005440f40639fd63ff4249850d08c60672018c1c902ee00b2002c03108be0012030c0170379014e36c8020808f04c41a28144806b013c725803502560c7409e8eb70fd2014c3f48eb7008e03a43f48eb702fe100c049818f020e00841e183db03da156c18e813d00c2069c146881f105a034c379864721d20b140bc83871dd50186030818b02820a3416a881f105a1e0c379831f0c8e08aa030c401017e051a029c14502aa04c40f08136808f018409d402f8ace1a7428c8818805336ac01540278a420012011c3c904e500160028dd30052008c512811b000a009c5ca9109207626aa013c029000a0dcc0a640238052001403c814c800b00a4002811b009e00bc5c88b9308061fa42618023158e2c2408e8076800b00140148b93000a009c014802f1ca6100c5638b091722011c5ca857100a604745cc40478052062434e8b99229a008c5124027805200145c8802f0fd228942018027158d) (ReplayFast.packedGroup 5 0x53c062880d02761a1c75e86210cee43d43048068801f008c00186ff0002004c0ab882d1c3a191c33986750c121884004815503ea00fc725813b0d0e3af441287130da2009c30a80cc8013008c008400187ba008c00980030786000437f80090cea19dc3238621001e07d400b802f103e20b470e806d0de5005e1cf83c307ce38dc3cc853721f9003e1ee80030dfe00240058017001e007a00bc3dd002d007e01186750033012c080400987ba002c01180090023004400bc00b010601541574011820602f4080803b00aa04fc119836300ed002600883dd03ea006430483c30026005c0f780090321005e1ee8001005a2034705818f169a05140e282910596005a00cc60907ba000c37f800b0002008c00c8011003e00ac323865b0bea00d40f7802d242603145a6803303e2137c021807b00c500d61ee81f500020e7c1e18013012207342b586f3106220cc70c87130dbe1b442ac80270132059a015c3dd0002000c37f80190022007c00981f50c12008c3398621005e20943898035039a1b440138615005500d6008802307ba000c37f86730c4200bc40f882d001607bc70e802d012e19445a680b1037d00be1ee80011d86007e00e81ef005a20340f1401d80260072008c3dd03ea00041cf80030dfe0f0c011801300220f9c06787970f32385470c8041017e191c33986211d86007634380d480330f74007800a802300041cf800b0026004400c8091039a070432882cb017e043401c8057005500662b7801100020e7c1e1800b00061bfc0fa83e71c6e027c3cc86470d2e386433986750c423da476185590d02037400c80ab059600ba00cc0030dfe007440685fb01390046000839f0786002c00183d7053e00442b781f50b420f9c71b80b30f2e191c11b8241234a017413c86ff06ea04cc0f9807c8023002c000839f0026004432381f5017d00460098dc50055002e022801f00020044005803d006a00640ec80cb0192069c0c48110803315bc0648019019e07740ca80db02460bbc0c54019804603248dc818f003100d601b800b010a00d201bc01f0046002c01b816302b205b407f8103011608ca01bc00b01da00da022c0130056004c0b08091003e0004005882f10623864064810d051a048c0b3401f8022007c00981c10046002c165810d0077030c80a8102803f002c00f90b1001601dc1b480950046004c155812d00e646e200fc0110016000c00f807700c202541658111021215440ca8035861a00ea00fce7300150046005840320760112005c0130016055c0aa819f0806039402282ff0209002e0118001073e002c00980030ad60164008801f03de058420180530596)) (q (ReplayFast.packedGroup 4 0x2e0118003001a008c013800b0202040c05280132136019c0d280030002283400d848d07ae00c4274805f0dca3e847268106802700840014009818a004a001c0030011004e72a801f098203fc00981a31f0d004e00881030882005a000c013181a087401080008027004c00440038046000c015401580460072004c02300120054051401d803a002c015c011014500a600a80088003037c00040279f2a0002010c2b50001007e1478000801b0034000401da06e000200bc3e9000100562b88000802714c400040118a5e0002007c6f70001002e2c9800080131634000400780ca3e82001c5230003000400580210026374c0018009001e00740b380070ab20a3436d810d0c42030c5328f56801f0004010800b0012003c0018dd30d3e392c20182ff0305003e6e98403009100267258003000200a4412881f105a002c0108007039615bc70e90bb1fe2403c34c81b10d0e100c08880091ba6069c2ac8f93016e045c0548eed05ae1dda004c00100421a1c1d1800b03aa1a6434d877d1f2602dc08b864905f6083c20f40078026058400a815a800700040058dd3005a00047cd800a8003000419880030002001c03084031ba636ac004881f105a0572004c1850006031a000c4030002008c001803f0dfe03ec00481f502aa003c409881f051a) (q (ReplayFast.packedGroup 2 0x8c004810102060294009800100d603ba000c001004600240808003001a0e4a000c023001204040738103000600043388675001600b400880048017000c011810102060294008849100160094093808e8013000c04380150046005c210800f080604940048152802f008c001844b0051001e01180070031) (ReplayFast.packedGroup 0 0xc011800d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32939 : (runProg 6 (evenMask 217) (s32939,get4 s32939 0) p32939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h35 h60 h63 h64 h72 h78 h80 h88 h99 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s32939 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5227 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1733 u42 42),Z6072,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2614 113),Z7849,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4235,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u24 Z1098 24),(R Z5371 u20 20),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1954,Z6392,Z1954,Z1954⟩,Z2946⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4506,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1348,(R Z5524 u103 103),Z1348,Z1348⟩,⟨(R u99 Z2224 99),(R Z6749 u80 80),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3317⟩,⟨⟨Z566,Z4969,Z566,Z566⟩,⟨(R (R u29 Z1483 29) u61 61),Z5675,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2456 u64 64),(R Z7462 u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z928,Z5253,Z928,Z928⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6156,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,Z2734⟩,⟨⟨(R u1 Z195 1),Z4314,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),(R Z5423 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2030,Z6512,Z2030,Z2030⟩,(R u60 Z3009 60)⟩,⟨⟨Z488,Z4599,Z488,Z488⟩,⟨Z1382,Z5553,Z1382,Z1382⟩,⟨(R u60 Z2262 60),Z6867,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3359⟩,⟨⟨Z583,Z4993,Z583,Z583⟩,⟨(R u29 Z1505 29),Z5723,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2497 49),Z7514,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4062,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z979,Z5283,Z979,Z979⟩,⟨(R u99 Z1848 99),Z6240,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u120 Z2776 120)⟩,⟨⟨(R u72 Z286 72),Z4362,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1196 u88 88),Z5448,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 (R u72 Z2075 72) 120),(R Z6568 u64 64),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,(R u60 Z3062 60)⟩,⟨⟨Z517,Z4924,Z517,Z517⟩,⟨Z1412,(R Z5600 u103 103),Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R Z7195 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3463⟩,⟨⟨(R Z613 u80 80),(R Z5021 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5790 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),Z7586,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4114,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1036 u88 88),(R Z5328 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z1873 45),(R Z6320 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u120 Z2871 120)⟩,⟨⟨(R u72 Z328 72),Z4435,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1292 93),Z5479,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2178 106),Z6664,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z546,(R Z4946 u20 20),Z546,Z546⟩,⟨Z1445,Z5638,Z1445,Z1445⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7412 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3501⟩,⟨⟨Z747,(R Z5206 u20 20),Z747,Z747⟩,⟨(R u24 Z1614 24),Z5988,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u113 Z2557 113),Z7742,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3818,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5235,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1737 u42 42),Z6088,(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2628⟩,⟨⟨Z176,(R Z4258 u20 20),Z176,Z176⟩,⟨(R u24 Z1111 24),(R Z5377 u20 20),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1962,Z6412,Z1962,Z1962⟩,(R u60 Z2961 60)⟩,⟨⟨(R u1 Z420 1),(R Z4523 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1355,Z5532,Z1355,Z1355⟩,⟨(R u99 Z2233 99),Z6772,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3323⟩,⟨⟨Z570,Z4974,Z570,Z570⟩,⟨(R u93 Z1488 93),(R Z5685 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2461 u64 64),(R Z7469 u80 80),(R Z2461 u64 64),(R Z2461 u64 64)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,(R Z5260 u103 103),Z934,Z934⟩,⟨Z1831,(R Z6176 u80 80),Z1831,Z1831⟩,Z2754⟩,⟨⟨(R u65 Z233 65),Z4326,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1154 24),Z5431,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2041,Z6525,Z2041,Z2041⟩,Z3045⟩,⟨⟨(R u106 Z495 106),(R Z4627 u103 103),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1388,(R Z5564 u103 103),Z1388,Z1388⟩,⟨Z2273,Z6951,Z2273,Z2273⟩,Z3382⟩,⟨⟨Z591,Z5000,Z591,Z591⟩,⟨(R u93 Z1528 93),Z5738,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),Z7523,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,Z5298,Z986,Z986⟩,⟨(R u99 Z1852 99),Z6264,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u63 Z2801 63)⟩,⟨⟨(R u78 Z290 78),Z4382,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1200,Z5455,Z1200,Z1200⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6616,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u60 Z3072 60)⟩,⟨⟨Z524,Z4928,Z524,Z524⟩,⟨(R u60 Z1417 60),Z5608,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2319 109),Z7285,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3469⟩,⟨⟨(R Z617 u80 80),(R Z5030 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5809,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2529 49),(R Z7629 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4195,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1040 u88 88),(R Z5338 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1924,(R Z6336 u80 80),Z1924,Z1924⟩,(R u120 Z2878 120)⟩,⟨⟨(R u72 Z334 72),Z4450,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1309,Z5494,Z1309,Z1309⟩,⟨(R (R u106 Z2185 106) u110 110),Z6680,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R Z3208 u110 110)⟩,⟨⟨Z551,Z4953,Z551,Z551⟩,⟨Z1453,Z5654,Z1453,Z1453⟩,⟨(R u45 Z2395 45),(R (R Z7422 u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3528⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5211,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1639,Z6008,Z1639,Z1639⟩,⟨(R u49 Z2576 49),Z7761,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z903,(R Z5239 u103 103),Z903,Z903⟩,⟨(R Z1761 u97 97),Z6108,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u120 Z2661 120)⟩,⟨⟨Z181,(R Z4274 u20 20),Z181,Z181⟩,⟨Z1138,(R (R Z5392 u20 20) u103 103),Z1138,Z1138⟩,⟨(R Z1972 u110 110),Z6432,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2990⟩,⟨⟨(R u65 Z446 65),Z4554,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,Z5537,Z1363,Z1363⟩,⟨Z2247,Z6798,Z2247,Z2247⟩,Z3331⟩,⟨⟨Z575,Z4981,Z575,Z575⟩,⟨(R u93 Z1493 93),Z5708,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7475 u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z959 u20 20),Z5268,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1835,Z6204,Z1835,Z1835⟩,(R u120 Z2762 120)⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4334,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1167,(R Z5435 u103 103),Z1167,Z1167⟩,⟨Z2067,Z6541,Z2067,Z2067⟩,(R Z3049 u124 124)⟩,⟨⟨Z499,Z4675,Z499,Z499⟩,⟨Z1396,Z5587,Z1396,Z1396⟩,⟨(R u106 Z2281 106),Z7087,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3422⟩,⟨⟨Z599,Z5006,Z599,Z599⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5756,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2514 113),Z7542,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3656⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,⟨Z1019,(R Z5314 u20 20),Z1019,Z1019⟩,⟨Z1856,Z6280,Z1856,Z1856⟩,(R u63 Z2807 63)⟩,⟨⟨Z314,Z4402,Z314,Z314⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),Z5462,(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2122 109),Z6632,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z536,Z4935,Z536,Z536⟩,⟨Z1425,Z5615,Z1425,Z1425⟩,⟨(R u109 Z2325 109),Z7312,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3488⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5045,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1580 93),Z5855,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2549 113),Z7716,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4206,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u93 Z1070 93),(R Z5347 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,Z6352,Z1943,Z1943⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R u72 Z380 72),Z4471,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1323,Z5512,Z1323,Z1323⟩,⟨(R Z2210 u35 35),Z6692,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z557,Z4957,Z557,Z557⟩,⟨(R Z1463 u124 124),Z5661,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2409 109),(R Z7440 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3546⟩,⟨⟨Z784,Z5216,Z784,Z784⟩,⟨(R (R Z1656 u80 80) u88 88),Z6024,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z7810,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z920,Z5248,Z920,Z920⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6140,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u72 Z186 72),(R Z4294 u20 20),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1143 u88 88),Z5418,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1998 u35 35),(R Z6448 u64 64),(R Z1998 u35 35),(R Z1998 u35 35)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z473,Z4571,Z473,Z473⟩,⟨Z1374,Z5545,Z1374,Z1374⟩,⟨(R u60 Z2252 60),Z6842,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3351⟩,⟨⟨Z579,Z4986,Z579,Z579⟩,⟨Z1500,Z5715,Z1500,Z1500⟩,⟨(R u49 Z2492 49),(R (R Z7485 u64 64) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z968,Z5275,Z968,Z968⟩,⟨(R Z1840 u35 35),Z6220,(R Z1840 u35 35),(R Z1840 u35 35)⟩,(R u120 Z2772 120)⟩,⟨⟨(R u72 Z277 72),Z4346,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1191,Z5443,Z1191,Z1191⟩,⟨(R u72 Z2071 72),Z6556,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4703,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1408,Z5593,Z1408,Z1408⟩,⟨(R u45 Z2298 45),(R Z7169 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3437⟩,⟨⟨Z606,(R Z5013 u103 103),Z606,Z606⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5766 u103 103),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7559,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4091 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1029,(R Z5318 u20 20),Z1029,Z1029⟩,⟨Z1860,(R Z6296 u80 80),Z1860,Z1860⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R Z321 u8 8),Z4422,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1278,Z5471,Z1278,Z1278⟩,⟨(R u106 Z2170 106),Z6648,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3158⟩,⟨⟨Z542,(R Z4941 u20 20),Z542,Z542⟩,⟨Z1440,Z5623,Z1440,Z1440⟩,⟨(R u45 Z2337 45),(R Z7400 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3495⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z5196 u20 20),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 Z1591 93),Z5968,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),Z7730,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3738⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4218,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1083 93),(R Z5357 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1948,Z6376,Z1948,Z1948⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4491,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1330,Z5519,Z1330,Z1330⟩,⟨(R Z2215 u35 35),Z6704,(R Z2215 u35 35),(R Z2215 u35 35)⟩,(R u120 Z3305 120)⟩,⟨⟨Z562,Z4964,Z562,Z562⟩,⟨(R u29 Z1473 29),Z5667,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,(R Z7446 u80 80),Z2435,Z2435⟩,Z3563⟩,⟨⟨(R Z802 u8 8),Z5223,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6048,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7835,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5229,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1734 u42 42),Z6076,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z7852 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u72 Z172 72),Z4246,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 Z1099 24),(R Z5373 u20 20),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1956,Z6396,Z1956,Z1956⟩,(R u60 Z2947 60)⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4507,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1349,Z5526,Z1349,Z1349⟩,⟨Z2225,Z6753,Z2225,Z2225⟩,Z3318⟩,⟨⟨Z567,Z4970,Z567,Z567⟩,⟨(R u93 Z1484 93),Z5678,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2458 u64 64),(R Z7464 u80 80),(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z930,Z5256,Z930,Z930⟩,⟨Z1818,Z6164,Z1818,Z1818⟩,Z2742⟩,⟨⟨(R u1 Z206 1),Z4315,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1148,Z5425,Z1148,Z1148⟩,⟨Z2031,Z6516,Z2031,Z2031⟩,(R u63 Z3011 63)⟩,⟨⟨(R u106 Z489 106),Z4603,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1383,Z5554,Z1383,Z1383⟩,⟨(R u106 Z2269 106),Z6876,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3372⟩,⟨⟨Z584,(R Z4994 u103 103),Z584,Z584⟩,⟨(R u29 Z1507 29),(R Z5726 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2498 49),Z7517,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,(R Z5286 u103 103),Z980,Z980⟩,⟨(R u99 Z1849 99),Z6244,(R u99 Z1849 99),(R u99 Z1849 99)⟩,Z2777⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4370,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R Z1197 u88 88),Z5449,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6604,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,(R u60 Z3066 60)⟩,⟨⟨Z518,Z4925,Z518,Z518⟩,⟨Z1413,Z5602,Z1413,Z1413⟩,⟨(R u45 Z2310 45),(R Z7200 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3464⟩,⟨⟨(R Z614 u80 80),Z5023,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5794 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2526 49),Z7616,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4115,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1037 u88 88),(R Z5330 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1905 109),(R Z6324 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2872 120)⟩,⟨⟨(R u72 Z329 72),(R Z4438 u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1293 93),(R Z5482 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2182 106),Z6668,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R Z3183 u61 61)⟩,⟨⟨Z547,(R Z4947 u20 20),Z547,Z547⟩,⟨Z1447,Z5641,Z1447,Z1447⟩,⟨(R u45 Z2386 45),(R Z7415 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3503⟩,⟨⟨Z748,Z5208,Z748,Z748⟩,⟨(R u24 Z1620 24),Z5992,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2558 113),Z7748,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3820,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z883,Z5236,Z883,Z883⟩,⟨(R u106 Z1749 106),Z6092,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u60 Z2642 60)⟩,⟨⟨(R u72 Z178 72),(R Z4262 u20 20),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1114,(R Z5380 u20 20),Z1114,Z1114⟩,⟨Z1963,Z6420,Z1963,Z1963⟩,(R u106 Z2978 106)⟩,⟨⟨(R u65 Z434 65),Z4531,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z5533,Z1356,Z1356⟩,⟨(R u99 Z2235 99),(R Z6782 u80 80),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3325⟩,⟨⟨Z572,Z4977,Z572,Z572⟩,⟨(R u93 Z1489 93),Z5693,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2478,(R Z7470 u80 80),Z2478,Z2478⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,Z5262,Z936,Z936⟩,⟨Z1832,Z6180,Z1832,Z1832⟩,(R Z2755 u56 56)⟩,⟨⟨(R Z244 u77 77),Z4327,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u24 Z1155 24),Z5432,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6528,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u78 Z496 78),(R Z4631 u103 103),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1391,Z5572,Z1391,Z1391⟩,⟨Z2275,Z6987,Z2275,Z2275⟩,Z3385⟩,⟨⟨Z593,Z5002,Z593,Z593⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5741,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2510 113),Z7539,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z988,Z5301,Z988,Z988⟩,⟨(R u99 Z1853 99),Z6268,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u63 Z2802 63)⟩,⟨⟨(R u78 Z291 78),Z4387,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u24 Z1203 24),(R Z5456 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6620,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z531,(R Z4929 u103 103),Z531,Z531⟩,⟨Z1419,(R Z5609 u103 103),Z1419,Z1419⟩,⟨(R u109 Z2320 109),(R Z7299 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3470⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5031 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),(R Z5823 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),Z7630,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4198,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1041 u88 88),(R Z5340 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1936,(R Z6340 u80 80),Z1936,Z1936⟩,(R u120 Z2880 120)⟩,⟨⟨Z340,Z4451,Z340,Z340⟩,⟨Z1311,Z5501,Z1311,Z1311⟩,⟨(R (R u106 Z2187 106) u110 110),Z6681,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R Z3209 u110 110)⟩,⟨⟨Z554,Z4954,Z554,Z554⟩,⟨Z1456,(R Z5655 u103 103),Z1456,Z1456⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7434 u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3531⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5212,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6012,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R Z7767 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z905 u20 20),Z5242,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u99 Z1799 99),Z6120,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u120 Z2667 120)⟩,⟨⟨Z182,(R Z4278 u20 20),Z182,Z182⟩,⟨Z1139,(R Z5403 u20 20),Z1139,Z1139⟩,⟨(R Z1974 u110 110),Z6436,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u106 Z2991 106)⟩,⟨⟨(R u65 Z447 65),Z4555,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,Z5540,Z1368,Z1368⟩,⟨(R u60 Z2248 60),Z6832,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3333⟩,⟨⟨Z576,Z4982,Z576,Z576⟩,⟨(R u93 Z1495 93),(R Z5709 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2487 u80 80) u110 110),(R Z7477 u80 80),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z960 u20 20),(R Z5269 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1836,Z6208,Z1836,Z1836⟩,(R u120 Z2763 120)⟩,⟨⟨(R Z270 u8 8),Z4335,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1174,Z5437,Z1174,Z1174⟩,⟨(R u120 Z2068 120),Z6544,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u106 Z500 106),Z4686,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1400,Z5588,Z1400,Z1400⟩,⟨(R u106 Z2283 106),(R Z7106 u64 64),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3424⟩,⟨⟨Z600,Z5007,Z600,Z600⟩,⟨(R u93 Z1533 93),Z5759,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),Z7543,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4083,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,(R Z5315 u20 20),Z1023,Z1023⟩,⟨Z1857,Z6284,Z1857,Z1857⟩,(R Z2810 u56 56)⟩,⟨⟨Z315,Z4403,Z315,Z315⟩,⟨Z1254,Z5464,Z1254,Z1254⟩,⟨(R u109 Z2128 109),Z6636,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z537,(R Z4937 u20 20),Z537,Z537⟩,⟨(R u60 Z1426 60),(R Z5617 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z7330,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3489⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z5049,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1581 93),Z5956,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),(R Z7717 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3724⟩⟩,⟨⟨⟨Z141,Z4211,Z141,Z141⟩,⟨(R u93 Z1076 93),(R Z5352 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1945,Z6360,Z1945,Z1945⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨(R u72 Z383 72),Z4479,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1327,(R Z5513 u103 103),Z1327,Z1327⟩,⟨(R Z2211 u35 35),Z6693,(R Z2211 u35 35),(R Z2211 u35 35)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z558,(R Z4958 u103 103),Z558,Z558⟩,⟨(R Z1464 u124 124),Z5663,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2412 109),(R Z7442 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3547⟩,⟨⟨Z787,Z5217,Z787,Z787⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6028 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),(R Z7817 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z5249,Z921,Z921⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6144,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,(R u113 Z2708 113)⟩,⟨⟨Z187,(R Z4295 u20 20),Z187,Z187⟩,⟨(R Z1144 u88 88),Z5419,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1999 u35 35),Z6496,(R Z1999 u35 35),(R Z1999 u35 35)⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4583,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1376,Z5546,Z1376,Z1376⟩,⟨(R u60 Z2259 60),Z6856,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3352⟩,⟨⟨Z580,Z4989,Z580,Z580⟩,⟨(R u29 Z1501 29),(R Z5717 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2493 49),(R Z7486 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4054,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,(R Z5277 u103 103),Z969,Z969⟩,⟨(R u99 Z1845 99),Z6224,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u120 Z2773 120)⟩,⟨⟨(R u78 Z282 78),Z4347,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1192,Z5444,Z1192,Z1192⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6560,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4921 u20 20),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1409,Z5596,Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R Z7173 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3439⟩,⟨⟨Z607,Z5015,Z607,Z607⟩,⟨Z1553,Z5774,Z1553,Z1553⟩,⟨Z2522,Z7564,Z2522,Z2522⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4099,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1030,(R Z5321 u20 20),Z1030,Z1030⟩,⟨Z1861,(R Z6300 u80 80),Z1861,Z1861⟩,(R u120 Z2867 120)⟩,⟨⟨(R Z323 u8 8),Z4427,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1281 93),(R Z5473 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2171 106),(R Z6652 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z543,(R Z4942 u20 20),Z543,Z543⟩,⟨Z1441,(R Z5626 u103 103),Z1441,Z1441⟩,⟨Z2382,(R Z7403 u80 80),Z2382,Z2382⟩,Z3496⟩,⟨⟨Z724,(R Z5198 u20 20),Z724,Z724⟩,⟨(R u93 Z1593 93),(R Z5972 u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),(R Z7731 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4219,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1091,(R Z5358 u20 20),Z1091,Z1091⟩,⟨Z1949,Z6380,Z1949,Z1949⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4493,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1333,Z5521,Z1333,Z1333⟩,⟨(R u99 Z2217 99),(R Z6708 u64 64),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3306⟩,⟨⟨Z563,Z4966,Z563,Z563⟩,⟨(R u29 Z1475 29),Z5670,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2446,(R Z7451 u80 80),Z2446,Z2446⟩,Z3564⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z5224,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6052,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),Z7844,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5230,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z6080,Z1735,Z1735⟩,(R u113 Z2616 113)⟩,⟨⟨(R u72 Z173 72),Z4247,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 Z1107 24),(R (R Z5374 u20 20) u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1957,(R Z6400 u64 64),Z1957,Z1957⟩,(R u60 Z2950 60)⟩,⟨⟨Z406,Z4515,Z406,Z406⟩,⟨Z1353,Z5527,Z1353,Z1353⟩,⟨(R u99 Z2229 99),Z6757,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3319⟩,⟨⟨Z568,(R Z4971 u103 103),Z568,Z568⟩,⟨(R u93 Z1485 93),(R Z5681 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2459 u64 64),(R Z7466 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3574⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3876,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z932,Z5258,Z932,Z932⟩,⟨Z1829,(R Z6168 u64 64),Z1829,Z1829⟩,Z2743⟩,⟨⟨(R u65 Z221 65),Z4318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1149 24),Z5426,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2032,Z6520,Z2032,Z2032⟩,(R u63 Z3018 63)⟩,⟨⟨(R u78 Z491 78),Z4614,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1384,Z5557,Z1384,Z1384⟩,⟨(R u106 Z2270 106),(R Z6944 u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3375⟩,⟨⟨Z585,Z4996,Z585,Z585⟩,⟨(R u29 Z1509 29),(R Z5727 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),Z7519,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4066,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z981,(R Z5287 u103 103),Z981,Z981⟩,⟨(R u99 Z1850 99),Z6252,(R u99 Z1850 99),(R u99 Z1850 99)⟩,Z2785⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4374,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R Z1198 u88 88),Z5452,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,Z6608,Z2083,Z2083⟩,(R u60 Z3067 60)⟩,⟨⟨Z519,Z4926,Z519,Z519⟩,⟨Z1414,Z5603,Z1414,Z1414⟩,⟨(R (R u45 Z2312 45) u61 61),Z7207,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3465⟩,⟨⟨Z615,Z5024,Z615,Z615⟩,⟨(R u29 Z1564 29),Z5802,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),Z7625,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4190 u20 20),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1038 u88 88),(R Z5331 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1906 109),(R Z6328 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2874 120)⟩,⟨⟨(R u72 Z331 72),Z4446,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1299 93),(R Z5483 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6672 u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,Z3195⟩,⟨⟨Z548,(R Z4950 u20 20),Z548,Z548⟩,⟨Z1450,Z5645,Z1450,Z1450⟩,⟨(R u45 Z2393 45),(R Z7419 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3505⟩,⟨⟨Z750,Z5209,Z750,Z750⟩,⟨(R u24 Z1623 24),Z6000,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2574,Z7749,Z2574,Z2574⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z900,Z5237,Z900,Z900⟩,⟨(R u106 Z1753 106),Z6096,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨(R u72 Z179 72),(R Z4266 u20 20),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1120,(R Z5385 u20 20),Z1120,Z1120⟩,⟨Z1969,Z6424,Z1969,Z1969⟩,Z2979⟩,⟨⟨(R u65 Z440 65),Z4535,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,(R Z5534 u103 103),Z1358,Z1358⟩,⟨Z2238,(R Z6786 u80 80),Z2238,Z2238⟩,Z3327⟩,⟨⟨Z573,Z4979,Z573,Z573⟩,⟨(R u93 Z1490 93),Z5696,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7472 u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z957 u20 20),Z5263,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1833,Z6184,Z1833,Z1833⟩,(R Z2756 u56 56)⟩,⟨⟨Z247,Z4330,Z247,Z247⟩,⟨(R u24 Z1158 24),Z5433,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6532 u64 64),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u78 Z497 78),(R Z4642 u103 103),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1394,Z5575,Z1394,Z1394⟩,⟨Z2277,Z7029,Z2277,Z2277⟩,Z3413⟩,⟨⟨Z594,Z5003,Z594,Z594⟩,⟨(R u93 Z1530 93),Z5745,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2511 113),Z7540,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4074,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1017,Z5305,Z1017,Z1017⟩,⟨(R u99 Z1854 99),Z6272,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u63 Z2804 63)⟩,⟨⟨(R u78 Z293 78),Z4399,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),Z5458,(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6624,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z533,Z4931,Z533,Z533⟩,⟨(R u60 Z1420 60),Z5611,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2322 109),(R Z7300 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3471⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5034 u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5826 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2531 49),(R Z7631 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4202,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,(R Z5341 u20 20),Z1042,Z1042⟩,⟨Z1937,(R Z6344 u80 80),Z1937,Z1937⟩,(R u120 Z2883 120)⟩,⟨⟨Z343,Z4462,Z343,Z343⟩,⟨Z1321,Z5510,Z1321,Z1321⟩,⟨Z2189,Z6684,Z2189,Z2189⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z555,Z4955,Z555,Z555⟩,⟨(R Z1461 u124 124),Z5657,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2397 45),(R Z7437 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3540⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5213,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1654 u88 88),Z6016,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2579 49),Z7797,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z906 u20 20),Z5245,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u99 Z1800 99),Z6128,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u120 Z2673 120)⟩,⟨⟨(R u72 Z184 72),(R Z4290 u20 20),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1140,(R Z5406 u20 20),Z1140,Z1140⟩,⟨(R Z1976 u110 110),Z6440,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z455 u77 77),Z4567,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1369,Z5542,Z1369,Z1369⟩,⟨Z2249,Z6840,Z2249,Z2249⟩,Z3335⟩,⟨⟨Z577,(R Z4983 u103 103),Z577,Z577⟩,⟨(R u93 Z1497 93),Z5711,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),(R Z7481 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z962,Z5271,Z962,Z962⟩,⟨Z1837,Z6212,Z1837,Z1837⟩,(R u120 Z2764 120)⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4338 u103 103),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1186,Z5438,Z1186,Z1186⟩,⟨(R u72 Z2069 72),Z6548,(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u106 Z501 106),Z4687,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1406,Z5589,Z1406,Z1406⟩,⟨(R Z2293 u124 124),Z7165,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3427⟩,⟨⟨Z601,Z5010,Z601,Z601⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5762 u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2517 113),Z7544,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4087,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1024,(R Z5316 u20 20),Z1024,Z1024⟩,⟨Z1858,Z6288,Z1858,Z1858⟩,(R u120 Z2817 120)⟩,⟨⟨Z317,Z4414,Z317,Z317⟩,⟨(R u29 Z1255 29),Z5467,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2164 106),Z6640,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z539,(R Z4938 u20 20),Z539,Z539⟩,⟨(R u60 Z1429 60),Z5619,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2331 45),Z7390,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3491⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R Z5193 u20 20),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1582 93),Z5960,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2551 113),Z7724,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3733⟩⟩,⟨⟨⟨Z156,Z4214,Z156,Z156⟩,⟨(R u93 Z1077 93),(R Z5353 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,Z6364,Z1946,Z1946⟩,(R u120 (R Z2891 u88 88) 120)⟩,⟨⟨(R u72 Z386 72),(R Z4482 u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1328,Z5515,Z1328,Z1328⟩,⟨Z2212,Z6696,Z2212,Z2212⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z559,Z4960,Z559,Z559⟩,⟨(R Z1465 u124 124),(R Z5664 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2421 109),(R (R Z7443 u64 64) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3550⟩,⟨⟨Z796,Z5220,Z796,Z796⟩,⟨(R (R Z1658 u80 80) u88 88),Z6036,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),Z7825,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z923,(R Z5250 u103 103),Z923,Z923⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6148,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,(R u113 Z2713 113)⟩,⟨⟨Z191,(R Z4306 u20 20),Z191,Z191⟩,⟨(R Z1145 u88 88),Z5420,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2001,Z6504,Z2001,Z2001⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R Z483 u42 42),(R Z4589 u103 103),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1380,Z5549,Z1380,Z1380⟩,⟨Z2260,Z6857,Z2260,Z2260⟩,Z3353⟩,⟨⟨Z581,Z4991,Z581,Z581⟩,⟨(R u29 Z1502 29),Z5719,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2494 49),(R (R Z7488 u64 64) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,Z5279,Z970,Z970⟩,⟨(R u99 Z1846 99),(R Z6232 u64 64),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u120 Z2774 120)⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4350,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1193,Z5445,Z1193,Z1193⟩,⟨(R u120 Z2073 120),Z6564,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u60 Z3060 60)⟩,⟨⟨Z512,Z4922,Z512,Z512⟩,⟨Z1410,Z5598,Z1410,Z1410⟩,⟨(R u45 Z2303 45),Z7181,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3460⟩,⟨⟨Z611,Z5016,Z611,Z611⟩,⟨(R u29 Z1554 29),Z5777,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),(R Z7565 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4102,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1031,(R Z5322 u20 20),Z1031,Z1031⟩,⟨Z1862,(R Z6308 u80 80),Z1862,Z1862⟩,(R u120 Z2868 120)⟩,⟨⟨(R Z324 u8 8),Z4431,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u93 Z1286 93),Z5475,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2176 106),Z6656,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z544,(R Z4943 u20 20),Z544,Z544⟩,⟨Z1442,(R Z5627 u103 103),Z1442,Z1442⟩,⟨(R u45 Z2383 45),(R Z7404 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3498⟩,⟨⟨Z729,(R (R Z5200 u20 20) u103 103),Z729,Z729⟩,⟨Z1606,Z5976,Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R Z7732 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3741⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4223 u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1095,(R Z5363 u20 20),Z1095,Z1095⟩,⟨Z1950,Z6384,Z1950,Z1950⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4494,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1344,Z5522,Z1344,Z1344⟩,⟨(R u99 Z2220 99),(R Z6712 u64 64),(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u120 Z3310 120)⟩,⟨⟨Z564,Z4967,Z564,Z564⟩,⟨(R u29 Z1477 29),(R Z5672 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2450,(R (R Z7452 u64 64) u80 80),Z2450,Z2450⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5225,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z6060,Z1712,Z1712⟩,⟨(R u113 Z2612 113),Z7846,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5233,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1736 u42 42),Z6084,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨(R u72 Z174 72),(R Z4254 u20 20),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 Z1108 24),(R Z5376 u20 20),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1960,Z6408,Z1960,Z1960⟩,(R u60 Z2959 60)⟩,⟨⟨(R u1 Z408 1),Z4519,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z5530,Z1354,Z1354⟩,⟨(R u99 Z2232 99),(R Z6764 u80 80),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3320⟩,⟨⟨Z569,Z4973,Z569,Z569⟩,⟨(R u93 Z1486 93),(R Z5682 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2460 u64 64),(R (R Z7467 u64 64) u80 80),(R Z2460 u64 64),(R Z2460 u64 64)⟩,Z3575⟩⟩,⟨⟨⟨Z35,Z3877,Z35,Z35⟩,⟨Z933,Z5259,Z933,Z933⟩,⟨Z1830,Z6172,Z1830,Z1830⟩,Z2744⟩,⟨⟨(R u65 Z227 65),Z4322,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1151 24),Z5429,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2035,Z6524,Z2035,Z2035⟩,Z3041⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4615,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1385,(R Z5561 u103 103),Z1385,Z1385⟩,⟨(R u106 Z2272 106),Z6948,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3378⟩,⟨⟨Z588,Z4997,Z588,Z588⟩,⟨(R u93 Z1527 93),(R Z5730 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),(R Z7521 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4067,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,(R Z5290 u103 103),Z985,Z985⟩,⟨(R u99 Z1851 99),Z6256,(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2787⟩,⟨⟨(R u72 Z289 72),Z4377,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1199 u88 88),Z5454,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2107 u42 42),Z6612,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u60 Z3068 60)⟩,⟨⟨Z522,Z4927,Z522,Z522⟩,⟨Z1416,Z5606,Z1416,Z1416⟩,⟨(R u109 Z2318 109),Z7241,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3467⟩,⟨⟨(R Z616 u80 80),Z5027,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1565 29),Z5805,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z7628,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4194,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1039,(R Z5335 u20 20),Z1039,Z1039⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6332 u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u120 Z2877 120)⟩,⟨⟨(R u72 Z332 72),Z4447,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1307,(R Z5486 u103 103),Z1307,Z1307⟩,⟨(R (R u106 Z2184 106) u110 110),Z6676,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R Z3207 u110 110)⟩,⟨⟨Z550,Z4952,Z550,Z550⟩,⟨Z1451,Z5653,Z1451,Z1451⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7421 u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3506⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5210,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R Z1629 u64 64),Z6004,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2575,(R Z7753 u64 64),Z2575,Z2575⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z901,Z5238,Z901,Z901⟩,⟨Z1754,(R Z6100 u64 64),Z1754,Z1754⟩,(R u120 Z2660 120)⟩,⟨⟨(R u72 Z180 72),(R Z4270 u20 20),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1128,(R Z5388 u20 20),Z1128,Z1128⟩,⟨(R Z1971 u110 110),Z6428,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u106 Z2989 106)⟩,⟨⟨(R u65 Z441 65),Z4547,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,Z5536,Z1360,Z1360⟩,⟨Z2242,(R Z6791 u80 80),Z2242,Z2242⟩,Z3328⟩,⟨⟨Z574,Z4980,Z574,Z574⟩,⟨(R u93 Z1492 93),Z5700,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z7473 u64 64) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z958 u20 20),Z5266,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1834,Z6192,Z1834,Z1834⟩,(R Z2757 u56 56)⟩,⟨⟨Z257,Z4331,Z257,Z257⟩,⟨Z1161,Z5434,Z1161,Z1161⟩,⟨(R (R Z2056 u8 8) u56 56),Z6540,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R Z4643 u103 103),(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1395,Z5579,Z1395,Z1395⟩,⟨(R u106 Z2279 106),(R Z7080 u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3417⟩,⟨⟨Z595,(R Z5004 u103 103),Z595,Z595⟩,⟨(R u93 Z1531 93),Z5755,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),Z7541,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4079,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,(R Z5313 u20 20),Z1018,Z1018⟩,⟨Z1855,Z6276,Z1855,Z1855⟩,(R u63 Z2805 63)⟩,⟨⟨Z300,Z4401,Z300,Z300⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),Z5459,(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2121 109),(R Z6628 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z534,Z4932,Z534,Z534⟩,⟨(R u60 Z1423 60),Z5612,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2323 109),(R Z7305 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3473⟩,⟨⟨(R u78 Z714 78),Z5042,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5830 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2532 49),(R Z7711 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4203,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u29 Z1044 29),(R Z5342 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,(R (R Z6348 u64 64) u80 80),Z1940,Z1940⟩,(R u120 Z2887 120)⟩,⟨⟨(R Z352 u103 103),Z4463,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1322,Z5511,Z1322,Z1322⟩,⟨Z2199,(R Z6688 u64 64),Z2199,Z2199⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z556,Z4956,Z556,Z556⟩,⟨(R Z1462 u124 124),Z5658,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7439 u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3545⟩,⟨⟨Z783,(R Z5214 u103 103),Z783,Z783⟩,⟨(R Z1655 u80 80),Z6020,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2586 49),Z7801,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z907 u20 20),Z5247,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u99 Z1811 99),Z6132,(R u99 Z1811 99),(R u99 Z1811 99)⟩,(R Z2678 u124 124)⟩,⟨⟨(R u72 Z185 72),(R Z4291 u20 20),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1142 u88 88),(R Z5410 u20 20),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1987,Z6444,Z1987,Z1987⟩,Z2999⟩,⟨⟨Z459,Z4570,Z459,Z459⟩,⟨Z1370,(R Z5543 u103 103),Z1370,Z1370⟩,⟨(R u60 Z2250 60),Z6841,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3339⟩,⟨⟨Z578,Z4985,Z578,Z578⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5712,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2491 49),(R Z7484 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z967,Z5272,Z967,Z967⟩,⟨Z1838,Z6216,Z1838,Z1838⟩,(R u120 Z2771 120)⟩,⟨⟨(R u72 Z276 72),(R Z4339 u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1187,Z5441,Z1187,Z1187⟩,⟨(R u120 Z2070 120),Z6552,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u78 Z502 78),Z4702,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1407,(R Z5590 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z7168,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3434⟩,⟨⟨Z605,Z5012,Z605,Z605⟩,⟨(R u93 Z1535 93),(R Z5763 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2519 113),(R Z7545 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4090 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,(R Z5317 u20 20),Z1025,Z1025⟩,⟨Z1859,(R Z6292 u64 64),Z1859,Z1859⟩,(R u120 Z2820 120)⟩,⟨⟨Z320,Z4415,Z320,Z320⟩,⟨(R u29 Z1260 29),Z5468,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2166 106),Z6644,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z541,(R Z4939 u20 20),Z541,Z541⟩,⟨(R u60 Z1432 60),Z5620,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2332 45),(R Z7397 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3493⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R Z5194 u20 20),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1590 93),Z5964,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),Z7725,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4215,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1082 93),(R (R Z5355 u20 20) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1947,Z6372,Z1947,Z1947⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨(R u72 Z392 72),Z4490,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1329,Z5516,Z1329,Z1329⟩,⟨(R Z2214 u35 35),(R Z6700 u64 64),(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R u120 Z3304 120)⟩,⟨⟨Z561,Z4961,Z561,Z561⟩,⟨(R u29 Z1471 29),Z5666,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z7445 u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3555⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z5222,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6044 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),Z7828,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,Z5252,Z924,Z924⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6152,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u113 Z2719 113)⟩,⟨⟨Z194,(R Z4307 u20 20),Z194,Z194⟩,⟨Z1146,Z5422,Z1146,Z1146⟩,⟨(R Z2003 u35 35),Z6508,(R Z2003 u35 35),(R Z2003 u35 35)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u78 Z486 78),(R Z4591 u103 103),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1381,(R Z5551 u103 103),Z1381,Z1381⟩,⟨(R u60 Z2261 60),Z6863,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3357⟩,⟨⟨Z582,Z4992,Z582,Z582⟩,⟨(R u29 Z1504 29),Z5720,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2495 49),Z7493,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4058 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,Z5280,Z972,Z972⟩,⟨(R u99 Z1847 99),(R Z6236 u80 80),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u120 Z2775 120)⟩,⟨⟨(R u72 Z285 72),Z4351,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1195 u88 88),(R Z5446 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u72 Z2074 72),(R Z6565 u64 64),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u60 Z3061 60)⟩,⟨⟨Z513,Z4923,Z513,Z513⟩,⟨Z1411,Z5599,Z1411,Z1411⟩,⟨(R u45 Z2305 45),(R Z7191 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3462⟩,⟨⟨(R Z612 u80 80),Z5019,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1555 29),Z5781,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),Z7581,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4103,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1035,(R Z5327 u20 20),Z1035,Z1035⟩,⟨Z1870,(R Z6312 u80 80),Z1870,Z1870⟩,(R u120 Z2869 120)⟩,⟨⟨(R Z325 u8 8),Z4434,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1287 93),Z5476,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2177 106),Z6660,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z545,(R (R Z4944 u20 20) u103 103),Z545,Z545⟩,⟨Z1444,(R Z5630 u103 103),Z1444,Z1444⟩,⟨(R u45 Z2384 45),(R Z7409 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3500⟩,⟨⟨Z741,(R Z5203 u20 20),Z741,Z741⟩,⟨(R u24 Z1611 24),Z5980,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2556 113),Z7741,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4231,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u24 Z1096 24),(R Z5368 u20 20),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1951,Z6388,Z1951,Z1951⟩,Z2942⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4495,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1347,Z5523,Z1347,Z1347⟩,⟨(R u99 Z2223 99),Z6748,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z565,Z4968,Z565,Z565⟩,⟨(R u29 Z1478 29),Z5674,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2453,(R Z7461 u80 80),Z2453,Z2453⟩,Z3568⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5226,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,Z6064,Z1731,Z1731⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z7848 u64 64),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32939 ok32939)
