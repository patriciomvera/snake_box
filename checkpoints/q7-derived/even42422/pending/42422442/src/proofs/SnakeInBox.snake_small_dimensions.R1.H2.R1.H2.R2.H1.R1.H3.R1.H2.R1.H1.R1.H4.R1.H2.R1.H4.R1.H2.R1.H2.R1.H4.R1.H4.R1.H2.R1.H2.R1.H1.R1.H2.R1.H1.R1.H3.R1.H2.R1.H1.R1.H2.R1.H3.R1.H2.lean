import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s23002 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014320561684532) (lf 57349) (lf 57349)) (node (lf 26941055131661) (lf 9298113881832055013440) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 828737103596027912) (lf 5839167571) (lf 5839167571)) (lf 9298262528114529304756)) (node (node (lf 9597722763) (lf 783709901133512728) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 738675560569667598) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272279) (lf 9076689875064563744782) (lf 15101272279) (lf 15101272279)) (lf 3424537)) (node (node (lf 117110136283283) (lf 7084360459103108497438) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575925) (lf 137999715532836) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457315920) (lf 118759604551736) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359067)) (node (node (lf 1302559) (lf 7896071249239915102252) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 1071965573368102982) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1071947978161913894) (lf 16577781959) (lf 16577781959)) (lf 1134990677303123992))) (node (node (node (lf 1597587) (lf 1008918479804039244) (lf 1597587) (lf 1597587)) (node (lf 1062952877763674252) (lf 1008923970718318670) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632900) (lf 17181016076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852597305)) (node (node (lf 918828891447050372) (lf 7895990173451506008088) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819308711) (lf 1130494775867523092) (lf 12819308711) (lf 12819308711)) (node (lf 2056413) (lf 9002839851673342902292) (lf 2056413) (lf 2056413)) (lf 3309861)) (node (node (lf 10256524826167014998022) (lf 1134993975838097438) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564735) (lf 137999850012710) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 17181491270) (lf 1876131) (lf 1876131)) (lf 3178857)) (node (node (lf 1400995) (lf 117659287601196) (lf 1400995) (lf 1400995)) (node (lf 14564237449) (lf 1130533264412213352) (lf 14564237449) (lf 14564237449)) (node (lf 13429788191944845590604) (lf 1044953867785797680) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 1008913529518686238))) (node (node (node (lf 10000375941) (lf 639043) (lf 10000375941) (lf 10000375941)) (node (lf 1071952929991475342) (lf 738675560167014408) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426915254343) (lf 675618012652552206) (lf 65426915254343) (lf 65426915254343)) (lf 210014640521278)) (node (node (lf 783713206178758790) (lf 954846689524039704) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953542169) (lf 1130511268676403222) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820749) (lf 1107967979624726550) (lf 6241820749) (lf 6241820749)) (lf 3473729)) (node (node (lf 7895918115861830975622) (lf 864790088797028392) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1441187619047702576) (lf 138003205521456) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 135255768875116) (lf 7852630117) (lf 7852630117)) (lf 3391869)) (node (node (lf 10847144904496058220550) (lf 116559910174766) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551710733) (lf 6789041405042750504968) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960527) (lf 9076689904751377694788) (lf 7449960527) (lf 7449960527)) (lf 138549404860456))) (node (node (node (lf 9597689991) (lf 1135024764781297750) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 1130538755527983112) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 747675606690611214) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3416479)) (node (node (lf 3422724115) (lf 86866653413406) (lf 3422724115) (lf 3422724115)) (node (lf 1564861) (lf 1269840) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 130853024677926) (lf 6510338079) (lf 6510338079)) (lf 3391821)) (node (node (lf 101715094446217) (lf 1008923970718318632) (lf 101715094446217) (lf 101715094446217)) (node (lf 1614019) (lf 1130537659237564472) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 140748494602276) (lf 1892455) (lf 1892455)) (lf 878300893584719896)) (node (node (lf 26940786647049) (lf 1135006070466002996) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523139655) (lf 9002749773083725561864) (lf 44535523139655) (lf 44535523139655)) (lf 8389566579) (lf 1008913530592428078)))) (node (node (node (node (lf 1138821) (lf 954870336271843392) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 123158187999296) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309215443) (lf 666609713886167052) (lf 16309215443) (lf 16309215443)) (lf 974951)) (node (node (lf 13624270987) (lf 954846689523728408) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 137998239137806) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622493337) (lf 9003056021156922195982) (lf 123709622493337) (lf 123709622493337)) (lf 3473693)) (node (node (lf 117110136283269) (lf 7896017198347805163550) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074925) (lf 1044925283906158628) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942040) (lf 135252279214136) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490139)) (node (node (lf 105014031999119) (lf 7822338316140471222316) (lf 105014031999119) (lf 105014031999119)) (node (lf 12027736550504384708614) (lf 138003205521488) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 101160438923312) (lf 1908841) (lf 1908841)) (lf 878297595452440606))) (node (node (node (lf 2483101701) (lf 13691805772) (lf 2483101701) (lf 2483101701)) (node (lf 26941189316623) (lf 16912449614) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510599237781) (lf 76971183046668) (lf 121510599237781) (lf 121510599237781)) (lf 2056435)) (node (node (lf 1171471) (lf 7527082313574408159256) (lf 1171471) (lf 1171471)) (node (lf 16577405095) (lf 137998642053140) (lf 16577405095) (lf 16577405095)) (node (lf 2056415) (lf 101165136543766) (lf 2056415) (lf 2056415)) (lf 3309863)) (node (node (lf 87421443301511) (lf 117658348077086) (lf 87421443301511) (lf 87421443301511)) (node (lf 4228243487) (lf 1130531060959739942) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 16375513168) (lf 1892515) (lf 1892515)) (lf 3244397)) (node (node (lf 88255274414891845003001860) (lf 7896017207143898185774) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118760544960648) (lf 140754334580840) (lf 118760544960648) (lf 118760544960648)) (node (lf 130307900154029) (lf 1108013059601662000) (lf 130307900154029) (lf 130307900154029)) (lf 1134993975838007326))) (node (node (node (lf 13221666949) (lf 963886879429279828) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622125) (lf 85221278351368) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151174) (lf 90169483231246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249042624)) (node (node (lf 3288457225) (lf 7896161310237346398232) (lf 3288457225) (lf 3288457225)) (node (lf 4362543145) (lf 1071941933532561430) (lf 4362543145) (lf 4362543145)) (node (lf 761933) (lf 91270471270436) (lf 761933) (lf 761933)) (lf 3178821)) (node (node (lf 48929945346069) (lf 1135006070465789992) (lf 48929945346069) (lf 48929945346069)) (node (lf 141300197728441) (lf 130852286480432) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564517) (lf 17181868148) (lf 7852564517) (lf 7852564517)) (lf 3539325)) (node (node (lf 1035923583015338118) (lf 123156980039726) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 82472499068936) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040935654) (lf 8560262136579375169606) (lf 16040935654) (lf 16040935654)) (lf 963864884028997667))) (node (node (node (lf 10134610055) (lf 15033172035) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 16845471756) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 8781397854696597929998) (lf 5973401685) (lf 5973401685)) (lf 3547567)) (node (node (lf 1220629) (lf 6641602572536254922782) (lf 1220629) (lf 1220629)) (node (lf 2056381) (lf 15570526312) (lf 2056381) (lf 2056381)) (node (lf 778319) (lf 13153894448) (lf 778319) (lf 778319)) (lf 3457359)) (node (node (lf 828746454143238280) (lf 16912449576) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1613893) (lf 107762542051396) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1153055656032239652) (lf 7449927751) (lf 7449927751)) (lf 918841536568459288)) (node (node (lf 57727112224777) (lf 117659824472116) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028331806735) (lf 9002758780282980319240) (lf 61028331806735) (lf 61028331806735)) (lf 8389566517) (lf 1135014320159031342)))) (node (node (node (node (lf 1138823) (lf 13087801408) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 1135019264605536332) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933972369429) (lf 9395634188) (lf 48933972369429) (lf 48933972369429)) (lf 135805928259798)) (node (node (lf 3020005387) (lf 6641602569237720039448) (lf 3020005387) (lf 3020005387)) (node (lf 6936804533563976614036) (lf 1130512367651176462) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 118757188632596) (lf 778333) (lf 778333)) (lf 3408159)) (node (node (lf 7822230218758660702340) (lf 7822284265248361283614) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389107757) (lf 91269867372582) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668568) (lf 134153572876356) (lf 140752589668568) (lf 140752589668568)) (lf 3408225)) (node (node (lf 999903581552459918) (lf 954857684640317484) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1035945575395639430) (lf 138004682096720) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 1107986671322202160) (lf 7315742795) (lf 7315742795)) (lf 918823944785068062))) (node (node (node (lf 4630618117) (lf 116559171977294) (lf 4630618117) (lf 4630618117)) (node (lf 96218744414351) (lf 123159664394326) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 8560117989505461846028) (lf 134704470204565) (lf 134704470204565)) (lf 1711436585126035516)) (node (node (lf 43433863667727) (lf 864774696573861912) (lf 43433863667727) (lf 43433863667727)) (node (lf 855785096216887446) (lf 1130534358286712852) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1728667) (lf 130851950936086) (lf 1728667) (lf 1728667)) (lf 3391797)) (node (node (lf 14429659287) (lf 810742494416699432) (lf 14429659287) (lf 14429659287)) (node (lf 12953575599) (lf 1130538757541249062) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 129756868477016) (lf 1990851) (lf 1990851)) (lf 3285391)) (node (node (lf 810742502000967812) (lf 7896071250339426730030) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127557845942408) (lf 1130538762373087342) (lf 127557845942408) (lf 127557845942408)) (node (lf 139104127393965) (lf 1044936275599687736) (lf 139104127393965) (lf 139104127393965)) (lf 98966985670696))) (node (node (node (lf 2617319431) (lf 14228414548) (lf 2617319431) (lf 2617319431)) (node (lf 4362477615) (lf 1130512367248523272) (lf 4362477615) (lf 4362477615)) (node (lf 135804250415255) (lf 9530114062) (lf 135804250415255) (lf 135804250415255)) (lf 141304157438144)) (node (node (lf 5435924489) (lf 117657945423896) (lf 5435924489) (lf 5435924489)) (node (lf 12416622745) (lf 11141341222) (lf 12416622745) (lf 12416622745)) (node (lf 16980386013) (lf 127554355527716) (lf 16980386013) (lf 16980386013)) (lf 3293509)) (node (node (lf 48929945329673) (lf 963882476215304232) (lf 48929945329673) (lf 48929945329673)) (node (lf 140750441922748) (lf 138005219033136) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 7969741127546529169444) (lf 15638241477) (lf 15638241477)) (lf 3441023)) (node (node (lf 57727112241189) (lf 7822284277342989189172) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629957) (lf 101164197019656) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040902830) (lf 1062977062656868432) (lf 16040902830) (lf 16040902830)) (lf 11544059948))) (node (node (node (lf 13356032135) (lf 16912449603) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864341) (lf 1130522263121756172) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973401625) (lf 972855590743572494) (lf 5973401625) (lf 5973401625)) (lf 3375377)) (node (node (lf 3556974613) (lf 7822194193255813709854) (lf 3556974613) (lf 3556974613)) (node (lf 2056383) (lf 16846323828) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 15570108464) (lf 15101321375) (lf 15101321375)) (lf 3375445)) (node (node (lf 972878684850651272) (lf 9297942734051098345516) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11953940565910645915652) (lf 1130534361507938372) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 972868784883105830) (lf 6912794663) (lf 6912794663)) (lf 954846689523949592)) (node (node (lf 57728185999369) (lf 918839882334961728) (lf 57728185999369) (lf 57728185999369)) (node (lf 100948774286038799349235726) (lf 891787497708060680) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104664576181) (lf 963869287243235380)))) (node (node (node (node (lf 1204363) (lf 963882481382768716) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 138552156323916) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 129751768203276) (lf 64327403610181) (lf 64327403610181)) (lf 7986815065)) (node (node (lf 112711552835723) (lf 94568200896536) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857884217955877012) (lf 698140415546802196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154291384394) (lf 17181081620) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3522847)) (node (node (lf 17044108140563) (lf 112160789856286) (lf 17044108140563) (lf 17044108140563)) (node (lf 16980123837) (lf 1130511269750145062) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 118760544075846) (lf 1892581) (lf 1892581)) (lf 3539297)) (node (node (lf 352291) (lf 7896161321232462676012) (lf 352291) (lf 352291)) (node (lf 15638143175) (lf 1130533263338471512) (lf 15638143175) (lf 15638143175)) (node (lf 16040943787) (lf 1044943972181000240) (lf 16040943787) (lf 16040943787)) (lf 107212987547678))) (node (node (node (lf 9463472261) (lf 117653516173379) (lf 9463472261) (lf 9463472261)) (node (lf 131404458746023) (lf 1130480481410842632) (lf 131404458746023) (lf 131404458746023)) (node (lf 9002984002601856041108) (lf 8560262104693537964044) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445872513900345000124)) (node (node (lf 86871016292486) (lf 9298023787849274884120) (lf 86871016292486) (lf 86871016292486)) (node (lf 1107989974287171734) (lf 738675561106538518) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510321749) (lf 140747555078166) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 10671546503) (lf 1135001672419213352) (lf 10671546503) (lf 10671546503)) (node (lf 12819226783) (lf 108862053597232) (lf 12819226783) (lf 12819226783)) (node (lf 7315726437) (lf 17181638744) (lf 7315726437) (lf 7315726437)) (lf 3449251)) (node (node (lf 8412526040113556504708) (lf 954858784151945262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 78074452492296) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930401964) (lf 9076770962947600744504) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 116561319460904))) (node (node (node (lf 4764852231) (lf 1135023667417153620) (lf 4764852231) (lf 4764852231)) (node (lf 4362477609) (lf 1130531058946473992) (lf 4362477609) (lf 4362477609)) (node (lf 9076798002144061571270) (lf 135249460641806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260675)) (node (node (lf 1225023080049508360) (lf 774706000279437342) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 516157) (lf 13154607172) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 11140464678) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 10330573028832560988168) (lf 639016) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 565315) (lf 1130522266074546232) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 828752495148138532) (lf 15906676901) (lf 15906676901)) (lf 112163272884259)) (node (node (lf 31338833174537) (lf 918833285265195060) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062962225558880396) (lf 135249057988616) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662515) (lf 9076897081329353392216) (lf 16443662515) (lf 16443662515)) (lf 878307492130979886))) (node (node (node (lf 10268778631) (lf 6641539518842936737816) (lf 10268778631) (lf 10268778631)) (node (lf 101716973740197) (lf 1130538755796418572) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288921) (lf 7969822180245194080270) (lf 6510288921) (lf 6510288921)) (lf 3162391)) (node (node (lf 5704687637) (lf 7084333437505344225310) (lf 5704687637) (lf 5704687637)) (node (lf 2056363) (lf 2097403) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 2097200) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359063)) (node (node (lf 156134677839884) (lf 7896017206044386557996) (lf 156134677839884) (lf 156134677839884)) (node (lf 13758931077) (lf 138001997496390) (lf 13758931077) (lf 13758931077)) (node (lf 15638257831) (lf 1107976775717486630) (lf 15638257831) (lf 15638257831)) (lf 10200834072)) (node (node (lf 11745452171) (lf 954868679756595264) (lf 11745452171) (lf 11745452171)) (node (lf 6510223439) (lf 1071931485487235080) (lf 6510223439) (lf 6510223439)) (lf 1135041812513980628) (lf 12080021539))))) (node (node (node (node (node (lf 286725) (lf 918839888039215168) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 8265105220901695832128) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 8781478916191355863048) (lf 14430150867) (lf 14430150867)) (lf 1135041811574325428)) (node (node (lf 11476770955) (lf 810731499300388888) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 747682759824424974) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509721) (lf 8560262105793049591822) (lf 123709622509721) (lf 123709622509721)) (lf 3375389)) (node (node (lf 99516071190661) (lf 7527082316872943042590) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362575917) (lf 828752501791981604) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401323098192) (lf 127555697705016) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391835)) (node (node (lf 1288081172555022350) (lf 105564659515436) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12027736550504854511682) (lf 1130534361642156102) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781927) (lf 140748629082150) (lf 16577781927) (lf 16577781927)) (lf 1135014318682636312))) (node (node (node (lf 7158066364012550996100) (lf 13690830883) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 14362001486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762089264516544363790356) (lf 6789140486433576091660) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7852466233)) (node (node (lf 112161729912970) (lf 95667712540696) (lf 112161729912970) (lf 112161729912970)) (node (lf 12819308695) (lf 137998641790996) (lf 12819308695) (lf 12819308695)) (node (lf 1810587) (lf 1098959680724140052) (lf 1810587) (lf 1810587)) (lf 3326245)) (node (node (lf 10256777027746147745798) (lf 116558836432926) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4362592303) (lf 972868789379727398) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 14496235600) (lf 1925351) (lf 1925351)) (lf 3211625)) (node (node (lf 1466531) (lf 9298122878036193493036) (lf 1466531) (lf 1466531)) (node (lf 15637979273) (lf 1130534363923857512) (lf 15637979273) (lf 15637979273)) (node (lf 13429720636300764741676) (lf 1098997064119550000) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 10940039198))) (node (node (node (lf 11074117765) (lf 1597518) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664260750) (lf 1130493675550572552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 7305586271203111387150) (lf 48934106488855) (lf 48934106488855)) (lf 210014103650366)) (node (node (lf 1006739465) (lf 963853888912998424) (lf 1006739465) (lf 1006739465)) (node (lf 4362543157) (lf 891797948437413910) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 140747555340310) (lf 8389369941) (lf 8389369941)) (lf 3506497)) (node (node (lf 1253401) (lf 918833285130780712) (lf 1253401) (lf 1253401)) (node (lf 1441187619047669808) (lf 127553751547952) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315693637) (lf 135255903092846) (lf 7315693637) (lf 7315693637)) (lf 3416479)) (node (node (lf 10847144907794593103878) (lf 8265105211006091182126) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928820162629) (lf 8559928836122088685576) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927759) (lf 140750642348100) (lf 7449927759) (lf 7449927759)) (lf 783720904101576748))) (node (node (node (lf 10134560903) (lf 1135024762163740739) (lf 10134560903) (lf 10134560903)) (node (lf 16308936883) (lf 140754333794312) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 7305658328797149446158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3449251)) (node (node (lf 3422740499) (lf 963857187447570462) (lf 3422740499) (lf 3422740499)) (node (lf 1548467) (lf 2056272) (lf 1548467) (lf 1548467)) (node (lf 6376054863) (lf 135251071254566) (lf 6376054863) (lf 6376054863)) (lf 3457357)) (node (node (lf 119307280490633) (lf 14362001448) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630403) (lf 1130538758749208632) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 8560118002699601379364) (lf 7449944167) (lf 7449944167)) (lf 878307490654584856)) (node (node (lf 57727649128485) (lf 116560312827956) (lf 57727649128485) (lf 57727649128485)) (node (lf 52232238784583) (lf 1153011673687425032) (lf 52232238784583) (lf 52232238784583)) (lf 68727329415253) (lf 11677319203)))) (node (node (node (node (lf 1204357) (lf 1008913531800387648) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 138551351017536) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 675616913140924428) (lf 14430134419) (lf 14430134419)) (lf 974935)) (node (node (lf 7453250302387237781643) (lf 10200875032) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 882790748645785614) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564368537) (lf 82473304375316) (lf 14564368537) (lf 14564368537)) (lf 3490077)) (node (node (lf 810731505810817156) (lf 98966650126366) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 499765) (lf 1130531060825522212) (lf 499765) (lf 499765)) (node (lf 123709958095064) (lf 17181376568) (lf 123709958095064) (lf 123709958095064)) (lf 3539291)) (node (node (lf 855771350710796430) (lf 7896125292435443646508) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15503909063) (lf 138004279394384) (lf 15503909063) (lf 15503909063)) (node (lf 1621353597059760168) (lf 972878680487821360) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 810737553727979550))) (node (node (node (lf 4630585349) (lf 1135019267223158860) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060967) (lf 117661971955796) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704738771141) (lf 972854491231944716) (lf 134704738771141) (lf 134704738771141)) (lf 2056427)) (node (node (lf 3154370575) (lf 98966247473176) (lf 3154370575) (lf 3154370575)) (node (lf 16577405079) (lf 1044920335634071572) (lf 16577405079) (lf 16577405079)) (node (lf 1826971) (lf 108861718052886) (lf 1826971) (lf 1826971)) (lf 3326247)) (node (node (lf 10671562903) (lf 9298122870339612098590) (lf 10671562903) (lf 10671562903)) (node (lf 516143) (lf 1130533259983028262) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 16509747280) (lf 1990891) (lf 1990891)) (lf 3309933)) (node (node (lf 88255274414894044026257412) (lf 98967723868206) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127556637982856) (lf 1130534364192292972) (lf 127556637982856) (lf 127556637982856)) (node (lf 139104127590605) (lf 140753058463792) (lf 139104127590605) (lf 139104127590605)) (lf 1135014319085289502))) (node (node (node (lf 13221798021) (lf 963886874261880899) (lf 13221798021) (lf 13221798021)) (node (lf 3288719405) (lf 137997836484616) (lf 3288719405) (lf 3288719405)) (node (lf 103366625961301253300994070) (lf 91268994875406) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 141304157438144)) (node (node (lf 5435940873) (lf 116558433779736) (lf 5435940873) (lf 5435940873)) (node (lf 4362543129) (lf 1130534358420930582) (lf 4362543129) (lf 4362543129)) (node (lf 1024093) (lf 11006246948) (lf 1024093) (lf 1024093)) (lf 3195205)) (node (node (lf 31337759301641) (lf 12885426216) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115624304824) (lf 138004682096688) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 17181884534) (lf 6778560549) (lf 6778560549)) (lf 3359103)) (node (node (lf 26940786663461) (lf 138550143057966) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344237589254090412032012) (lf 90169080578056) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407344877742) (lf 9002983994349209714758) (lf 131407344877742) (lf 131407344877742)) (lf 963864889196724268))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579221) (lf 137998104920076) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106603545) (lf 882783596853985294) (lf 48934106603545) (lf 48934106603545)) (lf 3211529)) (node (node (lf 1677893651) (lf 7084324430306089467934) (lf 1677893651) (lf 1677893651)) (node (lf 1564851) (lf 16846225512) (lf 1564851) (lf 1564851)) (node (lf 6375989279) (lf 13288128560) (lf 6375989279) (lf 6375989279)) (lf 3178833)) (node (node (lf 972861642219094152) (lf 7822203208151649861676) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11953940565911115702338) (lf 138001863278660) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449927719) (lf 828753594659766310) (lf 7449927719) (lf 7449927719)) (lf 83568118751256)) (node (node (lf 31339370061833) (lf 9298122882434240004148) (lf 31339370061833) (lf 31339370061833)) (node (lf 61028197556295) (lf 1153012773199069192) (lf 61028197556295) (lf 61028197556295)) (lf 7852433461) (lf 878307492533633076)))) (node (node (node (node (lf 1204359) (lf 1135012667535654947) (lf 1204359) (lf 1204359)) (node (lf 130303739125901) (lf 116561923440716) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135158341) (lf 101164465455116) (lf 64327135158341) (lf 64327135158341)) (lf 7986913385)) (node (node (lf 368653) (lf 774702704026288152) (lf 368653) (lf 368653)) (node (lf 9002857885867424759972) (lf 85221681266702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761931) (lf 127553281785876) (lf 761931) (lf 761931)) (lf 3440927)) (node (node (lf 954862087049461892) (lf 7896071241543333707806) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1024061) (lf 137999849750566) (lf 1024061) (lf 1024061)) (node (lf 140752589652184) (lf 135253084520516) (lf 140752589652184) (lf 140752589652184)) (lf 3440993)) (node (node (lf 8191210140077751713934) (lf 963864884029276204) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14564253893) (lf 138005084799056) (lf 14564253893) (lf 14564253893)) (node (lf 16040960235) (lf 1044942872669356080) (lf 16040960235) (lf 16040960235)) (lf 918821190502998046))) (node (node (node (lf 2483200005) (lf 116553870327875) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971431) (lf 9298167937122211463254) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834406084) (lf 9002839847275296391180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14020088509751603462204)) (node (node (lf 96217938911371) (lf 7822284261949826400280) (lf 96217938911371) (lf 96217938911371)) (node (lf 1107989974287270054) (lf 1130537656821645332) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 2056395) (lf 135249997512726) (lf 2056395) (lf 2056395)) (lf 3424565)) (node (node (lf 10671546515) (lf 954857684640038952) (lf 10671546515) (lf 10671546515)) (node (lf 12953575583) (lf 138001057775664) (lf 12953575583) (lf 12953575583)) (node (lf 1990819) (lf 130856380121176) (lf 1990819) (lf 1990819)) (lf 3309935)) (node (node (lf 1026919682631049378) (lf 105564793733166) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663051) (lf 1130538762775740532) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598604) (lf 1098979471933440056) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 105564055535656))) (node (node (node (lf 4764803079) (lf 14227767363) (lf 4764803079) (lf 4764803079)) (node (lf 35737416605737) (lf 137997836746760) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804116164807) (lf 118756785979406) (lf 135804116164807) (lf 135804116164807)) (lf 3162371)) (node (node (lf 5436219405) (lf 9298122867041077215256) (lf 5436219405) (lf 5436219405)) (node (lf 12953526425) (lf 1269808) (lf 12953526425) (lf 12953526425)) (node (lf 14832804045) (lf 129753378816036) (lf 14832804045) (lf 14832804045)) (lf 3342661)) (node (node (lf 48932092846101) (lf 13690830888) (lf 48932092846101) (lf 48932092846101)) (node (lf 140750441922744) (lf 1130511270958104632) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 8560036937906308562980) (lf 15638241445) (lf 15638241445)) (lf 3473791)) (node (node (lf 31339370061863) (lf 7896071253637961613364) (lf 31339370061863) (lf 31339370061863)) (node (lf 130305886822541) (lf 9127460872) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 1071986461069115472) (lf 7986913395) (lf 7986913395)) (lf 13087637548))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 1130531059214909452) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288981) (lf 1044913185855242254) (lf 6510288981) (lf 6510288981)) (lf 3408145)) (node (node (lf 5704458261) (lf 7895981169550786134046) (lf 5704458261) (lf 5704458261)) (node (lf 1466539) (lf 16510050422) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 15838576688) (lf 14967038111) (lf 14967038111)) (lf 3391829)) (node (node (lf 1302683) (lf 7084360466799689891884) (lf 1302683) (lf 1302683)) (node (lf 97926681115943859833552900) (lf 1130537660042870852) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 1044926379994775590) (lf 16040927463) (lf 16040927463)) (lf 954870333587488792)) (node (node (lf 11745468587) (lf 7822338327135587500096) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 972852292208689160) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104664461525) (lf 963869282075697204)))) (node (node (node (node (lf 1335435) (lf 963882476215304259) (lf 1335435) (lf 1335435)) (node (lf 846771849111306380) (lf 963886874261880910) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 130851279847436) (lf 48933972254741) (lf 48933972254741)) (lf 7986815033)) (node (node (lf 112711552835717) (lf 9297933715856727310360) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424645268) (lf 10403086356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827037) (lf 1098959680723877908) (lf 1827037) (lf 1827037)) (lf 3178789)) (node (node (lf 17044108140551) (lf 954849988058923038) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685058221) (lf 891803996086911014) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 127556637229126) (lf 1925349) (lf 1925349)) (lf 3195235)) (node (node (lf 417827) (lf 116559775957036) (lf 417827) (lf 417827)) (node (lf 14564253833) (lf 1130534362850115672) (lf 14564253833) (lf 14564253833)) (node (lf 9224444023324234301610) (lf 127550328799280) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 954852741804097566))) (node (node (node (lf 10000343173) (lf 117660831105102) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 698139315229851656) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 9002983962463372509196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445872513899808129212)) (node (node (lf 95667109314694) (lf 7896125281440327368728) (lf 95667109314694) (lf 95667109314694)) (node (lf 1107989973884518550) (lf 747682760361295894) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510321741) (lf 891795194960723990) (lf 6510321741) (lf 6510321741)) (lf 3375425)) (node (node (lf 118208171532423) (lf 95662746484776) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581121) (lf 138001997414448) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 134155988795496) (lf 7852597349) (lf 7852597349)) (lf 3187075)) (node (node (lf 10846892702916925472774) (lf 963865983540903982) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1679437) (lf 6051171642093026263048) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 9003056044246666379320) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 117658683621416))) (node (node (node (lf 2617434119) (lf 1008923977362178134) (lf 2617434119) (lf 2617434119)) (node (lf 1466419) (lf 1130533257969762312) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 17181032462) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3285391)) (node (node (lf 1225023082331226120) (lf 783713199668396062) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 516147) (lf 16845930564) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 101166210285606) (lf 6510338135) (lf 6510338135)) (lf 3293511)) (node (node (lf 10330573028832560971784) (lf 138546787237928) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 581699) (lf 1130531062167699512) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 972867685371478052) (lf 16443547845) (lf 16443547845)) (lf 734173610880778264)) (node (node (lf 57728185999399) (lf 112162266251316) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062970472097464460) (lf 17180983304) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577880275) (lf 9076897090125446414440) (lf 16577880275) (lf 16577880275)) (lf 918829992434565166))) (node (node (node (lf 10268778629) (lf 711652309242986520) (lf 10268778629) (lf 10268778629)) (node (lf 134702591025331) (lf 698139315632504846) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709622509781) (lf 8560117990604973473806) (lf 123709622509781) (lf 123709622509781)) (lf 3211543)) (node (node (lf 83418980840614172431630340) (lf 7822203200455068467230) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2056347) (lf 747687708499165220) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600517712) (lf 107764488110136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408215)) (node (node (lf 156136825323532) (lf 98967589650476) (lf 156136825323532) (lf 156136825323532)) (node (lf 14295801989) (lf 1130522267014070342) (lf 14295801989) (lf 14295801989)) (node (lf 16577847527) (lf 140748628820006) (lf 16577847527) (lf 16577847527)) (lf 10939990040)) (node (node (lf 15772016811) (lf 963875879145553984) (lf 15772016811) (lf 15772016811)) (node (lf 6510223437) (lf 1098953083654111240) (lf 6510223437) (lf 6510223437)) (lf 1135041812513980596) (lf 12080930868))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105558351306816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 117660629778496) (lf 26941055082509) (lf 26941055082509)) (node (lf 16309199059) (lf 1153049057083326472) (lf 16309199059) (lf 16309199059)) (lf 2023543)) (node (node (lf 13624254603) (lf 864774695634141208) (lf 13624254603) (lf 13624254603)) (node (lf 134702859493557) (lf 1130494775464869902) (lf 134702859493557) (lf 134702859493557)) (node (lf 14564384921) (lf 9002983963562884136974) (lf 14564384921) (lf 14564384921)) (lf 3391773)) (node (node (lf 117108257235077) (lf 810734799580200990) (lf 117108257235077) (lf 117108257235077)) (node (lf 532541) (lf 882795697320525860) (lf 532541) (lf 532541)) (node (lf 141302345490649) (lf 129754720993336) (lf 141302345490649) (lf 141302345490649)) (lf 3440987)) (node (node (lf 1288081174635470870) (lf 9298023798844391161900) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12027664488512300269574) (lf 1130537660177088582) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 1153049059096592422) (lf 15503777959) (lf 15503777959)) (lf 89620801191966))) (node (node (node (lf 1089541) (lf 13691543628) (lf 1089541) (lf 1089541)) (node (lf 1062952877763625100) (lf 1135024762163740750) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632852) (lf 8560027917512914272268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7047159865)) (node (node (lf 918828891447050372) (lf 9297942723055982067736) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16577454265) (lf 1130504671472320532) (lf 16577454265) (lf 16577454265)) (node (lf 1827027) (lf 1153055654958497812) (lf 1827027) (lf 1827027)) (lf 3162407)) (node (node (lf 87421443301523) (lf 9298113863140357341214) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362592287) (lf 1130522264866586662) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 15570108496) (lf 1990887) (lf 1990887)) (lf 3309929)) (node (node (lf 29140078370853) (lf 123156845821996) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638143113) (lf 1130537662458789992) (lf 15638143113) (lf 15638143113)) (node (lf 139104127639757) (lf 1108004263508508720) (lf 139104127639757) (lf 139104127639757)) (lf 10603749406))) (node (node (node (lf 13221601413) (lf 138546787237955) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664227982) (lf 747682759421771784) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254295) (lf 7969669057857863204878) (lf 65426915254295) (lf 65426915254295)) (lf 141304224555201)) (node (node (lf 3288457229) (lf 10201186328) (lf 3288457229) (lf 3288457229)) (node (lf 3825639465) (lf 1130512368188047382) (lf 3825639465) (lf 3825639465)) (node (lf 761941) (lf 8560262110191096102934) (lf 761941) (lf 761941)) (lf 3522881)) (node (node (lf 13745439023113) (lf 954862082686615592) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187618913452080) (lf 138004279394352) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315693605) (lf 17181818990) (lf 7315693605) (lf 7315693605)) (lf 3441021)) (node (node (lf 11745419399) (lf 117659421818926) (lf 11745419399) (lf 11745419399)) (node (lf 44535388872717) (lf 81372987424776) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 972886377069412422) (lf 7449731119) (lf 7449731119)) (lf 810742501865848876))) (node (node (node (lf 11208302727) (lf 1135024766928781398) (lf 11208302727) (lf 11208302727)) (node (lf 1466515) (lf 1130484879725854732) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 747675608838094862) (lf 1777753) (lf 1777753)) (lf 3482023)) (node (node (lf 10134659219) (lf 10603528222) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 14496784472) (lf 1548459) (lf 1548459)) (node (lf 778327) (lf 17181229094) (lf 778327) (lf 778327)) (lf 3539277)) (node (node (lf 119309428007061) (lf 1135024762163740712) (lf 119309428007061) (lf 119309428007061)) (node (lf 1663171) (lf 891820488761327684) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 8560172045895129923620) (lf 7047274567) (lf 7047274567)) (lf 918823944382414872)) (node (node (lf 31338833158153) (lf 9298113875234985246772) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028331806791) (lf 747672308155727880) (lf 61028331806791) (lf 61028331806791)) (lf 8389566565) (lf 11678277678)))) (node (node (node (node (lf 1335429) (lf 12886237248) (lf 1335429) (lf 1335429)) (node (lf 90671650296583557193433100) (lf 954875276826361932) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8929188018558074372242) (lf 90169349013516) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577880279)) (node (node (lf 1155085) (lf 1134990677302902808) (lf 1155085) (lf 1155085)) (node (lf 134702859460757) (lf 1130511268139532302) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272217) (lf 90169885884436) (lf 15101272217) (lf 15101272217)) (lf 3522845)) (node (node (lf 954846693886673028) (lf 7527136360068471586846) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8389107765) (lf 1098968479434702884) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942040) (lf 13153992772) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3318163)) (node (node (lf 999886538786652302) (lf 112161729380396) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14430036103) (lf 138004547862608) (lf 14430036103) (lf 14430036103)) (node (lf 15638249700) (lf 1044936275599491120) (lf 15638249700) (lf 15638249700)) (lf 810734798842003486))) (node (node (node (lf 1409392645) (lf 1135019264605519939) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060943) (lf 123159530176596) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311307415701) (lf 1098955282677366796) (lf 119311307415701) (lf 119311307415701)) (lf 2072701)) (node (node (lf 5301854223) (lf 9297969744653746339864) (lf 5301854223) (lf 5301854223)) (node (lf 16577355927) (lf 1130531059751780372) (lf 16577355927) (lf 16577355927)) (node (lf 1728715) (lf 10066984982) (lf 1728715) (lf 1728715)) (lf 3457325)) (node (node (lf 118208171548823) (lf 123155906297886) (lf 118208171548823) (lf 118208171548823)) (node (lf 516127) (lf 1130534359494672422) (lf 516127) (lf 516127)) (node (lf 1925315) (lf 2097232) (lf 1925315) (lf 1925315)) (lf 3162479)) (node (node (lf 99517413499013) (lf 7527136368864564609070) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044953874094915720) (lf 1130537662727225452) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 139104127590573) (lf 140753461166128) (lf 139104127590573) (lf 139104127590573)) (lf 94568939094056))) (node (node (node (lf 1105927) (lf 963886881576763476) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 1130504670667014152) (lf 35737416622121) (lf 35737416622121)) (node (lf 103367511432038939215151126) (lf 9529851918) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304157438144)) (node (node (lf 5436219407) (lf 9298113859841822457880) (lf 5436219407) (lf 5436219407)) (node (lf 3825541145) (lf 1098963531296833558) (lf 3825541145) (lf 3825541145)) (node (lf 15101305045) (lf 101166076067876) (lf 15101305045) (lf 15101305045)) (lf 3227973)) (node (node (lf 48929945346057) (lf 112155421147176) (lf 48929945346057) (lf 48929945346057)) (node (lf 1153027620231151800) (lf 138005084799024) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 747687701318516772) (lf 15906709733) (lf 15906709733)) (lf 3383707)) (node (node (lf 31338833174565) (lf 7527136372163099492404) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947084) (lf 91268592222216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877742) (lf 9076843028238220197958) (lf 131407344877742) (lf 131407344877742)) (lf 1008900885470511148))) (node (node (node (lf 13355835527) (lf 1135030264486920288) (lf 13355835527) (lf 13355835527)) (node (lf 31339638464533) (lf 1130504670935449612) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288983) (lf 891790796242944014) (lf 6510288983) (lf 6510288983)) (lf 3293449)) (node (node (lf 3556941843) (lf 7527046288075924013086) (lf 3556941843) (lf 3556941843)) (node (lf 1564843) (lf 15838961772) (lf 1564843) (lf 1564843)) (node (lf 778271) (lf 655408) (lf 778271) (lf 778271)) (lf 3211601)) (node (node (lf 972878684850667668) (lf 7895990184446622285868) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11953868503918561476612) (lf 1130531062973005892) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7986798663) (lf 882796790993518630) (lf 7986798663) (lf 7986798663)) (lf 107212584894488)) (node (node (lf 57728186064937) (lf 123157382692916) (lf 57728186064937) (lf 57728186064937)) (node (lf 61029271330887) (lf 828737101985349640) (lf 61029271330887) (lf 61029271330887)) (lf 68727329169461) (lf 98961281540148)))) (node (node (node (node (lf 1335431) (lf 1135014321366990912) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 117661435084876) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734814781461) (lf 9395896332) (lf 46734814781461) (lf 46734814781461)) (lf 7986913369)) (node (node (lf 630797) (lf 7822194189957278826520) (lf 630797) (lf 630797)) (node (lf 9002857885867424759956) (lf 1130531059349127182) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778323) (lf 134150351650836) (lf 778323) (lf 778323)) (lf 3473695)) (node (node (lf 954862087250813060) (lf 105563719991326) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953559221) (lf 1130504672680280102) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 17181474884) (lf 843877) (lf 843877)) (lf 3490145)) (node (node (lf 303139) (lf 11543363628) (lf 303139) (lf 303139)) (node (lf 15637995717) (lf 138005219033168) (lf 15637995717) (lf 15637995717)) (node (lf 15906726091) (lf 108857020432432) (lf 15906726091) (lf 15906726091)) (lf 918841536971112478))) (node (node (node (lf 4630683653) (lf 116561319460942) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 138552827412566) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117540287063797563540) (lf 1153029266142167052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141304224719085)) (node (node (lf 96217938911367) (lf 7896071238244798824472) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107989974287270038) (lf 1130538756333289492) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1663131) (lf 17181098006) (lf 1663131) (lf 1663131)) (lf 3359035)) (node (node (lf 118208171532435) (lf 963864884028997672) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564847) (lf 107762541953072) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 134154915053656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3482023)) (node (node (lf 1026915284114751620) (lf 9298023799943902789678) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302231115) (lf 140754334695542) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930598572) (lf 8560262128882793775160) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 112163272884264))) (node (node (node (lf 1543626759) (lf 14228676692) (lf 1543626759) (lf 1543626759)) (node (lf 3288703017) (lf 1130522262853320712) (lf 3288703017) (lf 3288703017)) (node (lf 135804653068487) (lf 127552879132686) (lf 135804653068487) (lf 135804653068487)) (lf 3195139)) (node (node (lf 5436219401) (lf 123155503644696) (lf 5436219401) (lf 5436219401)) (node (lf 106115288703129) (lf 2056240) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980353237) (lf 135250937036836) (lf 16980353237) (lf 16980353237)) (lf 3162439)) (node (node (lf 48932092846089) (lf 1135019264605519912) (lf 48932092846089) (lf 48932092846089)) (node (lf 140750441906360) (lf 1130512370469748792) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 9002758795676143108132) (lf 16443613413) (lf 16443613413)) (lf 3506559)) (node (node (lf 26940786663433) (lf 105565196386356) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097464516) (lf 118756383326216) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577896691) (lf 9003056061838852423768) (lf 16577896691) (lf 16577896691)) (lf 1135001675037114412))) (node (node (node (lf 2751668233) (lf 711652306692849688) (lf 2751668233) (lf 2751668233)) (node (lf 93091568025198314593337380) (lf 1130533258238197772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332377) (lf 1071934784022118414) (lf 53332287332377) (lf 53332287332377)) (lf 3457297)) (node (node (lf 46732801155093) (lf 94568603549726) (lf 46732801155093) (lf 46732801155093)) (node (lf 2056371) (lf 16846340214) (lf 2056371) (lf 2056371)) (node (lf 123160269340830) (lf 15972810800) (lf 123160269340830) (lf 123160269340830)) (lf 3424597)) (node (node (lf 1269907) (lf 810742496161595436) (lf 1269907) (lf 1269907)) (node (lf 14295867589) (lf 1130538759554515012) (lf 14295867589) (lf 14295867589)) (node (lf 16577798375) (lf 1071947978161651750) (lf 16577798375) (lf 16577798375)) (lf 963853888912908312)) (node (node (lf 11611234443) (lf 112163071557696) (lf 11611234443) (lf 11611234443)) (node (lf 53331750412365) (lf 1044909887320358920) (lf 53331750412365) (lf 53331750412365)) (lf 139104664461493) (lf 963877534721294388)))) (node (node (node (node (lf 1597579) (lf 963882483530252364) (lf 1597579) (lf 1597579)) (node (lf 1062952877763674276) (lf 14227767374) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610133) (lf 134149814779916) (lf 64327403610133) (lf 64327403610133)) (lf 7986683961)) (node (node (lf 94567463469188) (lf 7084333434206809341976) (lf 94567463469188) (lf 94567463469188)) (node (lf 12416606375) (lf 738675560972320788) (lf 12416606375) (lf 12416606375)) (node (lf 1810643) (lf 140747420860436) (lf 1810643) (lf 1810643)) (lf 3195173)) (node (node (lf 47830836387863) (lf 963857187447881758) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091061) (lf 1130512369261789222) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 130855172161606) (lf 1990885) (lf 1990885)) (lf 3228003)) (node (node (lf 1351843) (lf 9298113870836938735660) (lf 1351843) (lf 1351843)) (node (lf 15637995657) (lf 1130537661385048152) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 129749620490288) (lf 1941613) (lf 1941613)) (lf 954849988058832926))) (node (node (node (lf 11074084997) (lf 123158389325902) (lf 11074084997) (lf 11074084997)) (node (lf 855780147877691534) (lf 1130484879457419272) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834291348) (lf 9003056020057410568204) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9335178535360133824700)) (node (node (lf 95668115988618) (lf 112160387203096) (lf 95668115988618) (lf 95668115988618)) (node (lf 1515577) (lf 85222217875478) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 8560181045397803286550) (lf 8389402717) (lf 8389402717)) (lf 3408193)) (node (node (lf 14429708439) (lf 1008901980485435432) (lf 14429708439) (lf 14429708439)) (node (lf 11806208975238779568176) (lf 10402529328) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 135255500439656) (lf 7047258181) (lf 7047258181)) (lf 3219847)) (node (node (lf 10847144907794660253730) (lf 11677581358) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 44535388921925) (lf 6124958618387998687240) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135037413527748780) (lf 9076843020541638803512) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 123156241842216))) (node (node (node (lf 4764917767) (lf 14362001475) (lf 4764917767) (lf 4764917767)) (node (lf 11289920812058490978322) (lf 1130534357481406472) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9076798002144061571222) (lf 6125057700878335901710) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293443)) (node (node (lf 1225023082331209736) (lf 810734797835272222) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 417835) (lf 13288824902) (lf 417835) (lf 417835)) (node (lf 6510338127) (lf 11140726822) (lf 6510338127) (lf 6510338127)) (lf 3342663)) (node (node (lf 84122774184073) (lf 14227767336) (lf 84122774184073) (lf 84122774184073)) (node (lf 614467) (lf 1130533261190987832) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1044925280483147812) (lf 16443547813) (lf 16443547813)) (lf 711652308504789016)) (node (node (lf 57727112241161) (lf 9298077846437966217268) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854107422429315212) (lf 738665108900970504) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 1153055660864077932) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 95668451000366))) (node (node (node (lf 83572078723204) (lf 7895918115857467949080) (lf 83572078723204) (lf 83572078723204)) (node (lf 134702322573477) (lf 698140415144149006) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564384981) (lf 9002839848374808018958) (lf 14564384981) (lf 14564384981)) (lf 3277079)) (node (node (lf 99516071190675) (lf 7895990176750040891422) (lf 99516071190675) (lf 99516071190675)) (node (lf 9224227824150015983770) (lf 1130494776941264932) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348696) (lf 108863999754296) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424599)) (node (node (lf 156136825651220) (lf 7527136367765052981292) (lf 156136825651220) (lf 156136825651220)) (node (lf 117111747289221) (lf 1130531063107223622) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 8560118003799113007142) (lf 16040911047) (lf 16040911047)) (lf 13087473688)) (node (node (lf 8633859947400709554314) (lf 12885540928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513262256791076940) (lf 140746615554056) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 1135041812513849524) (lf 13087703092))))) (node (node (node (node (node (lf 1106053) (lf 107215269249088) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 9298122889031309770816) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 78074720927756) (lf 14295916691) (lf 14295916691)) (lf 974963)) (node (node (lf 11476787339) (lf 918817891967893528) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 85221681004558) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272277) (lf 9076770939857856561166) (lf 15101272277) (lf 15101272277)) (lf 3440925)) (node (node (lf 117110136316053) (lf 7822230222052832739358) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389140541) (lf 972867689868099620) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474265) (lf 134152767569976) (lf 141302345474265) (lf 141302345474265)) (lf 3473755)) (node (node (lf 1288081174635470862) (lf 918828887218683948) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12027736546106338197510) (lf 1130538759688732742) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266164902) (lf 1153055656166457382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 774708756708950046))) (node (node (node (lf 1409359877) (lf 13690830915) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 15033172046) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 9002749775282748817420) (lf 119311307530389) (lf 119311307530389)) (lf 2072827)) (node (node (lf 112161729912964) (lf 7084360455804573614104) (lf 112161729912964) (lf 112161729912964)) (node (lf 12416508055) (lf 1130512368053829652) (lf 12416508055) (lf 12416508055)) (node (lf 1827019) (lf 10066722838) (lf 1827019) (lf 1827019)) (lf 3211559)) (node (node (lf 10268893331) (lf 8265105202209998159902) (lf 10268893331) (lf 10268893331)) (node (lf 532543) (lf 1044926383417786406) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 15838576720) (lf 1892547) (lf 1892547)) (lf 3195245)) (node (node (lf 88255274378863047984037892) (lf 138550008840236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127557845958852) (lf 1130538761970434152) (lf 127557845958852) (lf 127557845958852)) (node (lf 139104127639725) (lf 1099005860212703280) (lf 139104127639725) (lf 139104127639725)) (lf 1134996726899245086))) (node (node (node (lf 11074183301) (lf 138551552344142) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959233624260750) (lf 1130494775062216712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 9076473702282449567758) (lf 65426780905495) (lf 65426780905495)) (lf 17249042656)) (node (node (lf 5435940877) (lf 1134990677303214104) (lf 5435940877) (lf 5435940877)) (node (lf 3825639449) (lf 1044920335768289302) (lf 3825639449) (lf 3825639449)) (node (lf 8389369933) (lf 9076843001849941131286) (lf 8389369933) (lf 8389369933)) (lf 3547567)) (node (node (lf 31337759301653) (lf 12080021544) (lf 31337759301653) (lf 31337759301653)) (node (lf 141300197744825) (lf 138004547862576) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 135256305746036) (lf 7852564549) (lf 7852564549)) (lf 3506557)) (node (node (lf 15503581351) (lf 9298122879135705120814) (lf 15503581351) (lf 15503581351)) (node (lf 59928820162573) (lf 9002677715489687502856) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503516619794991923246) (lf 1107994367903793222) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 878307491996762156))) (node (node (node (lf 13355786375) (lf 15033720928) (lf 13355786375) (lf 13355786375)) (node (lf 1990835) (lf 10403020812) (lf 1990835) (lf 1990835)) (node (lf 53332287348821) (lf 8560036925811680657422) (lf 53332287348821) (lf 53332287348821)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 1134993975837786142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548443) (lf 16846094424) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 12348489776) (lf 6376054815) (lf 6376054815)) (lf 3359055)) (node (node (lf 119309428007049) (lf 15033172008) (lf 119309428007049) (lf 119309428007049)) (node (lf 1728707) (lf 1130512371275055172) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1153049058962374692) (lf 7047274535) (lf 7047274535)) (lf 918817891968114712)) (node (node (lf 57728185999397) (lf 8265105214304626065460) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523106831) (lf 7969741112153366380552) (lf 44535523106831) (lf 44535523106831)) (lf 8389566549) (lf 13087653934)))) (node (node (node (node (lf 1597573) (lf 12885450816) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 13690847308) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 91268860657676) (lf 1744981) (lf 1744981)) (lf 16577781975)) (node (node (lf 106507) (lf 6420241640352802766872) (lf 106507) (lf 106507)) (node (lf 134702322458773) (lf 891797947900542990) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905638552) (lf 9932505108) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3359007)) (node (node (lf 954862087250813074) (lf 864777995108745246) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 499757) (lf 1130537657895387172) (lf 499757) (lf 499757)) (node (lf 140752589668572) (lf 118760409858116) (lf 140752589668572) (lf 140752589668572)) (lf 3375457)) (node (node (lf 999903581552459926) (lf 9298077842039919706156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503777927) (lf 130852286480464) (lf 15503777927) (lf 15503777927)) (node (lf 7449976939) (lf 1098979471933243440) (lf 7449976939) (lf 7449976939)) (lf 878307491057238046))) (node (node (node (lf 2483134469) (lf 1135019269370642508) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 138552693194836) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771093) (lf 7969822179145682452492) (lf 134704738771093) (lf 134704738771093)) (lf 1711436585662906428)) (node (node (lf 5301985295) (lf 7527136356769936703512) (lf 5301985295) (lf 5301985295)) (node (lf 16577257623) (lf 1130533258775068692) (lf 16577257623) (lf 16577257623)) (node (lf 2056403) (lf 118757322850326) (lf 2056403) (lf 2056403)) (lf 3195187)) (node (node (lf 10268893319) (lf 138549069316126) (lf 10268893319) (lf 10268893319)) (node (lf 1581247) (lf 1130537658029604902) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 127557845188696) (lf 1925283) (lf 1925283)) (lf 3244399)) (node (node (lf 125906229502117) (lf 864786791201767470) (lf 125906229502117) (lf 125906229502117)) (node (lf 127557845958792) (lf 1130537662861443182) (lf 127557845958792) (lf 127557845958792)) (node (lf 130307497500845) (lf 140753863868464) (lf 130307497500845) (lf 130307497500845)) (lf 95668450738216))) (node (node (node (lf 1006706695) (lf 1008922877850550356) (lf 1006706695) (lf 1006706695)) (node (lf 3288719401) (lf 1130511267736879112) (lf 3288719401) (lf 3288719401)) (node (lf 135804250415303) (lf 108861181181966) (lf 135804250415303) (lf 135804250415303)) (lf 17248813248)) (node (node (lf 3288440841) (lf 8265105198911463276568) (lf 3288440841) (lf 3288440841)) (node (lf 12953526453) (lf 11007123492) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 11006509092) (lf 15101305037) (lf 15101305037)) (lf 3260741)) (node (node (lf 31337759285257) (lf 954875276826345512) (lf 31337759285257) (lf 31337759285257)) (node (lf 1153027620231151800) (lf 135250333057072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 6789149506826970382372) (lf 16443580645) (lf 16443580645)) (lf 3408255)) (node (node (lf 22542605918217) (lf 864790089736650804) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 9127198728) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040935598) (lf 1108004263508508752) (lf 16040935598) (lf 16040935598)) (lf 1008913530458210348))) (node (node (node (lf 13355901063) (lf 16912769148) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864357) (lf 1130511268005314572) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348761) (lf 78070694674446) (lf 53332287348761) (lf 53332287348761)) (lf 3326217)) (node (node (lf 5704425491) (lf 774706002561171486) (lf 5704425491) (lf 5704425491)) (node (lf 1564827) (lf 15973179502) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 14496235568) (lf 15101321431) (lf 15101321431)) (lf 3244369)) (node (node (lf 972878684850667656) (lf 95669054717996) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11953940561512599404548) (lf 1130533261996294212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798631) (lf 891803990382477350) (lf 7986798631) (lf 7986798631)) (lf 954852741401444376)) (node (node (lf 57727649128457) (lf 138550545711156) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028197523471) (lf 882780298319101960) (lf 61028197523471) (lf 61028197523471)) (lf 139104664576213) (lf 954862087988478004)))) (node (node (node (node (lf 1597575) (lf 954875284275494988) (lf 1597575) (lf 1597575)) (node (lf 130304812884133) (lf 123158993305676) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135158293) (lf 118756651761676) (lf 64327135158293) (lf 64327135158293)) (lf 7986913337)) (node (node (lf 5167751181) (lf 7895981166252251250712) (lf 5167751181) (lf 5167751181)) (node (lf 9002839869819446395028) (lf 1130534357884059662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 680011) (lf 135249863294996) (lf 680011) (lf 680011)) (lf 3490079)) (node (node (lf 1237015) (lf 9298023791147809767454) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 882796796832153638) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 13288210502) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795)) (node (node (lf 319523) (lf 1135001672419491884) (lf 319523) (lf 319523)) (node (lf 13356277897) (lf 1130531064315183192) (lf 13356277897) (lf 13356277897)) (node (lf 15906726059) (lf 972886377069330480) (lf 15906726059) (lf 15906726059)) (lf 89620801503262))) (node (node (node (lf 4630814725) (lf 117653516173347) (lf 4630814725) (lf 4630814725)) (node (lf 105015105872015) (lf 138553498501216) (lf 105015105872015) (lf 105015105872015)) (node (lf 9003002018649834406036) (lf 1062926485121794060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141304224719037)) (node (node (lf 783713206178758790) (lf 105563317338136) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1107986675349635222) (lf 10403102742) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224371956932425629850) (lf 972859988790083606) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391803)) (node (node (lf 14429642899) (lf 11543085096) (lf 14429642899) (lf 14429642899)) (node (lf 1564831) (lf 138001863180336) (lf 1564831) (lf 1564831)) (node (lf 1876069) (lf 135254426697816) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 1026919682161262724) (lf 112161863598126) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772262603) (lf 76974940848136) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 9002983986652628320312) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 10939383848))) (node (node (node (lf 2617368583) (lf 1135023665269669972) (lf 2617368583) (lf 2617368583)) (node (lf 4362477613) (lf 1044920334828765192) (lf 4362477613) (lf 4362477613)) (node (lf 135804116066455) (lf 130851414065166) (lf 135804116066455) (lf 135804116066455)) (lf 3219847)) (node (node (lf 1225005487863463944) (lf 138548666662936) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 105565532881048) (lf 12349300792) (lf 105565532881048) (lf 105565532881048)) (node (lf 16980353229) (lf 17181212708) (lf 16980353229) (lf 16980353229)) (lf 3211591)) (node (node (lf 10330573028832560988180) (lf 117653516173352) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1597507) (lf 138001057972280) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 1153012775078117412) (lf 15906676933) (lf 15906676933)) (lf 3539327)) (node (node (lf 57727649128487) (lf 9298023803242437673012) (lf 57727649128487) (lf 57727649128487)) (node (lf 990904631520952460) (lf 127552476479496) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662547) (lf 9076843038133824847960) (lf 16443662547) (lf 16443662547)) (lf 1135014320024813612))) (node (node (node (lf 9740061028098481635332) (lf 6420178589958019465240) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 93091568025198314593337364) (lf 1130537656284774412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385241) (lf 828740402130911246) (lf 5973385241) (lf 5973385241)) (lf 3277077)) (node (node (lf 3556941829) (lf 9297933719155262193694) (lf 3556941829) (lf 3556941829)) (node (lf 1400987) (lf 2097307) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 16509747248) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 1269899) (lf 7822230229749414133804) (lf 1269899) (lf 1269899)) (node (lf 15369609413) (lf 108862053679174) (lf 15369609413) (lf 15369609413)) (node (lf 15638257863) (lf 1098969576328527910) (lf 15638257863) (lf 15638257863)) (lf 1008913529116033048)) (node (node (lf 15772000427) (lf 9298077853035035983936) (lf 15772000427) (lf 15772000427)) (node (lf 5436465229) (lf 1062924286098276360) (lf 5436465229) (lf 5436465229)) (lf 139104664330421) (lf 1008913530995081268)))) (node (node (node (node (lf 1335443) (lf 1008918477656555596) (lf 1335443) (lf 1335443)) (node (lf 1062944631225090188) (lf 1135023662652096590) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 135249326424076) (lf 64327135043605) (lf 64327135043605)) (lf 7852597337)) (node (node (lf 112159649513604) (lf 783709903281045528) (lf 112159649513604) (lf 112159649513604)) (node (lf 12416606359) (lf 747682760227078164) (lf 12416606359) (lf 12416606359)) (node (lf 1810635) (lf 828743700665794580) (lf 1810635) (lf 1810635)) (lf 3260709)) (node (node (lf 47830433718279) (lf 10603839518) (lf 47830433718279) (lf 47830433718279)) (node (lf 16980091053) (lf 91269867634726) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 135253218738246) (lf 1876163) (lf 1876163)) (lf 3309923)) (node (node (lf 1368227) (lf 8265105209906579554348) (lf 1368227) (lf 1368227)) (node (lf 15638143173) (lf 1130538760896692312) (lf 15638143173) (lf 15638143173)) (node (lf 68726792233005) (lf 130849266335792) (lf 68726792233005) (lf 68726792233005)) (lf 963857187447791646))) (node (node (node (lf 13221568645) (lf 639011) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260774) (lf 10402988040) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 1153051256375050252) (lf 1761367) (lf 1761367)) (lf 210014640652382)) (node (node (lf 95668115988614) (lf 9298077831044803428376) (lf 95668115988614) (lf 95668115988614)) (node (lf 35737953542185) (lf 882790749182656534) (lf 35737953542185) (lf 35737953542185)) (node (lf 794717) (lf 972859988790345750) (lf 794717) (lf 794717)) (lf 3440961)) (node (node (lf 14429642887) (lf 11677319208) (lf 14429642887) (lf 14429642887)) (node (lf 1441187619047702584) (lf 16844980272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 17181769832) (lf 7047258149) (lf 7047258149)) (lf 3375485)) (node (node (lf 88859811084653856798556166) (lf 1135002771931119662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 639585917098639368) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 9076897063737167347768) (lf 1957999) (lf 1957999)) (lf 1335336))) (node (node (node (lf 4765048839) (lf 14362894422) (lf 4765048839) (lf 4765048839)) (node (lf 1482931) (lf 1130537656016338952) (lf 1482931) (lf 1482931)) (node (lf 9076770979996205891734) (lf 738668407435853838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3350935)) (node (node (lf 1543675923) (lf 864777994169024542) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371881738282) (lf 16845946950) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 794719) (lf 127554489745446) (lf 794719) (lf 794719)) (lf 3375437)) (node (node (lf 101715094462601) (lf 1135023662652096552) (lf 101715094462601) (lf 101715094462601)) (node (lf 680003) (lf 1130534360702631992) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1098968476816900132) (lf 15369543845) (lf 15369543845)) (lf 810737553325326360)) (node (node (lf 31339370061861) (lf 12080234548) (lf 31339370061861) (lf 31339370061861)) (node (lf 1062970472097415308) (lf 7969732104954111623176) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2007157) (lf 107214061289518))) (node (node (node (lf 1006739467) (lf 86871619387416) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573461) (lf 10403037198) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441764505) (lf 7969885230639977381902) (lf 119311441764505) (lf 119311441764505)) (lf 3408153)) (node (node (lf 117108257235091) (lf 95668115193886) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548349) (lf 90170355744804) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 12348686392) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490135)) (node (node (lf 156136825651212) (lf 7822284272944942678060) (lf 156136825651212) (lf 156136825651212)) (node (lf 8412670172895966150788) (lf 1130533262130511942) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 8560172046994641551398) (lf 16040911015) (lf 16040911015)) (lf 1134996726496591896)) (node (node (lf 1417261) (lf 116561118134336) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 7305739390291907379208) (lf 1728595) (lf 1728595)) (lf 1103514964915290292) (lf 1135006073083625524))))))
set_option maxRecDepth 524288 in
private def p23002 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b2e0cb8eca8dfb126437e87390e093bd60368e609de714f42b1858a88ab160c308445388aa114a213c427096d1c9e39e87268e5f1cdc3974ef18412150c1e48ee68d6b1d3435a82de887b00ec03e44398872127421e4eef8aea1632776c2f304793bae172823c9dd30cbc15882e3069519e601a841b01be0dc409186c90e7619e2773c58f0b453b96293852900453b8e14f82fc9dc3089c05d4ed19da21b6a229c453096d1c6e39e871b0a2d3b7e36d85c70e1a1cca76ec22b0b8d3b6e1ac802b06e13b662b985cc9d8f3b1c2d94ed78baa18d42fc4ed58d0a1a42230c02b08c13b4e2ea86108383065c2b881c09da31c343544ecf894e0f52766c6d50e413b2e11581be9d9316d4763c52b0bf111861ac854708320dc222fc45f094a1182762c47f0cdb100c22e42b98e1a19b215bc2b705d60ae2398c039014119f6003814085371cc433e429785360b8c14b4c89899a3216277850a99070c942708e848c070b3416488a68bfb1334243850a8b7b180c28e85fc8b7316f428d85b898fb133c1ef46ad8e6a1ab263dc6490a21172e2c985ca98f3020404e4c3d89a2192261dc335056130e661d8c3c986703940a04c2f987230bc6198c30987b31e463d861f18f930ee61d86250c42321261dcc830c46322261ccc3d1876188461c4c3d8c4a188c61e4c338c3e30ca761c081016d028604080a09ccb189c325451386623992288c51309361442760c4f10a153afe040809e9d7b05dc04f4da9810202e26c8cd911b513aee0d081f500453ae62b985c89d6f0cc41a54dd9844e17326dfc571070f0d6c1c34db99b7e188430f8db89b7f36fc3128dd89d6b15f42e44eb386b6017c1c44eb184be0bf26dac6170c2a36d2757c19f0afe14d2756c57f00ca0722755c58b037e3aa62e787208e97034c60e46eb8daa1baa378c74b0e9a1bc2753c013003202e2752cb930c262e52751c1f304793a862f38ab29d3f10843a286f58e721bd22edc5350c52176c25b4e9d8ae616323a0c1951c9a06aa330c7410cc23a5e38884fc86df0d641b7438386b60e0a36ac73b0da909ee13d8e9719be072c6684e9783c6075c664427b999633c40e88cd8834f06540d342138426155431a86471c7209ea2ebc6290bad09ee24385f88427155431a85b50b6619243238317099e3a5c2858213095212ac05f8e391bfe38a42fd827b05f93a6e5798ae50c322ba274cc3590a7a0dba74bc649062e02fc71c8dff1c5207cc2fd82890435175e2eb84b69d2b07cc04380b69d273a4c06980c518a13a4e60380cd18293a462fb86389d1f0ed425d83ca814f04b427981928147028c00480a68ba30cdc2e84e859d0a13f2746c4d306ea0f5a058c3290162061a736c3231cd917ce2f985ef0a693a2e305863e9d130c442cf86309d0f13fc742c3411d071c5438b86c2831f05cc0c74e81889a198c349465789fa10740be463b89ae18ea08ac6270c7218ec2ea85550a69043e087800b02290d560ce803d0aba0a240db435386aa0b841a94655800a195c32a439180de0e4273fc4ff1cfb190c73dcdeb0e1d1a0639c868087230d8c22b8581072136a66d08d8d0c3a36a26c8cd911b16186c6d24d918c4a18646c84e798a7e069a73bc0cf01a233b273ac54f0b1939ce13382fc9ce3134c1ed4e6f84be0aca736c307068139a61b0819d0096008a396c403096d0f462ab83d106fd1b4639d872c8d471c34368469d8e7a1a72088c047051e044232fc65f0d45022e0bb808a8c033914543427d84fa15742ec86008cd31a6427f86690e311a3e734868e9c0716fc12146e99c061ba2735c5930b911b9e26e84bf07e213fc3738e698e9a1c3a082c0ff020a008a733c52b0bf539960f982429cc7134c21a4e6186c60e4233bc3630b0a0e4232dc65b0ced397e18c83508cef19dc07d4e5d8e9a1b9a72dc7310ced1ca639b87289cb317542fc4e57899e0f5a72ac6270c751b2e39e86ca8df31d3437c4e538d0a1c42332c6650dd139466fc87109c9f1be43a6873e8dff1c5c37f46638cc61bf2726c6d10e1a1a82725c3171c45392635987390d0d391e365873d0e4539160b981770171390e2f4830d0c5d390671b85930b6938fe2bd85c89c7b07cc11f4e3b9c76187c3108d009c77340c3118d2e9a77341c69a86251a7538e6292852b0b9138de28c851b0b9138d633387469c6705fc318808d0b3a388a718c6411c5f37ac39f4e2d8e9e38ae6fc8e189c530c5c1a54e1986163862713c2d51bcd38960d081a305f93886710833e9c4707cc1104e219bc6190a70fc3b9096d3876313831f0b6218f270dc0690171386626585e90c5d385e703833e9c2b1af4342c7430d091ac63a186b09c270d941b384b69c2310042264e0f82fa18bc07485df086d383612f8e0b83e60c6c17e4e09899605f2703cdf90d793816265862e8d4b041c0b845d182e604ac0c745cf8e761a9205fc5cf0a46174205ec0bd002202fa362c6690d89380e39a87529c0313b43214dff866219226fec0e5004506460b981909bf7100c21b4df98e861d026fbc061017137d60c38df38d7637c63a6868e9bdf061c6f6c7550d2f1c5c34b4deb8e9a1d2a6f4c2e30565379e18a834a9bcb0d046f1c74b0e9a1aea345c17f0ccf199c345434589ba13fa1a1c34505b20d0a6f0c4bf060a05f26efc4e1064a0612281c3b707a9140628184910a01) (q (ReplayFast.packedGroup 6 0x11a42264fe9838a30ea7f3c3271f9b13947e64fe58bbe38127f1c60b1fc30c9c3204fdf865e3cea7eec7491f451bc620084690c16109437886409fb7139c6f58fd9865a3f32718c4e7065a182c7188fa29faf133c2854fd584be0a527e9ce070c613f4620380e69f9f073c6b946f78d1a1bda7e6c60b0c813f2e10d8fc98ab206da3a2c7450c5d3f1e18b8f9c9f8b100c22d4fc38bbe0a527e0c4ef090614327dfce9107b53ef618986309f77041c14a4fb980d6008a7dbc4c31c853ed627885d09f6711b42804fb1865a37bc3204faf811a16741104fad8b8a190a7d5c0f102f93ea66fc8e429f4f25642e2893e8dd3190c37483f29f4b130c2f3862e9f47179c7024fa19c5e18ba7cfc6af0ea9108637a84209f3b0cc41a84f9b894a10ca7ccc4ef08f6143237fc6ff0ea93e5e1868e4301e21d1c333817c9f2b086c0fb85b29f270cbc6f3c2cf1bcd3e4608b860505693e3e2a981b2869f0cbc169834e8d2b19d434a4c3382ba30ca7c6c5531f1700f40da4dfd80d237f277cc5ff0bf2097c77c4111885e04427c4c53f0b153c4620f8f108e6b01ac39a452b8a5617fa0b2c165021d3e1e35d83409edf011c7b74f8589e606427c1c5531d393e062af804b1e893dfe023855d051e06da7bec8c507ea2352017c53f005d3dee2af804b06fd3de61978e269eef1af419f45998b3207f27bac52b0a3617fa7b9c53f0ac63d24017469f8d3e06a27b8c53d1ee13bf62b183e51df902862a5836f034e0eec0ff80a09ee30dc41b784c108020f34380c6e30e013b2e2b58eca9edf154c7b6c287036d3dae2a5836e9ed30edc2cd4f6784be0ad234fc69f01f53d962c281c883630a040d84efd9dfa0e1a7a5cf4b06dd3c2e03080811e1500be0178205034d3d8e01a826d03513d8637a87029ebf15740db4f5d84be0cd415a4f5b893611727acc31b1c453d5e0838dfa9e8f00f40328f469eab154c0da4f498d3a3d227a9c4a50a153d4601b854b1e9a09b47a7c6d30cbe06a27a6c41b06e13d2e3658f498e46162a10ac1e31e9106c610a81b09e93152c0d38e4d06e13d1e2bc85531e8b07240db823903693d0e2af81b69e83157c0da4f3f80c6057c03e4e5b807a06c234fce5b0d3d3cf615e816c9c7700dc29f858b0e461b2c34e836f034e0eec0ff873087bf159c71d43d987b2127c1ef46ab8ae2017c11583e50d553c9601a8f249e1715c402f85cf1dc206fa39ac23b0e6939e673c874c8853159439187210d961b5474c83f7070d109e21484269def017477b4c499e16312279dc2d306953ce6197834c9e6f13f432c87109e6b097c1484f338b060722798c1fb0a693c2e7858cce8c6f18dc2de4f2f88620dfa796c5230b65020e04181fc9e5711e423688d09e5338dc74e4f2787863a62792c41b06d93c8e2a6858c9e430a2c2194f1f8d6e1a0a78ec331069d3c6e2be8e608e87015c3a14f198e423c5e2e781c09c7738ec6a94f15899e0f52789c10101cd1d36018874c9e23151c1b84f0f9c8e0daa785c0cd19953c1e253850e9dff15d47694d63833e008c6a7c26501cd1cde39b8d631a9e075c6ac4ea9886a12b41eb4e91894e142a747c69909313a2e278818c8cab01fc32a408b8772022a73cce471a7538ee7548d3a9c1b34ec29e80350e461b2c1b84db58aca0e1a6a9c0570452159c0df4d3b8a7a162a135c20104d60b7a3a6c3c51d311aae3558dbe8e873c2c2b882290d551cf671c8f048e770cdc39cc4f103211b762b98e6a8d571b7435581be8e6f1cdc6ae81d31aa51cde0ed81ed1a991cd62bf81c88e3f396c0024679829219e232bc4bf0cad1c762b38e0c8e2f14e4783471582e63bfa109c59304251c3671d8d3a8e17184c6da4195832a39e2384c6271d211c1e2728e8a8d8f0fd474741ab832a06aa0d4c19503510dae1ac836a86db0d641b6437386b20dca0e1c197038506ee0cb81ba87130d6c1c441bf832e06fa0dec19703790e161ad83848d331b1c34c468d8d8e1a32357c7170d5d1ae638b87148cdf1ae4337465d8e1a197236dc70d0db51b8e39a86e28ceb1cd433a46b38e721aca32cc7430cb10b7e3a182de8dc31d0c37046b78e9a1ada377c7370ddd097639e825c8ca71cec32945178e3e145a382c71d0a2d126638584988e071c1424c47018e0e126235bc70109311abe38484988cb31c0c24c42df8d6e0b7a12ec6af04b9001632c80048ca7194c002465d8cba0012764c6350aaa3b22786c52b0b693c2e2b8805f07ce0e1a784c47b1911070602f81c09b7f017c6df40a782e6029a31dc6270c7502c627580b09c530cc471443d186c20f42073c17501cd177631485dc83fb06840fe41c9833e07220dcc19d037106de0ce81b6836706740d941b5833a06d21bfc36106fd166e315859a8c73189c31c440d86ce10320d8c19d036106360b9818c832705cc0c9418b82e6062a31ec6270c7938161898e049c3b135c70e4ead85e60bb415942258046149c0e44125824a008a10fc21f05ca0892755c0671cc138360eb8eaa84730cd47064233833e3ab4119823905391aae35c86aa9e0f07b42c5429d853a0bf2782c57b0c213aae0cb822b1d553c0e754858a9cff137c73f4f0180fa002405d4eff866e062a77ececd0b151bce3a186f29df7385419e4ef786b63bda33bc0710ced0dc61ac83709df30c7417e4ed78aaa3b5a77bc4430711) (ReplayFast.packedGroup 6 0x6a6824823b004e013c1f683630352417c022842c835308ec013804f07da05d40bb842d1cd2333c5c78b3d163e14fc0d4442d9c8a2cd40648a8a809f009c11d804f07db01b4216404f809e08ec1f6843195da0bdc17785cb1c8a08f21f6c04f0a7a009c59e8e4501922a0c5c781a980a21c72027c02704760d8c824807120be010456980c9009e391453d404f88620d8c82f804300e214f455e8b8f07da158c39187251c1a1a7415c81a900ee3914027443180e240e4216cb3d0853032454943ed9de62e3a027c04f152506a658180f50351009e013800701aa032c3004027804e41241f68aed02ee035404e8b091c9a2c321f6cebd2091009e11d904915da05dc012802b0052009c1f6855707a60dfc052839304322c1c2188a9c87db1a7c582423ba09201cc57683ed085208ec012802b0052009c21683d315b110b60bb80a504322c1454e855706fe10b41d7465f959a2b4211dcabd15da05dc11d80d5013e027433581ff04321b4c32f8cce8cd70eec74c8acc84772bb455e8007008219ac05183bb04761b2c74c80d5159919ae0218041000e2af40ff823b0d3a0654567423b847605d40b9866b0dae01dc064814315ba15941c4843f1c8a050453d814514f908ee0bb817300a601440278b1b04762a3a214c42916712c361dd83d31d322cd2584cabd15da07fc10c819515fd10a60298aed02ee10a4012802b013e0f4c59a4429957a2bb40bb8429013e02741dd83d303fe086459a8e9915fe1b4c32fc65f032910a60228b350aca2af459e84291a750fb6824807315da0fb459c8b4900a62c240bb809f07a60eaa584cabd207a3bf459e43ed81aa2ddc5c78565157a2bb41f68acd1d7a028c0128045008607fc582853f20490fb62b28053011a2af40158ef30e461c8436586d5070e0e241f683eb1ee12b5e2b28d3a95a3029410c8cce959b0f4c5b44ac99cd62bb2563c1c504792afe2be85cc957b2bb455d8abd157d2b0e2bf8e6a957f12ac51f4abd957e07bc0f08abd16112afe55d8b4303d22af457f4abb95762af6824869f80861a7a55dc4ab208e29065208b1115fe073c52444318862187c5864ab98c9e18e255bc13102d92a660ae807c8d3f156410c81b489571a7c568806509562b4c8248b2320991a7e2558ad703a62b4a255c4ab02ce1a7c15490471d351a7e34f84ab164e01ec7728f228d3f01e4255c2f705de128c258869f09560184032806700c608f455d8abd14fa2b0c0eb81cb04522b1c55c86dd1ede0d5456483a315322b3421d83ef157e107c4dc44ab8d3e05d40b9904916462d3c55b8141055612aa5a7d029054e2ae455e81e3158d2c8e10c902e895712ac258839d15f70e9422c469f8d3e2a1e01c90488d3f2c8c57d807d00c201940339029150e0e94790869f03963122543c6dd0a9a019c03280611dde2a1a57dcb23169e412c0cf8afa969f019457d4a878956045c258846305de0bdc11e8b3d150e2ce45888b49169e2e041178447137540a6814903e95f70e8c57d903f968640fc5884b238ab206d410c90488d3f12c425184350956045c22d8b2316362c5c54f84430836052446445498a9209cc34f47c381261f0a830c2f705ce05dc04f80a30086087282fc17502ee067c0388022a0bb12d425181770146027402283d4a0b713b40c350598a7207742c54fbd89963ef282bcdf3067d2e061f483e717013d960388f64a0ab132c318505385521172593cad315d2075c568471f8e3e2c440f78b268e3f07540ee8b4281f71c7c07d45cb8afa172a828c3c500620814827c54b0d431a840d34f49805e14fc7a4502f807a40ba826cacf03be2b5a76cc5931db1412e0ba817706c200fc011504995c22b4c0698a66a08f15348185045843616e2818c5790b19399e73385b48d4340c4350504380be1c72017c1e3005d41062c98eaea07f074457f4f2182ea128c258810d1e42042a81ec53d0a7e2cd40258afe82ab07640aa80769dcb05d40bb8ee4a0770f241b7503982ee05cc11dc23b018140de2a9858c9607053c0a28b03054e2ae281ac4e11ffd40ce2bc81c89de33bc439590318d460dba112c19f044940be0ba8177036a067428f8022a04f149c813502d8a5214bc2e4502b864a0cfa57dd0290746290652081cb03c22912520cafb03aa2902814d02903c6075c57d50299612072c59350278a5a1722812cf490329408e10387d2830704740c1470989aa0c743844f818b0a01c47c05021812e05fa80fc36706c6116a80ec4bf1f5504ee09a813b0045406e26f84bf0cb14066201847d0869405e1b0836507a917d62f885f50a69405619b84f3027a063a809c5250a3217fa808c3b1075215dc730500f897e125a806c3370256062a0c6c4f3025a0632805c4f3025a063a804c4bf092e394c27e500787f21374802c4bf092e394c27f5003815a0fe40c3868f0a01400625684a708b93ffe0c38ffd8d1e13f224bc30f012605fa1dec40108d61092122c497077a108a120c24505da09027ecc4e71fb13ab6756823e9ff7182c2264ff99bc619027fbc4ef0906142a7fac3190c8a0d3a7f9c3191ca93fc618c864506a138061968e009f8703a47e14fef8662389a295c6450c7239542aa852b0b6d3e7618a8f9c9c0702a47014f99899a3e6213ac2dd04e93fb60d9855d0ab218f27f5c2d506a53a262638e88879b0ed41e6444d8802))) (q (ReplayFast.packedGroup 6 0xaca69dc25f1a751a56273846b0d29437e1968ebca1bb00ec08650db8eaa1a5c56450d99bd62c4286bc3270681056e166807502b54356030807c9c0f381c1a050d39c0e3812868c0f31fb905661668158a19f199c3aa504fa09e3112866c3331c4d432e0f38d72a13f427c15a50c9895e128421a50c78d06430e1958df10251427684e8bd119b6077468150798c9e1c227e7ce15067d3a663278e549abb13148614d4d860a41e25face9914112f765ee8d5d1f9e2fd25eecbdd03ba07a46a646e989d21ba2862c4c5060a430e079817ca1830184032823ca17f3e4c845d08b14113fa60978fe8a17b2ff46bd81cf1ac12f765ee81d117c942ee04a817aa173093c4e450b7862629f285ac60b177542ce1898e088d2b100434a4c05980a078c5f150b197d62ff40eb8c04a15f097c158506b862641aa65cc08d20d9327664e8145197142b60c78069032142ae66c8c4d045e33d2854c22b1a85429e01c807c949b07c452681ed14b107c65258b3303e22d12852c5f90525428e74a8ec3044142861278966a13f160c03581c8816f018405b807c9fbb0c4c704868d1fb902de00480b683cb427c0f281d91991427e5e681cd1795427684e81db03b22f5a84eccdf03e22f3284dc32b1f9942662e28a269e0301847804faf86263eba84bc0651e65425619c8e0a9c2311ac7085093822e0aea848c4c7078e18c27b1c0e91ec542260749088a11f0c141a0508d860e18ba732ce6515f1422e74c864f19f142260468178a10f04b40b6508588fe0b4455b508387ee289a840d03914f941fe76a8a7ca0fb17dc74d507b860a29f283cc4c502fd3eb62748faca0ef0c9475e50759d021d5a7c8cb111f220612839c49d095a0f72838c68504ae41a2837c1a31ee5380e7008e0320b541ae265906aa0db199c543506b8c6238d45434faf9bf21a1418d84cb161a2a1c31882f31f5d3bee3268cf8825313b477d412582520492834c6bd0681419e0468e70a0cb096c35a50638652061a82fc17504c2382a82cc4cb0626413c0be4fc3816a3f0a827ce351c0941360d68ebea0970dd480c504783220204772503f8bf20a5281ec5f9052d40e670a83409be737cc1a0502f864a0b2c82b8ac8a0530dd41ec5025852e2cd421c5021803a02e2801c2f305ca0bdc7984ff985e60b941494fc38166008a7dcc0fd00453ec613185dc8f9f342c69f861b1a951f363e687cf0a69219e433886b0a693eae275883c9ee709840114f7189a60dd4633843295ff019457f4f6b8622132c6228e350c613da635e868518893d8e2ef829883fb0edc1dc81fc9eab07e41234f4d9a4a333c0e88cdc9e63389479882fc9e83010c7aa4f2f808631e2790c257188a3c4670a83429e07093c6264e939d26304467680c718993bf60688c109df702ac0c34ee5831e064403480ba808b01141bf4eab87623aac1d34ec7810e07f275ec0ad09d6061a74dc375091610e213cc27905f93a6612c89669cdb094473643cd87ee0f320fbc1f71ed13a06362833e9cf7381407485df087136e627381869b6f0c940c34d538d0a29f269dc33705f9319e25683d4988b132c24b4c33966a06d401e83b08e37178c38d4bc38ace4162122c49304892efe26e900282ab01440aa4215806e08525dec5650b15060e2738182977713b47d84b8f86163eaa5c0c1e31ee52dde01a8f4c84bb066c12e4b23861e2c8a588c4ed16212a1e1898a8696d300dc7b54b65806a3c425a7c063186506c602181b09693075c6a9473986661ce25a1c3ef0ad208b42c785c6967b36e4309861b0c3236da0dcc55903711a862ad86a096730d8c82f4b3580963d0213ac32d1be237ac13a4b278666402a13ac4ed16220614302811708b9083613a820c964713248104b1f89923bec8104b1b89920cfc70a9020962f12fc185847909fa394c80e4b11865a1902586c31309961a146fc817d1f863812584c4c301e60c4c0be4b0789ca0c9c3058ff915992c16262849694fb132453e4b0389be13f257fc06104812ba638784fc95a3136c25f84fc959b0b2c1a146959d02061206dc1870d2a036a07dc07f005a03ea564c4e7023a061254ec4fd1cf61902549c12b066e0ac2547c23f048602047dc4a8b860e3e92543c4cb02fd2a0e2208c44950316c431d4a7d812a05fa0dcc043043206e253dc337031d1c962ac821703691a860248f2e8cd700dc2a583708cbf197c33581ef03ba3182335cc7303aa319a32fcbbd177e075c5e14601977a072c5dd45cb98be31840e78bbe805305d40bb80288863155476342ef94ce030c53f423b8d963a620d4cf03037d009e0138a3f086241240b98da920922a1c57685cb1d7a0f4c0d48177013a07fc1dd8abd05de10b411d4431950e2bb4033806500c2412475e85cb07a631240bb809d03fe3af41dd8aed0b962af40d48431085b152c21644298a9600dc21445cb82ee086404e443196ca2da458b8743151510b601b86a083532bfc59a8037035110a678882731e9d0bbe5b480cd151508ee66780cd1501009e013904915a60bbc11d817307db01ac6d442ef85ee0bbc0b9823f017a08ee06a8428804f009c2b98ac883532af45768177013e02741dd81ff0432413c57f404f8a963d8a014c19d0086008a013cae920922bb40bb8027009e009401580290cbd013e013823b2092013c1f681a908620d8c82f804516d1) (q (ReplayFast.packedGroup 6 0x119c568517da2fa3f828ddc4cd086546e6256849f0865441626984328e831d041b941c980ca0722009c0132209324e23c8500991b32346488c8f192607841d28bc4a36f191431c4dfb899a11ec6fd51b5899613e47288e049dab2e3c76a8ac8a3670c1c5818a9d0e221c646fc86c5211a185c19f4fbb84be0b447dd51b1862e3f7a8d7c4f70c9d427e180909ea35b13dc8d5c64f150146a626d846d09f9469e185817ca34b0cac54e50bb899242ea83ec10720f90f7e0eb83de9d8f0c147634fad86563eb280ec30b203943de17b80270b3a0b9c110452b89a214aa050c03701412a3e87b8a8e841b0c2410646f189ca1bc233cc3590cf146861bd826100452f9e18291a097bf2f7c5f34e7d89be39f427e516d88f245b28d1c30f02fd433e8678de09d8f0c3c76351a19f9e05fa2adc55b06fd45c605591709c6b38d474450638156418a8cfc011000e0272883c5850a692f4e27086830d0a37c43888187019a13fa022c3d300892ee68838bd317720354628519d860a3a1a8cdc4ad093e10da8bed17d0ea9466626f8fe0a32f137c1938e86a30b06748c2504d863608748268220949b0c9c73f41f1949a07c2763c3131309101e7638d3a84c3101c1305195979e33c40ee8cd89a7705cc69d4b1b861e2c6a526ca4d03d607bc5ad5193860a05fa8c2c1a1043945ce8b988d984b2236277ec30721ad35c62ce80269ab704c4857454f8a9e154c1494b1f861e094c58f4d51863a17d431e4a9d89be2a725f9d1851df92f9e6ad8d71039e2fca5efcd5117ce072c5ef4d5183c207546a84f13860a40aa130c2611e2546462ac8f8aa31f0c941a04bd3a20e03240668bd2935b29f44d6518d8d0a05fa7dcc0411f7101162ab8044a31700ec14c40cb85c20a42061d18b0196030c60a48c988f22322061c0c317a5032e06380cb176d462e6288c0701a22ee2883cc4d220e33b27fec4e11ffa06128c4c3251be923262368473119109e61408278a30f156c2fc5185a30a30540678bd2a30b034c06a8bb69dfb33b477e8bcea30704b4242845aa30301a403590ae91b3095c46c517f839a332a7b9ce251ee60bf2670c22d045233828bec6b909fd45ee29285190bf142960ce81a32149249623989249c0f0c1c703908c91bf237c8bcc25104b2236a46fc8f9049e237a852c5330a4242928bbca8b060e385a8bac4e1064a13fc3478186a2e7237c12a88eaa2df11e48b75171865240d28b7c473116545b623688969fff13841928ffea07f438c81f516b8d721402701cdeb1be207cc19a8e02a2d3004c0038112a2cf2c8c70a90e8a2af14c428f85fea0ab0c4c3428df9150e415404691569c9317ac72450e788e204748738ac8a2cb100c13a404f9c9a013a8b1c55d0bf545860348140a1db0024876511b8012001c05c5083807a01f21f9c4e9015e0fca5fac4d5086528de16983528c6742fc31989ec927b0c5c198911a8c6718cc49e8a81210524f649e8bf5141238ac51b511d83ba35ea49ec63319f23f1c49e4129865604a2336c4f30cd943be19a911c8c6743bc67c4277860209da2edc5810bb50fce2e283f2861b0c3431950db865a436c7e64a81863e2a028afc2c11e222e3a841d0831a5941fe83f8ebca2bb0c7c17e5129861644a2715ce2b0d7a0b0c1a1515b8ab617fa8acc5590b6539261858e492231455e2ce821ea2ab385489d5153863e45462d890b91c39453e19a8e3c9c430c9c710514d867214a429785c921ed452e67c8c5b01922f6a8a4cdf11bd6380a8a3c6471f8d4516180913aa1030c1484051438d0a44627dbd1191c6a3eda8a0c2c11f9e2e3a740c2711d010fce1da83f707e5392607c8e48a13342644e4513f84ca0ad289ec333062e0d427cbc4cb1f2d44ee193909ea2731aec89bcdeb1f9944ce6f88deb20b638040549132a26b0b941f64183815a060a899c5bf048d44c626483cca25f15dc29a512d85c60ad2895c3371f09055e0ab8686a25338ac35e909f85860cfa138c31304e1166611a85989ccf15547334a93a01a04ac84f8a92a2431564890512783e6388c10e91258086448e2a981b6a24300f40db511f950e3b5482d511d9be237ac7c882f31c05446e0f98e330e9e1a447014e098a9e163429285fa84e31a146fc8e0904e2381288cc30b098a03e40be4e338626132c3428df91c65380e1968e02a22f00ec08551158bd2413a889c5190bf54446342817c9e87012c7a14e499c9209da887c00b002601f285cc221043a42860218f5e927b428485c893ca21b129c1eb510b80860104148510986720d2a883c0cb179d436686c86baa20b001c08643ed84860fb411f5083a106285a881c4ed065a0612880c31d0bee135431e505b865a416a1eec4d307ba12b421d50f5a1ea00f41484eb78a4a163206ec3151d6d035e06e83e901ad0e2e1c583aea1ff16fc05482408d271a0434950fd88fa100c87dc3751cc543e62aa85b4a1ef06840cf823e9bdf380419684ed1bdd43d614890e3036943ce0308da8a1e3100c23e84d306ea10ca291c5230b6904e609c8133004543be4b3825513491cb6269872c97972f5c5e681d1179543b600380ba8b33021c2cc46ff8dfe1122875c40b096d43a61818340a1cf1a4c0abc68102ad207e40f8821004538be717909a9f2313b41968f90a1cb1cfc7d24f919be237ac7c850e38522157414a50e1866e) (ReplayFast.packedGroup 6 0xa9c154846315962ec42238a14850f0f541f28a0f07aa014c1c0838707ca0e143dc8ba107560e9c0b183c514ea2d1c14381ed00ca2d740b390a6870f0f943158629033a154c1f1855307ca18ac31385790b660e14143c2f905e208fc14343858786283a143cb2b168e08ac4de405387aa18ac313828716da154c02985b316dd014e5b585ed16e20f942f68b710ad20e145b583d5141e15b41e3873314de1b6c0408387009a014c02e8a4f1582420c09580b88bdb0e142ce828716da154c0ce86290c5615cc29a800f036e06d41ea82f9209915b61438b6d0aa6067459b856d0ac215cc2bc8b711632163c76e456d8c5618a41f1c8430a690e161438b6d16d62a341f383850db20f8c59b438580b218a41c383850ac215b421f861116e90f8e315872f16863ae45b8428782c62cdc0f681d716a62c6415482868713059c1d3437180b20f9c6da416382c62b6a143cb7316e9058e1ea828707c60e242a982870a86058c01a80e90bda476420790c906e2458c3698b570cde1aac1d28a528d57014c8f345ed81d21284257843b1726107c4ae4389850e058c01a80e907aa128425783890aba10ec2f685650dba1aac5c946dd9e4e391c56b45ed97162e941e1841f129d0e2614383d507120f8c5c54389850e0f541c483e38786254a1c4c56502c618a43138388850f0f543158627050e45645c643899c1a103c20f85f917250a1e1438f6d02c603a414390c907aa0e041d483a70f720f8a143c16307aa0a1c2f687170dba1ee45d083e307111ee6315862722b11b761e2894f083e2eb44a686dd17491c5e2b28e7902c60a1c2f68565110e1aae20f8e0c8bdb18a431391d0850f058c07483d5094212bc21d828708fa17b4355860b090e25841fa89568d57182c4a845ed8aba18ac31385b317423bfc6a04287881e1594706416387aa128425785ed1efe058c207843315c60a1c01883c50f6a0db423e86c90d9625442e787230c161aac3dc87170aca39e23dcc62b0c52189c0ce85530a6a15d42d98d408d572b5c3558717974e47848e7428795c617b47bf84af0942058c219840f07aa189c38b87b9050e0f0c1b584870d961c8c56b864717510a1e7bf87170f72103c14380470ab22e845de87230e421b2c36a837106d600041fb8db4850f3dfc443871712861a7c143494396ba18845d04887975a1a7c53b47b98a7a151c5d247178d560e941c446ab8aa618ac3148627033a0f0c3da847d090e14d44a885750c16191c5da416382c62b8a0b2c0312075058e2f68f7f07aa18ac313816307860f140b28553071216cc1f1c5530c5618a40ce8bad168e0f8c29a85790ae62cac3558baa87c71ee41d2841917310e261c4869f14b60ef606a8b468713154c31586270b6629d20b2c3c507863dfc0b282871efe1a7c5ae91cb17410a1e5368a770c4229ca0b2c381050e05941d341638bda0f544a7894302c60a1c0b2416387aa189c4aa85e70bda250c1ea862712aa130c7bf83810c561c5c1d58ba502c6221c1c4915917590e2629e85650b161c8c39086cb0daa3c9c8e4800107c60f841c484011ec20ef24a6cbaf07ca253238bc7b50c5618a417882f5033a154c38b494387aa1ed41c0862b0c520bc417a819d074e154c7b787178a6a15e48ee45ed87aa2aa451e87170bda253c313895522c63a8238bcaa9147a0f5425084af081e10ec864894322c62ab438b8aa4947b0f0c1e28aaf0d3e29924a1c47d12a23bfc3058ab48e2f159438b8e7914c91c5e29e869f155e2a8c1e18f0f0e2d17b61ea8aa90bda18a431385f915520ba417a8295036e00f40218a3d01a229922f6c2e90942189c17a84af0ab215748718aaf156610ec1e1894f12aa17b44a14b618c3e18945b04b3188822cc21f5c3eb0d6d479e0a780769edb15748f34047808e3db28f4c613173a479e31486271efe43242fc43d5896612841eb869f07a94796115893e96e7186c3098b5322c62dca8f1c61314bd44be0ce8553225d441e0158f268e4f18ac3148363220d1c6e393871b0b4106e614781b8a3c318a422a51dfa3be2c948b18b2f089e184c598444f8c52113a8efc3630c5612cc17d84a90942067430c8b310bb6157430f8b2e889f16042278610957f18ac55f51638c52189c8b15047a08e2fca8b1c28922c547762ba82b2a25f18ac3148363225d476e31584b305f612a42508b7516ce0d8c2ed51d98c52189c2fc51d78c422e4a215c55f0c52189c21585f8a3ab0ba41788627069619228e9cb950c362d5a8dbd1b716b147462ae85f8a39f070459451cd8a321842779c62b0c5206741b0855f0a693ad631591cd16a63bcc75a8b5ea39b0d8c31584b30c520bec25484a1033a47342ed85350afa473c30d8b74a39f3bcc30d8bb0a39b15642ae91cd0ace188459751cd8e2e472e3108bac96c7189430c8b62a36f186c5cf4229863246da0d3c207034d015e02b81d7045206a253dc2a714f547261e18543070e00041b741a98ace06a2664cbcb03d20774664415781e6055c6ae51b3864e12f48d951c788e612e45814e87864a138474351c5862e38ca8e1c0ad07f245d28e0c6bd0d861a146fc86b90caf195c70251bf89e20ccc0c747418a961d02850c28921413bc61db83da9d6715c47594db3879200c47784c9f999e36cc139c273193d2f466668cdb039e2f420d5c037035540e681c8de0a37b)))) (q (q (ReplayFast.packedGroup 6 0x2c4c0ed8b3285f707c41168b6303e246dc116c16301a2014c2af84a1095e0d54116416381a2014c779855f06c218ac31484a9095e0e5c1d082fb1d5e160c22c816312ba25644b183bd07ca11a45bd41638952014c2af80d1072e0e842578ef305f6160c22c81f10c560d843148eaf070e058c515838516962e6c0f68b5f06aa011c5d7841d15610e1602980d1072e0e8477982fb0b0607c41c383e516f618645c34163870a07b41de83e516aa2dec5c3844502c50ef65c18bb108822e6a1c3c05301a20e5c1d08ef305f6160c25484af08b2288c1c28f43038e26f41268f9313f90e1659d8b5108822d0217dc0530abe03441d0839703e2162477982f905e20bec11f8587070e0e1459d8b1316962d040ed83e5166628741aa8047169a107455143878c4e256449f85c51736396430f8bae870b014c0f882fb0abe03441cb83a103ae0e2458e8b25165a0d5402383e5165e0ef455042fb80a603441d0839703e23bcc25484af0af6116417d8b41164a2e7c0eb860b12c50bee25480530abe03441cb83a1095e3bcc2bd845903e20bec1c383851efe011c5b042fb8952014c2af80d1072e0e842578ef30af611640f886290c4e17e417d43878952014c2af80d1072e0e84257845903e218a4313841d0bf20e1a1c4c1d703da2c521c2caa715462ad41c28aa0870f2e145a68bb3165e0e1622081d712c50bee30f8b4d12ba28ac0eb8b31163907c6068805307462baa0b1c2a715890346068812514b6292c34f80d31471034609280d501a22d1c34f8a6a824b014c779855f033a058c17d8125070a07c452843859496296417c82f10e4e15f45238a5d047e075c8f241f180a63bcc0b182fb024a296429c8a4b0ac207c452381d71e32162a0f8c2fb02c6049452c8053166a167417c82e904423bcc2af83610c5618a4757858314ba29841f2895903e242848f1412580a62cd42ce82f905d208841c2812507110e160298b350b3a0be4174822105e20e1c0928243070a26f44ac824f15a904960298f4300960d8417a84af033a04921c3c3c7070e2e0a1e3c39700a50e1e17d859d00a62cd417c82e90442157c25084af072e0e845be8b3b16f60e1c4ac81ed16aa0d540238b85154e10dc1dec41d14390e1e02983971e86012c1b082f5095e06741f48a91024b01840408da900fa39a40928fb901cd0bee02981631de6158489785730af20e8c17d438587ce0f9454b42fb94a2292c52e8a470b1e0f941158edf1b7d0a1e1fc8958845b011c21b416381aa2b52029c3e3225e2bac0ce83e3045a1c9c2ae912f00a601cc0b180d5169a184c1d8844f16a108b611683e3225e014c0b182870a720bec59b8b1900a2077438e8227157e2dc217dc163045a014c1f1912f050e441c365872317862c4c0f791df1d690a1e06a8b44845b014c0b183850779014e0b183d500a60be4174819d045a154c8978b6714a23e341c28b7f04420f0c1c38b83141e0a1c17d43878c5618a42b988290a690e161ea87b8845b08b41f142fb87d22a42116c3d5045a0e1417d87b914b50bee1cd83d51eda0bec30f87b917590bee1b1862b09660bec25484a1033a2e645ce85590c26176c5cf4385845a058c5d0869f14e6034c5a2422d845a0e145758adb07360e1c1e3819d0e4e157457843c7833a0e1c393855d095e1284219816307860f5403383c708322b9a1e3c585129e39841e3861f168207b45ac43c7895212bc1539052870f058c1e1836307aa18ac314819d070e15f429a855d078e2cbc1cd861f16490f1e1e381d7169a187c1cd8b40878f159c2be85390c56162c39186cb1e4e00046ec81a8870f2cb45a581d712a50e1611683630c5618a40ce8a5914ba15f429a855d14be184c30f8a61089e2952116c22d1496058c1168a4f078629642df83d505f20bc42b489b712a608fc0f882a922c6478c530422d82c60f5401e85b30a7217b41e383c31b660e6c1168ebf070e29c42ae861f14ed08b64a985bf05f20bc41218f65136e08b41c243c78a7216fc17c82f1078e3afc1218a8d1eca015c58c43c78b3a0be4174822114de0f1c104898c8bdb058c1ea86a30aba12842578b37169a0f0c1cd85ed16811a8e01e81630b7e0f54178819d0e4e06d459b8e3d078626dc2e28a0e870f014c0ce8387007a06d40ff84a906c60674250862b09660bec2ed853902c60f0c773872b0d461d3453c8619073647a22d9c16316da0f0c5a28b6d07aa1284257839b172e16cc2ae8ba50bdb10cc20c8a128b670f542df82f1033a1c9c6198b291c7a08ac4db456d80c62a620eec1dd00a206a22b4c22704563d9452343e380a62b7a1c3cb7323b5058e0298b79225e2e2c0b1805316f244bc5c583630c5612cc17d84a9094206742ae85db22c6474a0b1cb930c26187c5ca844f1711014e571862b00a63ae4029816307020e1c1c48b450e6a2ca40e983a707562d6c030816721050e1e0298387071318ac17c82f10b9202fc2bf823c870f058c1c0873507122c4c0f781ed148e0e1c58a438982c60e040ee81d703b6292c599838780c20e248414385952a2a240eb8a84850f00f475f4053850e0e04029816307aa18ac31484a9095e06743dc8bab07860e145d18553169620a429a85750af22ec459681d50c16297457d8a14870b014c14383d50f722eac1e1838107aa058c25484af169607b40eb8b5f165a) (q (ReplayFast.packedGroup 6 0x361a3e6c4d308751ee60298f448f6b05f434286bd0bb51eae2f58c948def446437b84248ed30c9c3b447a1859e3ce2393c3150e4d1e5618e82948eef0d841b385f709aa10ea3b4c301227244ea3acc60b1c5a2c423a6cd5f1aaa07545f0456f8ade070a399c4f323051c761b08367083f135421a40978e3a025c20f472784be0b3c14a409788ca133426a84d30942128c1b2842701d61e0c417886d012e1c9c280870f0e221c646f886850d8a4074400873304721fa2399c31b01d61ccc40a913d0f5602c44234733860a0c8c19f82bd1fa91c9e43683f5108d0d5e12f82cf065e0ac204bc0eb105e14b428f800f06c2007405285bb0fae025c5918c35187e1a141e18356883f1c9c010800f021a326438e84d10e9a135c3a083610e66370c20f88548e9b213c07987768e670fd43994741902e03cc3b447338eda03cc41a472786c21c9c68a472b81d6216407987828e4f0084007810d01d6216420f8c988e3b2be457b8e1283cb07945e8471787f613fa389c0eb108e1eac432860b1a56350c1f48bba8a731344313836506ce14e236ec6dd07de0f9463246dd9b020f9c63442ef9c8a0bbc51f46a381d621ca29cc1730a71194e414859f0fa517b61c38cae85430a846cb459389de116a2c3c3331f09160e31386488af70cc47514545802e40820d3c545034d14e627884b689b30fbc42144af806e1d0222cc36106ce2fd2215c58d074d10762679016883338d4591441585a2356a1abc7110a010b7e0cc819b05bd03ae07583570a5a149c28f853110cd0f2620a86b686af10641ab837395c22b8c2c38d2c86af0dcc1ab885486e714c431683570a3e17e429c83730bce34d21abc357090e10aa1abc0eb0042005c007801d06ae126c25084a309a6207c29c83c90e9e03ac265852d0a4e147c298841d0fc212bc26c87770e7e1d1c2e886670f422c8c70187cc883b3eb441e435781d60d5c20e84590e9e122c23e877710b63e5c30587f71fc23e4c405453b84be0b3c58644af899614b4293851f0a6213643a3866716462e3c25744d98a5a149c28f85311d12390c257c7cd04721fda22cc36106ce11621abc35701d611f424384ae86af03ac2158357095f1b7442d435789b20d5c7d587a086af04f480f40eb8832132c1ab853b01d614e41b087110d0a37e425790b3150e38147de80e9011a177c2ce83dd10a914ee29c853b0e220f263428df9150e0f247de453b8832132c1abc50109fe136427084db09ba0d8c1b38799107611e42c1411f88f21df2075c419099615ec29c83610e221c4c3428df9095e1a048598a871f7a205c01a81650a761b24232848b08fa1da440e90b301d62a1c3ac8357011e194c73b811f02b21ed22c1d1830ed915ee27f84d90af514e620c85388af70d8c1b3850109fe3ecc23c84e1103a1da48c187948a730d8468644198a7215ec20c85ed0b2510662c1857b0d4610622bdc5830b660d84351857b109e2b6c68a8ad90b0f141c2828e128af716cc2c18587090e15ec3a7883d10b6149c1b1853106c21844305870707ca370236ec4e310791a8e316851f0a62103c2fc86a28d571a1c37a84228d470d842f38d108b0f1204242847d0eee434442745838b661194265858707ea15ec3888583090a11f441a90d10ed9161e2d984cb0d461c442c386aa8d471a146fc83610db914e62d984cb06c214e4351859308321aac38886851bf21b765438fbd011a16741ec85688d57119427e858309ba11f441a45938b66121c2c988168833213c41084d308311a8e29c84af0e22161e2f685b308ca132c8688587090a1ddc27e84dd0ed9161e2d984650996161c2c1c58309f917b62d9848d0b2643443b445db864e0cfa2c3cfb70b0d16ce1b08363074e165e293851f0b19164e26784188b0f42fc3fb458389ba136c41d457d88da21322bdc3130d0a37e48488a868ad3210c1fa88288a771a146fc8e7b2165116622c84328a730f141e1906a895f1a146fc90b3083e3812215c36106ce13342158459886a113e2ef80e920b110ae1b08367237510761b083670d0a37e48598e0501d2177c21d441986ca0d8480b83d707c716741eac08d20d50dce20c841b20b10a866d28447196d013e01a854b03be013c1b9429d85420a721e3c5930b2e090a1dec94501e6220a1c4c5f71f7505962a18164870f0e1c65584451a3d0e1e2218441196507c60f181f085f71334285422d86a60d2c18c864683cf08a467881e719cd08a60f181df1a0507c60ed81e71b11076e6d881df1b35058e29f81e317790496268822881a3012c0298b391f01014e09280d11712014c7798f4303b62d5c1448b930c3e18540b141db8c3a18940b1cb950aea2e2a092c16301a204945c54163873e014a092c12501a22d5c8eb842b00a5049606880531de63d0c14481250b063a940298ef3024a15e40688b8a824b03440298125073e2e2a092c12501a2014c5ca8f430512184c5c9412580a63d0c14480531de615ec2ba858101a22cfc5bc8b9316422e2c5c8853b2085034602980d1074207c40298ef3045a0bec2c181db094212a4029816305f60e1c1c4812506ea0ef2092c0531de615ec313895b0b06049417c82f1047e24ec7178fbc877b014c77982fb0af6160409287b916fe0f945d5438992ae0dd44a883f50a1625821c3c0531de6183c17d43858626385c7de41db8712) (ReplayFast.packedGroup 6 0x3c4424b425d81e20b04788817881c7038c12e867b02451f6625c84fc81f742cc07d8a86801f003c6fe47d3801e46823e3c00f1aa11e66007906e8f1f003c7b94139801e04e23c1c00f1f851df60078f308eef003c8014763801e2a3a3b0c00f208104ee007813a820b003c08245f5801e17d23a0c00f1ac51cde0078eba8be7003c2f94115801e045229ac00f0a69008e00780228e57191c31942f1897a137c178471d9e660ad2378c9ef12f6167c4ed46a380a6078c0f78a428cfb014c58046618aca3e221ebc05305f212cc17484a10c4e0f5c82245b383960784523459780a62c4c58081cf149514e651185c513890d161fc83448a630c9418284bf02fe1a145e9906882f703cc0bd452d801e0cd40f9825f0472417c0bb90f72216008c8c08ac68a4f0bcc17282908a3f147c44282c31105147e16382cb12810ef607883bc8053003c01490488017002c33e4507a32a141c5eb81d519bd141e0f781d7179911667d68ded01610fae1688f5c86e711b454e41578592025e12c8342801f003c0ab8660801f055c435800f0b6611942428b030e1e37ac0ab886b0b2e025c3f08fe310bd0d9e0748f3c86c7111c68c40eb84ae43a204bc00f012e03ac43584890b6503ae2cb80eb060a12fc1b1800f16061c3c38c8deb0d8a0d9c1b0919922760cdc09582bd0c0a3d9c40043678b2e0d8c25f809716061c443428de101d2003c245871c86cb12fc581870f1bd63f8a1b1c465012e05cc2cb830501d611b41b1862709aa116438e8e130bee03a427987f522aa37821b1c00f06c60d9c399886483e30cdc09582d11ecd025e0ab800f202a07c419b85d10256126c43585970a5a149c2988611012e0d8415e82b51ece0b8c8ab8ab883e3055c43584bf202a165c04b851f0a620c9c296864b0bf22a746a4861706c1055e007848d0b6500862728401097213e43878deb0df218fc1f58448803b025460a40178bce130c378400f801e21ac2d98373001e21ac2d98465012e005c00e848709021a8c29c80b902ad003e04b81f1001e1cac388868500420d943b183611bc2141c074877686cb13dc04b901d06ca41e43f54021812e07c400780eb0f060d9440a400f88ca003c23c8782801f0084007871d08b217dc085472b897e2c0a374c47906cb0b2c1b0c4bf0dd107c625f81f10e6e2c0c38886850e560c140bf808d02fa0d941b08a7d0e82135c1eb473783e213dc010800f021a025c3b1880901e62a6c648848f012e03ac40a8627097e137c27e8b1720121c3c3f587c7202a08e46f8878f02521f62389c30105820cfa374cb030e321b141f3c3050bb5055e1f381568b2f025c40845078a0e025c16582c70fd5141e04b876305861d82112c0a90e25047e2238cea814b0b640bf4097814a409c1b18017003a047c05c80970a2629fc56e886d15dd047e0b98097812e21ac1128507014a165c313811f0e6e12fc8d282390fcd165e04b85070c8e1e8439b4225844a025c43585070fc212fc3be84790dd213f22a2c32f0b2d08962838545044a181419987370f130b3c73742258042005c007801d04491cde04b886b0efa20d43fe4545814a0c5c04b9027066207cc38b854502e60d441a586470c4e0a722a2d027014a15142894717866238f2389cce121551ba63878df11bd602948138017003a02e428986e90f3204a43ef46e9a1be3eb43c44661897e21aa329c4df0e2d16de3888c928b2f0b3c7b3457d865a2b220e6c737039a077c0f181cb1af9073642a81cd219514b6239857c8a0f1a8c215c3191fbd029605287d287cf409c1f38942814b0294283808d0a4e147c1b183610856119404b886b097e0c3c0bf86850e222c0a283c36506c20f5c40e83d889b344b47ef40a58a3e003c28380a5036a333a052c0a50a0e409c26c90231b3d1366052836306c2165c1d585070fa6082c1038c291b2a1cc426c8c6e814b165c296851f0b6e141c6e890271ba6003c00e8d9d014a2e0461b45bb89be40222b4c5431b65141e04b856910d5107619585c5015e1ba2178c6610c61025e813852d0a3e0d8c2d980970c8a141c28282f10b6a10743298aed1c262dfc5d58b8d07ca210a178c317204e16cc04b85050a0e191400e85bb0b3a009c70982f123aa1c4c8df8ee5054e38f2389c5b3204e149c29884810e2516ee42d841d20c2384c17c882e812f21cc26784d1099a147c29885f90b66126c2dd8a37012d16ee18b832f06a1025e296851f0b76194c04b8ddc90e721cc4a6c32f1fe1250e81383631a2e313c1f48d1c910f02b485a43e787ce0f9462b4873a04e149c298850f09de13c4389c6110e2521b61f7879901561f7a37ec6fd1c21216e8248e1305d20be442cc053043521566b581d11b19213e04a884c848b100407982450d6d213619382cb17cd20a618b882890770b4c71447a1862a1e8241ac4df162d10b6103842c900f02a46f7476d8d0a468a0abc83b106a1db43cc8807059604740ab481d8a5a147c40e85b68ca7194c439484786460d0241ed18d0e2120be029821c905315ec1198e28904303cc85d481f861e08240bf481d89ae16d240bced11d651cae3958de08f0703ac3c14157860a055a405c4bf060a3a1a3fbce83067d1dce1fa84fe89f711e427d41f188f211cc3b941db83e2076a3f4cfa90e211f8626e84e10f3113ee27d8e5320391f5e6b48daf0396))) (q (q (ReplayFast.packedGroup 6 0xc9c2778b1b0fce20ac42b84cf0806297425b4283857a0c8431f8521001a007c29987650c7e0c8415e830510620a0c3bf875b064a40ac8bb87ef0d7a1dbc2ef875e8f171f9c42b4283864e18fc3c58305057a0cfc35d88310c0a13bc3cd840304ea1e9c3dd8283050a37ea3cdc305067e1aec6f887e7064214840cf800d003e14cc0d1819d021a17e43cd829922060b848494831a02a18fa3c5c63f10de0c9c15e8305067e1fbc35e85df0d0a37e485980e91bf63e8c182833f0d7637ac41884e91fc11a2e2ef868a8ef70a0c1428dfb0ef6434442847658bf6042c6fd8855061a215c26287b4864318fc3b282d1057a294c51e83050f16215c3f78321064a402c3cd478b860a1e2c3ff91191c921a1416d8f768f170c143f78fb706420c94805878a94a7120c64447658eca18fc24185210a6617ec29485210b1a1c3251ccec104ea1e9a3afc6850ebd200626583050682200470347658eca0b840cf8d5b0c7d1f6e3ed80ab0f21218618d829290ab28e4424c30d20b108260cf81a1041240b411f48018bbe1af440082968fe33eb43f2429383460674149844f05211f2e07491108f770c9c18281a3033a132c3f78f630f69080e35d86bd0d6a1a1410191a28c7f0c9c29985290c22067c0d1863f057a0b0c15b82b3022e294c17083370eca1e2c3f88fcd1bda440a3b2c1a3033a295231fc3270eca18fc4304765864e0c1419d81a3033a132c53291770fde1ed45f388490bbe17a4074808d0fe20a5c14c82d106361eec3e58b1f04a621543b24a65864e18fa530c4cf1d812976006801f06ea43ec8dc828d0215295614881072149255672891a8842b0bec2668f9a840b081410a4819897a42323fdd1650d751fbe869833e8fcf0c143f347d9a0b643fc70047d788e61f623e2c4e108f21ec625e84fc8ebf42cc345c0e91bf516d626f86428873024c0bc434988ea1f62186c30d0ebe1dba186c0f301e21fba17fc955101908263f287d104922032103c32f0fa23e4c29082090c4e14bc2da82070a4214cc31385fb14ba2eb2103c5210a66189c2fd819d14ba2c3c1038b4c841308240d081a306321f12104c5210a66295417f87d7062a0d2410485fb0f6229743bd8ca501e21fea104ca5505fe1f5c18a87b10d160c34290819f0a6606740b385fb0412206451e8439074609ea104c5210a6617ec006819d0036027410442a1870e0a823ebc68b061a06840d182fd033a2b3c1038ad28d173e4c17f81a103461a2c3e2ca6105f91a2e2908533069217ec3e2868b0f591ec6006801f02c2042a345c19f033a1f5a17fc7d106960bfc0ce819f039a14a4290858c85ff0c342908533033a0bfc18a886f0f62132c2fd88191c321a2c104ca65041608246af4a65984e081c6164a55861a2954532831514ce14840cf8533033a17ec3a687ad1b5e081c6b44a67833e06743e28819217a081c5f181d51aad29961a88a55861a06840d18a5505fa06740cf8a41159e2b4c10387ac94ab0d243df819d033e079251eca3d147317a451c468b811a1a2c3a3474d8e9a29546bb81cf17f50c360138e25061a28fe2948521033e06742c6827a861b1eb418a82ff0f621f042658a3f0d1a1d242f4830c947f1f04265852f0a4206740bf85b5147d2986006801b013a412252fc1a103460c5c8c28d7105f929763fd85e910dd296e2d8831f230929560f081cb17d11d7e07c875e94a7067c00a801f034643840a04a5189e2005400d8e8b031e0ce405d4a4f899e3efa4b0ccc91796337c0e78cd092ab095c3e84951861645023e2c7c50bd21f524a7c7d1149e06840d1894f14a629a453389510f660cbc17e8319062a29524a8ca4f14a6296a4a7c94f04aa25444aa494f92c2293c5298a6714d2294429485210a66068c3d783350efa253c18c87b314b7095c608494f94a21ebc19a8a4f14a629a415e8a5b059e253c3d94a5b949e294c52ac7b10f82148429985fb0bd23072529c00d003602724b0c25512c12946527800d0036092c04e8c1090331ec42f487c08ecb1d9440c8b071005293e04987d0948f46241a14a3f947e334c1028cf2947f082c1048cca947b1ffc2f588569473179c3f74961833e33640ce8ccb033e09ec0068015039e2f3c79f83a500fa0e741d18ca719de05846758ce900b6110c647854b0cf125560cf819d199a336c0e58ce692a3067c0ce917f19b1091e19a8246929f006c00a800d013a067c0ce8c13181a303c53382d11c4a01f418e8bb7039e1f0479087ac928717dc7ab49418aee3bd2442c3f9132920f616c883c90e70fe4462486d89ee3df445e476184861d8411e486ba38a1c42432c3f9123d00460088007013d217e1998ff090b7415c0c24855899a0dd472b8487095a10d214ac25f05a20a52421c4c9012a2f9a30ccd091a021864681482f864a09446f990628eaf0c94182874f0eaa1d5c34286970d8a05fc82d80c506811a3e86f868f068904d6205813508b920762378ad0902b0c9c165863f9f9a378c1f343e187c20f9432c874f0c7d20461838fd306812026182809320e2468a3dac3050f692006074868521651ff66f88dde8feb1a146fc8e0e8fd70c1416587e79f9e35723f0c32715391bde26280f90ded1a5608e8694842f084410b82fc80f301ec03c80228dd70754765404187fa1bac6da400f8102010400743dd852e2cd41ee47df84ae) (ReplayFast.packedGroup 6 0xac0e08d1f073234dc2308d2b1a8e06e428a8543037e084c6a041b9801e344c1b78b7707860f1464b8d410372307a0e0c02f19c607640e04213844e00bc6718ed9215233da0b1c213005f00bc0b1405d8aa640c2017c02f183e33dc0698d2a805f003c6898af30a5e33542a5806520660cd40178c9700720e0c39a82310ec60e7403e8d1f074a049c69b8cb300ba14fa1c1cc590706171c1ce8d1e8b8f32cc02a800f1a262bcc2978cd50a9600bc64b83810a7e15b61d28d368a7f0e1c33c438395e614bc66a802f192e0a9c684800f1a260e9467b8d3703be3d4215ac3c3078a350434f8c1e805f00bc29f8bd900ca00ec0b0807c805f00bc0b1c53f17b100be2b6806520660cd4579852f19aa00ec684819f001e344c15a8265004634ac38d8c59010233dc60f81df20a1003e00786d11a79003e1c18cd50a7e2f6469583a11a6e1cbc68f8565005e058c39086d51dee0dc46598c590b8e338c0cf800f19ee1dfc60f4163870633543978d1f02c633da1c1c02f070614fc5ec83a107dd1cbe29f839717b11b6673b8c1e8d3b188c6a346618b8e33522d0c1ef19ed14fe2d08cf687df187c69b42138b8e338a017ccf7032a0e843688d3d032a34dc0178cd504260d540d342138e8634f20d3c61f1a8d01666a582131a8d00be02c8c590da2325c019802f032b16845ec402f9a7a078c017869d0e460e5c3308d1e805f078c0178195034e307c0ff8d4107a61cc202cc6d11a7a016466a853f03c603245ec83971a3e34ac1b88ecd177901662af804b0da234f457980c917b21e2403280d10f72347c2bf80591a860fbc6da80c50db2307c397869f168635023c4c0c917b21b4469e8ce316921aa436d83971a3e0dc469547438f1234da38dc0cd19ed1b466958cf7074603545ec469b8e6a350a2e3ccf7014316845ec80a11a3e171c1cb8d128b8f34ac2e38c590b422f640508d1f03960e748288d3d183e159c71d45c78b422f640508d1f07be0e7469e40a18b422f640508d2a8b43035469540a18ae2072c3a18c59014234f429f8bbd0efe1c847858c1e8143072c3a18c590b8e307c01c8f0b0d361b2405085a08b8f072c82885a18746344a1b9c6211a11000e1e1858f0ac614f41ac83e506e647247938b6906d61b5c001803519aa1c6c64b83839efe351a1b9c3e50b1e1b2436686d50da21ca437783830b8e16841fe832b097a0dca3c4c6251a111e1e25384a51d1a422487d477f83c63d223bdd01d1ca620723a0c1270e81076e0ed8cce8eef0c14742476f819a3bf23b2c4bf064a138423c84fd1ffa1c443428765060a068a3b2c1471bc11d7e18286bb0d7a37c43428ddf029205f210bc053042d1d6e23f894282f713140bd46eb82e6425231fc0510dd515b601d856c826b13cc09a45dd862e3c72299c32f0f110e2618e83888357152c0d542f985da0be2297c0531e8d07de2d481f68a57014c57e452980a6290a290c05316150c8618c852a84f3014c13c42f985f21dda133c2670bb90c367d9822b9fb61c3a075c32501d5082623c8bbe83471fdc27e40158fa206840d18209062e46142ce8027061a0054115430d90de06840ce8225862e086c04691850b3a41aa104c209044a2032115c62722b908963f2824d0f7d08262978529033e068419a85c9047d03060cf81a1047e08f42df8806803717146a24015866e0cd429785290b92067c00a801b01821f94112822a831306246bd81d11b5506260e581e31b09027e52f8206801b0684313800d013e0ce40d1817305fa0c7c4a7409f84120c8404f85310f45027e10483210446027c0d0819d011a0254049828303121e42141c305064a13844058341018e37d2104c223101906263c3831f050500361118189013e14bc29480150036082405d85cd2356003400d809d061908261908223013e082440684bf060a465a190c1890a5214cc290852f10cd0bbe25f88088457312c62b822b18990a4e1858a7c813f003400d875b013e0bfa12ec3350575091e182825c845f120c8434223852618fa0c4c1890526189c00681a1002a068c111832f06323fd417e807d05dd088e00a801b017240b4123875b034206744a7831f044616c41174247833e0684123422f802a006c05c822f180e02541908802845f40b40cf87db012a303c60d822f0fc91d6e0d0819d0c7e0bfc18f821a8c7f06840ce83190436081a190c327060a0d0435d8df11bd61fc43cb81290fb9062614986270342068c0b98a5106420bf40c48e92864313c400d82e1229a3b92186c19f182242ac3e14293801a006c04e809f94b6027a141c5b1044508261fd8824821b1344760401f801a007c31f8321041211ec0868283061a11ec51e85210a6617e464a428385060c8431f820908f61dbc29085330bf2007c006810d034606743bd829885070c8431f820908f61dbc15e877f064e1e2a104c2830eb61d7c3b2833b033a0a4c1708327041220023b7c521001a007c299819d021a40f23b2c75b064218fc290800d003e14cc3b2475f8eb60c8431f8521001a007c299875f0ecb17ec0858dfb147a21223afc75b050621823adc283064218fc3bf82cb0ebe1d6c85284cd08060c9c2778305067e28e435d475b8c7e0c84141877f05961d7c18d875b0fa91d7e3bf8521001a007c29985fb02161ffc6fd80f1147a32823adc2e905ce0c843bf82cb0c7e)) (q (ReplayFast.packedGroup 6 0xc9c0e0838307be13a43d283671f6a1dd21b3c37110661dac7ee9177025a0d9a1efc371064e0c1c1af835d0d6e196435d873f0e9e0cfc31786171fc10e0e193835f06ba139432c8382870b0e141b88327060e0b2c89c833e870b0dc419383df0596210c8bb83850996213440d884b0b3a023481443df86e20f7c26590d106be0d7420e86bb0d6e13a441943df89960dc41658327060e1ed434587ee86e30a74278880f0bfa0f7c1b884e909ca20cc41c8477164e1daa1b8c80f053a217c278887106260dc21efc29d101e217c438829d09e217f421084e907be20ca210c313053a13c41b8c5fd06e1104e34290b687bf132c1ac835f1f46179c74f42b58bee37ea14ec1c10f490766243850c83830ad41ef8645101e210415a8413104e13b4268829d03023f5c018885d1fb20704182874f0f0e076426288528827104c27782b509a20a74285441389da21747ec84130e9d107616583e6882713240ec43ef8e020f2a1efc29d0a210d561af835d06a90e0e3a78fcc86e70c1c815436f899e142215ac2b510e213b41af835d09961adc32c873f0e9e0dbc702437190a60d7c1ae84c30d6e43921b7c61516210d567478184856b0ad443842b986be0d7424c86990d1a061c063817e856b0ae415a8f0910b90ad642984ed05690bfe1ac835f0bce130c74f8a8a853b1194240848d053a0ae43ba42b589860ad215cc4e706be0d6c305835508910a76240848705fe1bcc15c846509ce0a741aac6630ea23f6215cc84b098a0ae217fc4870902119437d82ff09220a74262884a85ff121c24082ff09d6139c41c42ff8df611941af835d053a212c7b082b988ca0d641af80f308450ad61ac835f06ba179c2108702853b0d7c1ad811d089508ce2798fc4844b0c547584223844602bc055891e844726f405688fe8433083c13c421788f222c2109cc9d17f9082e12f8794840f06a4249841c840b069c72982928407131c32941d986ba0d7c32c41c18d0a1af43418deb064e0f9c7d68fcd057a2714877892882f30c040788fcf02f1027e26990591c0a03a43a38cb91d5100de01b809e837f0c9c18391b3097a0cfc30e86231f4246620dcc4df09fd06a619583f90b8a39fa0d3c4bb0ca50686181919680f315542ca80e0801b003403c419f801a14b20cec00d0fa5065600687c68273003409c4189801a1e0a09dc00d02750416006810482cb00342fa4163801a17ca08ac00d0229038600685348047003401140c1842e06d204fc66b0a963d3a006ca3f001901660f08bea806707545f1401f8c0207540f08c5c802b0c048cb400d802a1ecc00687c1064e00543d9819d0c5a132c00f81890f7a1eb417f90e91996016435e820b0ed9005610380330666027c0ff801515a900ce01980c104461eca060c78501c2030400a40e18f0a0c14192819f06821aec6f88deb0fb21ebc22c87b680671f043c281a1033a058c3de84bf006605943d94033864a06243d68033018309243d78335018100ce183832509c206746658e0706823a1481c820323821d7c01980e10a910626183819d03fe00541a090550d79058e0b187c1034206740b2c225040d058e00f87b282ab11e4742414f8312335a0a5c4e1105d039625e83448143182c001407795161cfc6f58fe680b312f44084057880611ec22e403189023212017c1ad0f3100ae0378e608007000c67b400f80863afa001c1951a5600c46a08cf70006338c0508cd5007a00ac69e8567005e003c6898e7907be307c62c821918f100c60158d3d0006338c2b38cf7005e003c689853d0b16015c3918c590d9601840b28c1f010234ac79380011dc206a2001ccf7005e00ac69e800f1a262bcc03280030ac2159468f839b1a5634dc03b80311a820f0c2168cd50f7215740d34031805634f400185651a3e0e6c69b85631a8600ac69e861f00b1000e001802f001e344c0158d3d0a7a162c7a5872107761b5469583c31cf2350460f80310736347c1b88c591c761cc410c8cd48063003c689802f005634f4001853d0b1634ac73c8c1f0e461b2c67b8d370c3e351c0dc8cd51c76033462c4003805634f40078d13006200d401b8c1f192e33547bf869f1a8e35040018372805f03940178bd881cb00ac2d08d3c805f00ac69e80e5029635040178ce3005634f45798af5007a464467b8725042207b414e8d08805f00ac0178d3c829700ac69e800f1a2633dc0f781d703c607b45ec8ce319aa34240018c1f018a15a434d8c5880070d546a3802b1a7a2bcc57a81b10466350c0018d1f07360fba001cd2b005634f400780031a25044631a843081cb33540f18cf680ef00ac69e800f1a2600e401d803d183e325c66a841b040900be0eb8cf6805700bc671866100562f642b680e5192e3dbc03b40e59a5640dc2b98d4300562f641ce8d1f005e338c0078d1307ca36fc36b86cb056a3c9203bcd091efe1a72015c02f19c600ac0b18cd50aa633dc31f8e9d1a8500ae0178ce30cc21a9c365802b1a12003c6898f6f192e2d946a390a10db100ae0178ce300a2003c689802b03b2058c66a81bf0d4e1aa436582b90db6055403b8d370286053c0a58c97196603941cc81111a3e351c7598dbf0a8e138c1b78edb076a130420986fc837f00bc67181d9001e344c01581bf0d921b4c33781551a6e0e6478b8d1e837f058c66a802f19c60764028800f1a26) (ReplayFast.packedGroup 6 0x160475540e581ca06a20aac9c504a2465a0a5c0530531039646880e5146a052c0b9864d098e2be40aa853107e606e43888685203a08e44f44155940a27141288154884302fc29c8d4482ab12f418984df064e05521f9c313097a26044c983f9232e096449a40e581ca06a60d48a3287c711741f941a9919e42fc7cb89e681cb06a421883e31186401c072886b112d0f8e0d48431029612f4199817307c60fe429f84df08f20c5c27143e387c6108418b8562884314fc8038f9712f10f8e18a842103e6037413c821d07c6086a210c53f09ba401c072916d0e2246d434285df084242ca29fc99309be159229dc999200e286a27dcf9713d106a621884fb114210c425e81a889f713ec298c3f9144513ee26f84bd098e268418b84fb09fe14ec38841a98352230a27dc4bd09be13fc3888685203a27a2263c4df0acd06e625e81b88863234c21884c709be12fc29e84fb13d5131e1fc8a248863271c512820787f2081a0a5c4c70296233c5018927217e279c19287130d7637c475e8a20829714c40a584bd1252470c461814b125214c426f84310a7e1f12218c4bd086213fa29fc70f0e3237c4362876f20b514c62638a04829724ac263814b140e14c44d1830503e60c9419a8965229209647c34531940e0c94177414b8a6214fc25e814b136204a46f8870f01ca27ea0a5c3072386052c4dd453f8a62244c47e8e6d0d861ae4072891c8a6324ac50389c709c20c1441742838a620a0c06280d322e9131e263853f1466249c49e8a33133e42fc88a89e68a7f15244e144e39c663a5a263c53f09c6131a2b3d04f1ed6106480485df0b3a285423284751ee228aa271c4e311a6138449e8897209e3dac20c90090bbe167445d84651ee22322271c33109c607cc27084bf229211e457444e389c2138c2b2c4792011158e71985b68a8738cc388453f898e150c469853f1141150e2638543098e271c22c8a24898f137c263887c86ab0b3c1aa44c79f26131a2a5c5bf0e2d036e055832900ea093c06d4549924e11645104543897a1f1438787111be237ac6fc812922062c4472181170c0a15144d4453fa1861c3c07288c289c7268c27187c5059e43bc38744e3934625e425e87e90f89131e495890908f212f423044c1891e34e224cd16b0e8d092619383031f5a09246f244939f4a39443eb44319d0606fa1fac4ff0e321b148a243d58d761c3c39f833f070b1ec4311881886ab0c5412f8b0d06a903de88180f720b50d7e26586830e7e207c7de435d8c8a3f1a07bc10d0bd201547cb8e1920b21d1c06f80f70cce048c54386550cf50d56348874f1622440c30281170a890ae61bc9010821b043425f835f06ba137c80d8f370e2213fc1ea8431070a0fd41aa832d09260e243f9830b0571124e1af835d021a406c3a783f50d22380426f84bf0e2213fc82d83e908620e1426a83d50a7e3cdc23284990d1a1d6c3f691a701d20b4c55b43f588620e1426a83d50a7e043425f835f06ba1264346901b0e220fd4593875b0f1a469c074904b034e1e4a1fac38508620f5408684df097e0d7c1ae901b0e2213fc79b846509321a348d4879f07ea206c83e85d10fe60c2c3c3438588620f5429f810d09be12fc1af835d20361c4427f8f3708ca1abc3a384990d1a124c2608b2709c60c4c1c28a871c0a18c484880e9011a177c2ce919b1ce246a440d44c188620f5408684df097e0d7c1ae901b0e2213fc357874709321a343d48313070a2a1c702909101d2177c74d87928927043426f84bf06be0d7480d871109fe1abc3a386910e9e3cdc700905b16220fa442286151c0910c61ea853f021a137c25f835f06ba406c38884ff1e6e1a443a784c1164e131c700905b07d21f5c41943d58a86043425f835f06ba137c79b846509321a3480d8711092646a43ba840307aa0b640be80e921f61dac3b9876687ab150c08684bf06be0d7426f8f3720361c448d48775092613fc23286910e9e190c21883d50ed5150e08684df097e0d7c1ae84791e6d14fe08684bf06be0d7480d87110a7e0d14402453f821a137c25f835f06ba406c79b86bd0e9e0c1419391990c3a0cfa24cc10d097e0d7c1ae84df093114f616780dc870b0d7c1ae8384821b0434434453588123ec2296c16321e1145630a862e832713cc09d819288631d7426f86410c0a10c433644e388da218a249c4790925131e239879c898311b4260435586be0d747cf8354898311cc4254355865a0d52249c4730ee111863f484fc87eb0fd441c445d8cca1d4c7d6444b8b62388a218c13d02621d721f8c4dd07e110b619c81890315108e25e89551c851086074872687bf191454043d587d2416a1c2d0b309963c7a1c1c4d10c8a14321bdcdf90d0a42cc3458e0480af13bc02b43718bee38721aac355088a2c421b3cf6108450d66192908e856b03a415a42ff8d76451214ec031187a1442086c10d053907061bd9018821b0bfc086837105fe07041ac8a6110590d6604a84c9109a3ed43c042ff86e211942408487091a0c9c17f884b06b21dd21adc5eb0ded0d661ac835f098a03cc35590c485ff0d7c1ad836683830dc41af835b038211942408487064e0bfc42583678c163f3427286fe85ff0dc423282fe813f0dd404f85df1ee246e42ce83d51d1907061b384cd1d820e141b881c10f3e132c1c143859e120d9e265838506e2))))) (q (q (q (ReplayFast.packedGroup 6 0xd261a48e531611199626a875a8cc70fe44fe465d8cba1994487465d815a02bc47c4653874e00fc1d745f3893a319a2d3c10721f912662c08575075d069e0d3809709320dc4257c3bb0806103c04b826903fe13dc32890f106ea3454257847d21f60a3c66b4499834e025c27b864f0e12194a128c25104b224fa1fac4f71df5069e0d383f909ee169a0d3c4bf09ee193c0d38a81143a11cc58187111bf22a2c51441a7860a12fc0d387111aa6283a1f8c4d703290ece1fa911884670c9c0d14097812e08cc1f883b313fa12fc1a287110d0a0a4c8d380e921fa1a3c486449581d243f21d9c3f1080608cc04b817309e612541fc84bf068a1c443428df90526469c80e80e921fa22bc39983811c3227dc31384d5096e0ecc37380a92255125604b89fc87eb1a1438887d687e308cc04b84f707e212fc1a287110d0a37e488c865d1c3246ac50043f193f212e488c86850e2217cc27e85eb092a1bda119c097139e0fe426e84bf09fe1c3c3888df11cba1a1424c83f513ae189c26a866308fa100c4e7817309e612dc1d9912b027a02a41f882328933025c24c89d08cc7437c4804499812e273c1fc849913ae12fc26e84ff0e1e1c4434286e1079246b44e643f5889e42dc4e643c9897e137404a83b521760f243634097812e0fd4331866b0d0a1af48a2466b9bc203a487e86168cc712fc1fd83f90586198c33586850d7a427c16d8e49143919ae27b9119141a46ac50f466984a2211a1fac09705070fe44ef4097a02a0fd425f8283060a24141a287110e321a14362907b1bc2240c07490fd120e357443c8485156e0af404b88dc87eb12fc26f83f489333e8c239849887e30e041f8444fa1e2113c87e4667897e0a0a332c0ab135d198e7218e2b0e8e034c836466189be45f22d6c31f093a102431c85ad1ca9197614991a701f227ca32cc17521d51806300809900451956192909e827f02ac05689b8826f04fc09b80228ca7185c3288d2c8c9b0b2412683428c7f12747ad462d84be0aea2d4c5af0b520382300c60100450eb68918f43075910962f384248c2f0fe41fd8a0e8c2b11cc4e046018e6e022a0d3c1a7068a283a2fac6050fc10fae09883ea8be711cc4fc45ad8b5a17fa2e9c47908e623022e0c2ed215a1cda2dbc3f907f627c22b1c47312210f8e1f188c48a773eb4462405980b2355a13bc27701ad131e06b80e50c8a28c407280d70856131c4d08f2b0b75131e06b80e50c8a28c413bd1b11f26234441a89e884bb0ca405584732069096e7c8870e82ab071c12e40d7940a035c49483250ac637c435d830512520c9429d834081af28142e0815501ca288c19384e904b6131c4d0809321d21aec3608fb51bd619d4468864301ae01d44b1425b944613a40b98627063e38742ef83050b6e17dc4f482c3228a388435e85390d620ce40f982fd04b63ed413b80f111a116de515853b0b6e0b2c78890c48b8f0dd424383a88b8305545028a15012a41ec26486831be20c9c42685630b6f3ed4468453185b63922260c0ad148d112e46484c0853711cc4cc41559462039450285b70a620c7c25f830509be055427f87110d0a41ec8c98a15011a112a091c123000b0a6c00245b793420bbe19382ee8b4f193c696410d8b5a169c07040e5821a03942b344c7898e26822b3c96304aa2682072c567236203922d0c30704e240aa27dc5c30b8213ea2b3c10d0a77159c50244c784ae281217fd0df1be20bfa0dcc30b02fd043651a853b021a0cc407281b91c4e131c82789a087e7147478641b98a76043441d80e4802300446d4410d821a02f405f81b90a7231d2086c0e5021a0fcc2788595891a3f5a2c5c0a30843108461043f387e604347da80e487e727141f989288a770434072853b0b160c1c2658fb5064e202440883410b3a1aec35e8df10d0a37e422e91931c3207cc0468f591c46242417091488b170394086853b1f6a244c4fd90df0d221a146fc8c45150e3ef470c8981011a16747ac89d285f7122417d45698a7e271229dc649017e14e46d644fb8a2e3b9a086c10d1df628c48a38531097a03942b48a2309ba0d14803871106261a146fc862f0c62124c7218a872166177c2ce853b12f2023407482d507b9138e27184fa8ad316e46938a150b3e26822a4d04f1ed640242ef859d08ca3dc20dcc1b911fa02bc48e44c78bd227a2188c31109be124a209d0c7216d080e10184130e21108604a80931315052e270866902510436323842081cb28d4468814b021a03942a48f69098d15261dd87c9064e107435d86bd1bd637e47de8e051326150427486431fc217042e18ee70ba6145a263c2571599052e086814b01c9117622e88f282970c9c26588090a92262a086c0e5021a052c2b3830709960c9c0f9834110221aec35e859d0d0a464c0468f590ad2131a0a5c1730ace0c9c265915f060e0d0470386bd0bbe1a1485980e913d20c6c11c825f029515b63148e728ad30cd48a4456784b2258a2b1ca231d7a24a22a4c4cb109d145e3948516821b03944e28539017e043229fcfad144504361288cf481f7043407d4005821a001228bc10d0e0913ee086851689c7043432e40e591a20394502445da1be264a072c0e508ba24a41aa84fa898f3e5c484445d89e217f48688a2a88630cc418b81f31dc638a21f9c1290d22104c50a41b9815602b44dd41a9874e) (q (ReplayFast.packedGroup 6 0x1b2c25f900f12da097c1678fcd161a0b644b8820b02f91c0e40e89c48d971c3c3888deb0d0a403c4b5896d0d963572280c09708f21bfc28087110d0a403c4b7470183ea006c4d944bb915612ec4ed45258a4a444a0fac70103ea1ae619984f705a608b20fac1f5202a277c4f48fad0eaa1ae440e88aa8e0307d400d89d48dfb401c4e746e9889209da361c1cd1cb642722e2d009110916ee50e90d1145116d636188bc8a2b402444c4365a01226420fac1f506c90f862e289fc804312fc200846707c20082224c4bf06450f861f0844888a312fc37b440788ce40221eecdf90d0a0c4c54390b30c620234074859d07b90d9610388c508f2137c25f84fd0b761c3c4ca8deb02a7426c13b401b8036054c4d5401b867613dc3278153017e006c4ef432388da14520a9c153064607d42b283bf080e0d94450432383ea0c8a203c47908da2282191c3230dfa1ba44504323867613dc20384510645101e19d84f70c9e0c8c313831d0c761694203912a864712fc37481bf11490926591889682a7054c0fac33704be0b445494153867613dc0a9864f0e1207d42b283bf119212fc8d2860b11a107d60a9833b09ee193c54086e9049222620a9c4bf037e054a045c1f50115054e182832311ae28a42e28152849309244624153897e137c73e8e210b6a054c86746ff87f226f237ec46d06cb136c1b2445189ae16c422846fb807231e237bd1a9226e1c3a379c4bf0eed1bae8328f908dcf049c89f46b5866a3e4234ac59d20cd05366488c8b029a2f12303c71d0561093650489c9049a259a2fbc4d50dcd16ae19387ea84cb0cb4305869481ff099407f8fd08a9f43641f34533859e097c2a7858d206215d429945358bee43c20fdc1fb1c7d114618e8e98824717c429a40ef81de048a1f8c5ab07e10bae77682ba84c70bac17982630ec107060b4845102e1040e01181050381038e6f586b51622181c07140fd81fa040c011419b880211a41ad41998332066c35a466f8cde227c0568876889b1394305844d1c9e3e92212c401084906b60d680228c9b0c4c3fa453ba0ea3f82007c00f11a90a6612f8298801f003c4a6853b116e0c9c44c88bd22ce094c445453b8dd6228c45b888b0c9a1aec6f5853a8dd7003c20f88bd116e0c7c19381f30c4e210c16186b111551b9e18f863d220242e236cc6b105ad180e45980f9114d147e28f82c50c05003e46a88bd0db2003c46b841911310f8e05688c4801f22f446b90b7012a1a0c8358df10b3a1b9c43f8739001e0f8a373c93d0252228a07dc0df01f51b6e15e837287c70f8c45146d9917a22dc193908104b2222a1e2c11700ad0efe25d83bf0dd227d21dfc4bb09be2c5c7c989da86cf0f141df8366848b1a0c34386f504890d36172834c8087010c3b146d7859e3cd20acc07502b1112e27b844a8dab07e435846d3863607cc42c86ea8da3108c4da44f985b229f225dc3fb0976162a105c0e90bee082a25dc4df08de12ec27c870f1bd61c4434286d08b1715942c546d194fa1b2e16c8fcc8b17131c13b858a8a2b182c8d2435f8d760d7c87441bf860e0c9c26f91b3037e0f5435e8deb1bf214548cc45658aca1b0445e45658d82137c04b85648d8f125c4c645658aca263207bce190e7e37c407b46c18c2e1b02361cb231131167e47a859f125d1b0604b80a300391ac619a8eb08cb3196401146af88f211cc44a45cb8b8a247a2d6c88901f2220a0e0c4d503810b0620185ac82f30b040bc40c18ab2030200fc01f0b950896197822484ef025c13b46ab80c2429a1f0c4e907c11aa6192885a8043119c01043bd82860ef20cfc31b033d1a76191832511fd161e18e81650c71107e013858721ed102620f850686ff2cf46ea41d383d2358205bc03f06fd00ee204803b00f9025e04b81d31f8e02da34dc1ef03aa3612336c1ef03c2359a335c66d149502de0e98097062e1a6c89e869d00c202dc33590a31fd6448234ec09703a644f41118c5a8d371a6c05e81d322951a6e0e9869c8cd73a54761821a84e7317c63981d118c109be137827283a7025c0e981f309ee19ac7c991530c8d19ae04b81d31f26405433584f70c8e189c354911b1d7e1a6a007c1f3062e003a354c51310522ee2335c0272092161e2ce9060815f02bc470441fa10609ea1a3c403083d074e04b81d3017a13cc1998b271e02411a0e9c0970b0e19ac0e983f9068d1a9e24d8ece868f088c78189bc83a70c5c7498bb919da00e43548cdd03a633fc1a386a68d5301947ef807c8d4f2b840e581d7199e34942a98219036d19ae14380970b0e12fc18b843f18a23a4c5dc8ced1fbe19ac8538d2300ca019c1d28cdd1a2e349440b8b488cd711e43354435875e0ea42a88e9c819331dc6c480c9180100ee01f803b0869102603180671f89099e20482668d470fe41fd89d884cf1834133400f9c96003c10e469da27a025a2adc03f0ab51a6e0f983171f96392a257c4af11fd1a6628c8f2c8caf1a446f886851bf21c3c32b468b9f2a087a33dc075179519e625e84bb117d19d6057891a8cdf02ac057887a8cdb1a8c52c466b9102052c43a46638ada16a2257c207123d0a3e1fd89b6834f44141478e62812f46bc04b81a70e1212bc33541a7a35e069c3358a810cc619bc69c84850cd919be23989fe8cdb1404388868513fe282c58488b68cd746bc0d385b71a59) (ReplayFast.packedGroup 6 0x97c16880fd07d643d40e0405581ce015438980b5067612fc027831d0c4e008c27b864f04be0b4419a80fd052a438c2f8818b038e2bdc3be418b8046097c16883350bea0aca05ac0e700aa008c0d380e700aa12fc027802309be13f438787110df21a1459180b51fde244205ac02301ce137c19a82d104be0c7427b8fef0c9e243431d84d70b4a161c0e382b1082a045c7fd891280ab199c02a81bd0045015623984bf0046050c19686f700a9024612f82d10d69015627084bf09fa1c44342830f206a3ff402a82df0121013e07380b5031623c4073804e8317062c05a84bf037e0c4c27080231fde124c4bf418b816a008c7f78985064a3b1c27084bf0c2a068c071c2c9127102d625f818b037e008c7f7818b01c6039c05a418b81c6062c07380231fde245c0e9825311cd074e26f83270de5038e0c5802301c63fbc25f830f09c213f438886851bf218c440f83f481c712fc0c580231fde038c0e98a0081c7138427e87110d0a468c187870f1be209a40118143064a320c7ff8ddf040201546f58fcd01c5074e0118fef09c213f438886850e1e37ac6f8814310260cb4881905b1f9a08aa0decfef13fd062e0c580e7124a062c25f80e7004611cc7f781bf1221062e25f81bd03160c3c2708493037e27fa0dec473145d06ee3478994809f23dc189804f0925069e7f78562832337e47f283dc83173fbc01141698bbe4092084c095012623b207ec25f1fd203f4080c1770da9039e19c802304be04ac0f882d11fd230ec0e3900b0ba2403425280b301fa05a4073842d007a3b4c14b402384d20dcc01184f7020214f4732841f04710406011809704d20dcc27b86571cca08e457b802309ee1944080837111922b92080c65106e2123a06fc335038a18b205ac8eb06222442028c68f1439013e26e88ee8047008c02783bf0cf2162c0c591a8809f008c2b28f9304b901362b282490e0100de28c851b07e100d628185c8804706f42078269016a1c24011846508da039420190f106ea43f468a81a70516335c685803703be33e2011c0b5004634e2012cea722c1008e02783bb037a02d423e870901ca0dd468a8cf904d20dcc7ce9173004a2bdc57c840f044e13dc27a80351932040421784271a920ee42a3802306d601340e286c919ca173c0e181bb0ad606446a24035806a0db436485cf00a221cc1864051823a32d40e98d0b05563cfc153800317b63394028856e804b103c1348025001604241b68cb519321b3c06f811d0cb502d627b81bd1f2602d20c8cf291c6e06d40a780c50321074e0e981eb03da2f6c1d28d3e83a70a1c69641bd89ee3e4c32785350b4e34b20cec257126d06460c8866d180906466d581d317f9063e01e918a828f42c434d911d1b55033e65f84471b890316032807c816b41e4325404f8ba61714224843f04d20dcc19c8173018a02cc05a8cf90896103c027818f196a067413084a5093634540c48109193210ec0678d0b028e21cc69640cf95f209a414286d9051208c466b8ce5039600da027c5c5089210fc2e9826906e60314225840f19f2097457c80b309b605cc11c819107760dd468a81bd0272042464c804f1a160a1414082a71a92335c67281cb0851013e0278cd71e5e00f461080cf17b506f657c80b5081e02cc1138d3b027208d411880251a8a33941b6856b0d92173c0e181bd00be10244a08d2083230efc33c886d09fe062e38886850b69031623a85c5089210fc1348373067205cc57c8c5b19f2112c0c58239078e0b940c880a3018a30821e3c23d04860abc1538f290f9d06461ba817315f208e419c8191093612940c586b103f204e4084843b078e1a9a23ac5d308ea11222e2c4f70c9e0b3c27b85c50c9d195e167826901ba0dca2e9c2cf0b8b09a41b98315221111267c984488b4f137c2e243c7878e43e229ac6af200e174a224d01501ad0dce0a5844906e511d621f825d89ee193c23a414b80360dcc0a5892901ca12fc263825d0e1228aa23ac7090895052e0a583bb0d810e1638891c682971c141b9814b097e025c1c2445181f606121c2c4e120c61a4434286c68297006c1b98705029611442d38097070a0ca42708223030e1a4432b8685201e269a228c70502960dcc33284bf08a245c20a5c70506e6006c0a584f7017a191c0558c5a8297159429a84bf22e2052c439847507091c1600d80970e091c4e23989228e0b23d4381c4df10ca4012380c3bf1175195e18986568d97041c842461588e62672280c3bf11691146239838588b228721b9c0ef135508ae02a8090841708ac8d440ef84163de4077421181f6061a0bec46d01c903be00d820b01de084427084bd02861f8c4d98325060e0f542498df11bbe061c07d86850d1a1af43888749070a0dca07dc05501f605f2108c4bd037e23e2077c20b1ef20842048c30f234602440be802d01dd084600d821111fe26cc4e2832508a108464e5820b0cca1854108425b85a204c430782b70b0a117a108c9b306c20b2449f420b9356006c10588a311fe138423c832f04be0b3c25f825b09f9082e00d89b311fe1d9445141f58422083c1ec401b803607d410589ab219a26ca105c1f513561c040fa820b077e228a105c8a30a02082c381871104ee0c54365837104be0b3c58689ca8d971c44342870f1bd63f3416c8d5d1381082e28083150e061c3c3888deb0d0a))) (q (ReplayFast.packedGroup 6 0x13dc102808f0c9e02d48d6801b03e60c7c0a1833509aa18e472a85ef021a071c89980150256185c6618d8300b6065c0024015802a2432021c6050b7e010a026c04d097e006c26f84fd0e221c6434286c5061640740dc91a722320234077820705e209c4622859d07ce2254725860281df013425f84df09fa1c44342911906160634096832701de064415f895e825b013425f84df09fa1c4434291191bf23864500404d89be013413b8021097e13f43888685203a44648048894809b137c026812d0ef6069c8048895037b006c0d6c1f322a504b6026801b09ee02d48d58319016a07cc8a8404d897e137c27e87110d0a01343b481ac808704b40e38335016a1b9c18f81f3083e15b40868221008608720d6c4bf09be13f43888685035a0136081802104ee01320d6c1ad031a040c04b84f7091e041469141ad834e06b20a9c023115500560de801501f30964472401b89be08240a9801b1146008613b80b48037054c451818d02a6228c07c820d09b6054c00d80b5235a008419386ff097e09244e54021841a03e40a98021235a1b4400d40218042223c177889c841b12fc26f815301f2006c14784ff0e221a1411a823282a7054c26f820981f22c5c00d4207a23223320a9c20702a623120d6c20513e5054e37480b481f312bc0a9832d01f209dc05a88a3041226f20a9c26102521a5c3aa81ad040e02ac106815304a602f429f847d18a5098609486970eaa0ca47e6415382a602d20d6c20722e206b4129c479118906b605a825304ed040618d82d1020203f412f8f351fd206b212ed07b13b9094e23691708493064427f4235a0f626da119c30b135908ae12b8898841b12e450e40978aca025c05a420b809e277c803897a840302d444d9007118d07c60f983171c9643dc331418380aa23320acc11d13be251c0c1869302b107ae33a88fa83a7018c0a041c1861641fa0dec3fb123106ee0cd88ca834f1004236835a8347172c47f41a1943a3edc4ef419186161c447408718831b46c405a418b87c226ca0b4c2d1033d03f616880fc82971594280412d866a3ab2090c3150a65041e2618424820b21b4007405183fe0142045c0990115040e0a183be81f312fc105406d89160dd48d381b901d2023407c8e9b0aaa01b207fc0ff09c212fc44284ff0e1e1c446f8868508ba12548d340ff897e013c47488ef11e60c2c1a280ff21f902d625f802100a206ec47a405180a202d425f84e10c2e13fc388868516461b1a07cc48b1d3643ec20285fa80a302d425f805109c2013c19686f70126401c807900513be288c344868721e21ab435985df01f20a1a07fc7cb0e2102d6010870280a301444cd805100aa013c4bd40a784aa332a028c021014e02d425f8050816b401c48d40a788e6013c05a84bf004203fc05384e109fa01543888df91c3228ba07fc4bf1216138418784fd0e2237e44f78fa513c502d621580b481f30b140d28255041903be26f823281c70b8489a40b5816a260c80389fc816b199c25f8021009e219448584df09fe1c4438c86850d8a37848c980f911e902ce23989e2814f0154491406da0e6398a010c0ef00da008459380a3098e1082010c02101de035c279812d1d8a01b405380b307f20fec2db82ef130d02ce25f860509be13fc33087110d0a401405a40a7804203bc07f80d680db01b419980ef164e131c72f80e480db0084077804f01ae0634053810308fe100c279812d08b601b405d90f1077202047338e70814f11fc20184f3025a116c19c80a700da02cc071410388fe100c279812d08b63b142c081730c4e1cb41db852c81ff13cc0968ec508fe100c22d81730c4e1354229912b01fe01b40448102800b001409040f986120c9c0d0826b0bb503be35c843f004213dc095900d0c9e32d42458d3908861114690800301cf160477a40e3820a43ea048ccc11b9e110c6e3402181c62c9c010809109be12fc19382ef13220fe48ce82591265038e01084df01c6286c236836481c7401c4cd409192fe401c4fc402181c6137c1d984df00360ce407c80ef02560244302802101ce0392010c4df009e119c8de90090e1e25d437c802081f3013c59386fd12e503be02780d7080e25ca073c4c706320d3a071c4b901c60c9c26f84b9009e0bbc4ba83f9233a096449840e381f20b0c3da409185a6136202ad1190d0a0e12027c4bf04d2013c0a5832301dd013e011804f0d960b440718055097e0244073892f083224640c88711235224a2071c05501c612fc04880e7037e23da071c0910046039c7f789148123013c1348023038202441c482d101c60c14270840f028612fc08384fd08ca06f48d48a34820f0c1438887190d0a1b140d38f13059225a2071c4bf060a0c9427082690046041c207814301c613f423290250bbe062c317816903461cfa0c5d1a91345038e25f83050e1e1c4438c8df10d0a1b146ef818b01c63c4a0c5c32509c2061c1ea40558046013c7f7805481230704011804f1fde13841c484bf012213fc27e818b08ca027c2db41c180461b2c02741bd82d2069e25e832509c20d7c0d1c1870ff905a601181070d0a1a3435e87491e26206415e8168830f37c40c3819901f5062e8d48a06816b261485b897c80ab46bc384404f81ce015447a8055016a013c236829a816b138425f84fd01231c3c0488022809f013c011831d0c4e) (q (ReplayFast.packedGroup 6 0x13340ec4193a21e445a085c5190a4500d6735803480db167c48c402985ce0cc41a580270b3a065c17b817505ce02a419881a7083e43dc10e809b0d564284014876300d6042c0d790a1011a3a74013859d09460b9c31e81730a0e01b2085d0f70136009c2ce82f705ce08740ba84b1044e449c7a181b70216064c3e6853703720ef42d641b9953e2aac0ee8a3a834f39148cf9048832729040c9800700510686824802905ee0b9c013859d043a41720cbc2e706623cea0c9ca4122461c7c52b8a4503ae2922081c2f500a60a42028c0510206242c0c989ef021a217c4ea41938626065c4f481031216014408689d5237e045c0c9844d13c5064e028810301de242a086c10d1156064c0cbc103202a242a086c05102063ed44854103820604320c9c81513d10646182902e800b001484c418d800a0932007c005001d0626002872a808300140204183800a24b20bec0051411058e00288d482b300144d24153800a259a09dc00507f904d60028a26825b00144e44129800a285a082c0051459040e00289ed025a22ac082810309121442082c9e3020a04ec4d54105826a27a4082812d115604a43488685160a25ec18b834e8277278c09a89e9020a13141968fc712f6125c09d8682826b00144f6812d115613bc24181350a1a0e0c26789ef13b6025420989ab1f8e028c2dc86f1183104b619689df1d7a1a44342815301e6278c0ac812d000a27b43228f9882b327a4238815882a700144f690b3217627bc4ed8645150225ec0a5c30f087104ee6f88ebd13bd04d600289ed0c8a04b600289ef13da13bc09589e321a23e8c455873f090609d424e8ff682570cb4276837b0e9e1a4458881850c0a0f12082c00513da191471889ee8207103c0a18105121604ac2638103000a139c4f687f90c8a27bc18984cb065a182c7e68bbb0e9e1d54342869708a104ae0028105121627b424484cd081e050c3fc84ef080604ac4ea864513de0c4c26584ed065a193413a86910d0608440c2412b820a242c19d8102820b00147da89ec8207275408182c9128d040e4ea810304b2251a081c00509da275419289ed06861aec6f88deb030a3f847ec81170c0a27a402b810311560cb43f589e28207278c3248103020a27a2086c9d509da251c16482590982277a082c00513da13447fb4103865a3f344ea80ff898a1d5a077c4f10bf903b60378063075503ae246816e81ab03540f181e91495035652c81e11689032635e841c816b13e475e40b3890213bc7eb40a581e61314235840109ce09141b3817a812f0be4121408f8c5218ac070406d91ca447c4b4405b800a42fa02ac38706c6000a028c00513d9006e00d80ea809f013c1bf8b3d1b7618746ed404f8bbe1c2c59e8dd70c4636f2026c0c9019a03545e040438086257c2f489448087179c2f58948805f00bc6c686231b4100be310861f1b15008e002863280430014845401b8d7637c483b401583e60c6c369802f04350016002804f0046006c7f784f71cca05a2002c0050086008402884df002a12ec2a4897a802b00841018051009a010c207800504ee01b402a80151151015613b846f00d901460c6804d804212f400281bf13a9008600289ef009a001401084791155008601084df000a40244bd402180420c6426f804d097e006c13b80510b6211b43058e2309fa2a74046883c80a312fc0028103235222a438880950d0a029437b404d831a00860028051004212ec026897b04ee46b423788ac809b0bbc4ea4021800a27bc01084db016a12fc00291ad0d4613fc026871080a3001402884df201212ec4bd91ad13dd0146002802115a21c444f7804d8d0a02d400291ad13aa41ec4ed4043800a02cc02184df000a013403680b5201225dc1a48890809b010c26f800513c60d240a98043097a137c27e87110d0a2a1c18982f1216637e4702800513c6105c80d83c10b22178c2a0805105061fe44ea81a10b4629342e185168087001405980050036010c08189ef035a00141054043808600144554043831a02d40028283008606f44f74043897e137c27e87110d0a1c3c6f580050036013412e83612332293415e8042809b1c4437086850e1e00144e889cd0792273a00ac465013e11bc4654005809a001400a805b08f20154236827701ca023c2278200811f060c88a889480b7025c0be404d802a013400d8331000a11b413b853508f2137c13b8f2b0806016c26b84bf0c4e119400d808f02e613cc25b8873076e0ee427f87110d0a469c0748347086e0df40b18193031204ec09a85811f89023e26f827700b621cc80280fe80b7040c04b8105200a225a026c015097e137c002804d064e25442368277097e08ac439919c809b11b406b901508da09dc8b7814b042e401c07f4015800a11b40104005800a0054026805a80db006c13b83170a862b4202dc4bf00b612fc00d833509be13f438787111bd61a1480e81b9011a024c04a889b117e09dc0f88707038e152a02dc4df08c101360c68015800a137c00a84bf09fa1c44342901d009a0c9c1b08191057e2232026c4bf09be13f43888685203a37e40028e431171005601087690042108c0268005040a008456887110d0a12fc03689f6800b137c00284bf09fa1c44342901d040a137c28a801b035a22f2002c01b009a02d441d84bf00422b4438886850372469c076802d0e1e) (ReplayFast.packedGroup 6 0x160028dac80df0a6416b4013802601bc0a241b9a3120f9a0b3c1d50b66165a077c0ef116e0c1411688d1037205f20afc4431a4503be11688d102ce008432288d702be03bc465415f80420c4c718844d02be21fa077c021037603bc43f41bb845a23440c082212169059e0108511004208b446884870376059a116c0210166003a10dc33103e60c5c28983ed0052446c711821b04f23f22115c00f150208ac57b8af910fe235c3bc80f704720142115c0bd0cde316a110c3e310fd08761708eea83fb33bc2208cea819f44e41a0402d859600b2048c1fd019a02440678445088232ea0fec1fd043a11142238c7e843b2a0c621420b84da328a0fecc81190e110c62340f981f224520f0c9fd015a24520e5c259037f256405688e4835b000c30c861d0c3634ba0d2c48d0041068e05e8bb8833b07e40f9809c832b1d2c694418384a2060a0c9c19312de095449f41938496093c49b41899f6a00820c3c18704b209544c14187833a252a05dc9ff04b22572034c0bd017601a48df400187ca00020b3c7a100a1057e08b91be821b1a446f88faf0d761b6a041c1fd01060f6a050c2d300e700840b3829d00e6021e086800280e700847da8167031201ca006c17702ea0032039c193054a0b44154818700e600840af816702c23d0c0f08d4f001a1cf405080bd010e08fa0c9c167030e0e9a050cf5511be028462641878042057c0b3839d03c2164c06b805504223bba050c27b015501ce0508073030e035a050c07301ae02843028bbb015a27f20c4c397073a06a20c3c2bd14c901ce0108167057a02cc039818713ea27f406cc095015a0fdc06c86710ce637c434280b4830f13bc1f386bb03c209d20c1c153129505fe15e817d89ca182c0db41079afe364c0e58d64815f041c057401788d2005a0b5c483037d0106020819482070ba408140fb862603ea0b1c4cb0c99001e00382b882a3131c06b8ff301c9041e0a88cc5088e375a02ac0550bd902be65e8dc9088a3732055c0ab015e236a055c0ab015a24ea00bc017020e179c26182d90dea1d1209bc2670c1a175c80083b9026d0566760802080e3161403884ef1cc101360268ce682a7096412789b28283018c39d8140820b05ac08241358346047429c405b87860322020c4d100b5000609d80410dda000411d412d89a6132c18986851bf219340bf8fbd095a1a5208dc095226104663228020821b182c06b407f8ed20e24086405789da0cb46f88deb220619047ec81170c0a015c06b402d860e0c9c19f86bb1bd638042768df11b6e1aa435e8df90d0a45dc85984cb1f7a38148948a870a821784016854f030e046c08c807f0c12163c2714129812a024c4c44105828a003a07ac1e1004103c618a86d68047082c028402180b601440108183004605f417f8134804700840c18221025a00840c1805b00a2008c87781890d06054c18c911905260b14082812909aa03c40d6815881e307fc12a81a51fda3562010c337004608b4010402380420b3c169805102c6054c011818900ea03d408280f10326093c12a812d02b208740f986350bed064e5e78193191d03d602d805101ea016c028822b02c611dc0ad91430cfd08ae02d8051058a08cc195864f00b60144185819b1c92446426382dd0d062c9c197822a8467193c02d8051058a04b4198830b0336392488c84c705ba0b6c3418b2704570b4c37581828443116409a421d8c8a0c6470e80c9043a167402d805109920a4c04a86890dc60f3409a421d80b601440a1863d09aa03c408787ab0209085e1d1804e842314748e6420d8a4a3b4a105c5e9041507ee11e81fb0481079e0f38ccc83ab14ac33e81d50a51082e2f58a2e841303c407989e4840f3e5c028405980a223940d288f48067016485e81cb006508167c980508407079c6244201866a0baa0a4cc2b1812052460541f181e2014202cc0591af507a62d7837718f902c634e8305067a1aec35e8df10d0a431449189c1016228720f0c49d1ea505462208443198d05368688a0a828b05340f0814502a232ba0f0cbd502922f220eec39500de40420ecc49f1e0d071e24f8e90837f18fc7fb41bd899e44347eb40c9819227d41978de7025303244fa81bd001e04a40e38117237e246408e8a1509de0cbc0df8a1909a219140928ff30aaa076423d83210bfe0d7416085d50bb2118c7b282ba83b304a406489f5038e045c0de800f237e246408e8a15037e28642778382837f06fc02841c780a203244fa812903b219140e341d980a206f4007812903b2246419680f10616440c34886851aba284c7cc8a15058e439a0ecc051025203244fa885f038f28640dfc1bd1f2e003a064c0c9143204a40e384ef037a003c1658327083a1f9c35d8a131bd611ec0df891903b23f8424889510f6a0ad402841d98252181409e80568193071c0de800f02524344509837b0191071e0e38a14837f06f40078815083a1fec50a41bd837e04a40de80511f6a3fd448c8355143106fe0df8a1513ea071e18284e50c16071a0dfc12913ea06fc0de8051060a13b4417813105a226dc7ae8605038f254c16481b6837b09a409481bd13ea3fd450c8fb51232014441180f78eb203da0dec051025206f40dfcfb5123106f60de82c306020c9419e86bb1be23af450741bd84b2254a0dcc2c9111506de193853a834f144461e850a832f)))) (q (q (ReplayFast.packedGroup 6 0x5c14891b1000e028412a8035017a3a4c8cf832f1fbe0b8c303800701420d4c02d80351f260464027820d04aa02f4157802b0aea1b0c0558c388057001c050835300b6013c01a8f9302320834308802b032600bc110404f800e02841a980351f26046411a81c90af2013a036c023032900d602d8331002e001c050834b1c5203741a98255007a046403686fb01c6087439e857f1c6e38e401a85fb042d01b602d8017000e028471480dd06a6129c08c82710516399c1f9810b0c22085a00bc05b000e02841a984c70232027400b825500923a4c05480bd1c5242d42dc810900da30da04ed1b10145005e003807b052a027400b800701420d4c08c8f930b7a30bc77790310469005e02d800701420d4c2638119236203fc0948313002e11340748117045d027602d800701420d4c1088119065e3f7c7c986e7062e16f40898e5b0092333c0f58050800f001c02d82d302de0ebc1c886770469013e292804e8057147475b400780b600ac04e832f05a61b9c0b88fdf1f260c5c00380a317e5001e11d8007022502762ba805b04221632015c57700b60274015816e813b016c0ee83950416027410a81c70aee3c8c15282d500b604148b48e608263008c3a6405b80b60b4c0ea813102dd0a062508280820b0414050816c8307060c121c239030d05f6677862519e100b60be88c3106e27ec512802d123905f6121817d10f603dc46342439162436c487417d8596436c0be8307124106166548243088a0e741cb81a90005047e176834c81ff024c04a898e81f70e9414740f789960c4c273860b065a1d647188fd917761d3c3aa868505be1a5c07d8184819f03fc7ec40cd864e0c1406740a5823e000a040c4cb09922842024c27d01ee033400780c90182132404a80491446051c08c884d0101012606484c904fa03dc066800f056a247c052832d1592287476a869100a21a14384907b0232012215ac27d01ee0334007829b102a0202146c0c1006109f61fb80c8819b03dc0d2820b010203040ac80c9123e0c1483d86830d0a37c435e905b019a463a105c11904a503de06483f7051a09f4007820b107e28a448f841301ee26f47f7805084fb0a3406483f71452247c1898a7d0d0637c413e857d01c909f606483f714520a3448f812b04f90a360c4800f04aa09d413ec0c907ee16ea105c08120f61a1435e815701920fdc4ac415f82be345a08fc11f194d07ae1058c9e827f04fc0f5409d9c1239d416a809c83572da472681aa828f09b4130814680d701ac05c426f8b7a008c5e34233834a03ba117c1a502d905de19a81fa828b18b416b41158182045204ec6a522f50216136829080b700141c081d504da03d40424005813a00140a281d5038e011415280a102ee33fc02d8d0482ef07540bb86251a4505de0ea81c7008a0a94312805b1a610516002809d014207540bb8cfa81fb0754050816d01fa425a002c1d504da027407a8005073a0216098845a800b00140ea83a700f609b40a780c109461284129827701420214117816d08ae0514027855d1ebe09f47c58dff1c15051605e822318a902160ea80051efe0284386400583aa01ec136814f0182128c250804504ee02840c48ab7000a069c41d80850466051414680fc8467044c7538e92841709bc10541778c4a343a0b5c28d0c6d027613b809d072e028467e409d87460e5c68d862504da07541cb83a31b920a3c2ad86211b95021604e80a3010a0a920b0c0931305046e18290d6816f00f40bb8e1e816b046c36f86e51be21a3405a4081819201261fb89fc808b0a04060803d04660a0413b80450092075412983b102c205740b58ed703aa1c32022c281007a0304119808103aa094c13b804501423b5c0d64081808a02840ea816d050200f413b80b7018208cc1d38457009d0116040828103aa00f406085b90aae09dc0228f7b056a0c5c34542b584da069a040c1d5050200f406082330761012602483d08043020401040eb81d60082159c593004101a6034802085630f7c010407180e20082059c0b3004105060a0802080af015c01042a59e2a008214ec36f00410a6e42f802082d705ac01041bd837a00820ecc1d9004107a60f48020838f071c0104197832e00820d3c1a700410a667e08020852b0bec010412b82560082149c35d00410a462ca8020851f3f5c010403180620082145ca4f004108be1178020842b08540104289a37e0082092c12500410a1e7f8802085071ce401042819fee008213ccc7b004109de784802084eb17f401042719cae0082136c4ef004109ae282802084cf121c01042618902008212ec4cd00410956278802084a7144401042518a1e00820a7c50b0041051e284802081831344010403d899e0082013c59d004e053c0a3803d1f92097c06041bb8c1606ea126cbf117ca092e02f85710385092601084cf0ae63b6428185cc848b008426785730069090e6808ca9088633f211ec0671e3508ee2e38020846b0cbc6f48fde84671a64791422d839a448484e41cf9ada073c5f7418d88e232ba044c513158615ea040c0890102395a05bc557016d03ae2058592800b00140c6822d0c9204c4075816b212e3ba2116c2d30c9106363238005890a144451b818d017e0012110cda71b4618946c741d5890600820b2d0af06ae0bb4324859b02c906ee27283271bca3f820a2cff90449) (q (ReplayFast.packedGroup 6 0x866388c4118da09cc2218f4306ae035a00ac24f11fe09944e04001801a002478083a1002600141118e930072031405f83bb18aa000412781d7137a1b74631400198ea31ac637800118d9004e00983a5001a02cc00282531dde443c26381d300a9004e1d283a3011d00260098009007e001400680c500fa43541d080630166035c00a81770541005606b81770121004e004803f000a00340098331002a031403e90d507420ddc2bd8063036a07ec22f8c4903c602bc2b340158662002401f8005001a004c01e910f018a01f486a83a106ea0ddc2bd8063036a3d3413981fb08be0a840778151018e0f4c86e8148801300140068013074e099c00480ef002a1aac014806100e20f6413883d7087a0a2414d81d908623e4c764806d03e2008c64d4015801a005457f90a71d2500560048331050e003400480150112390200ac33107b200e4853819d21810026002800d00260e9c130800907b200e435590a7018a09040768f0504010026002800d00260e9c13082270012016c01386ab00c200840389083067200540e6805f05ca0a1411f83bb030e332c0178b690d92173c02281d11aee1cf43098d78808b01146cc405f800a00340098009004e018484181cd1e9a1aac13884b30042016c0388015087a12ac11383bb00de1b6403c85990ac2061c0688ccb16d21b2436685cf0dde04ec03281d10386017c6cc40659ade0f946ba4027801a001400983a70012016c133821d066a097c032807d031e15542fc8635004d0196006800500260e9c13080090482016c0768f0501bd016e16b822c801312ac002800d00260e9c13080d700ca429c13884b30012016c006801300ca0b5c841820280b7019421e908300b60a5c29385550ec2098c065405b85520a9c11c8187014900260068065214e09c425380c5001210f484184ab000a004c1d3826700d608c411b805b14f612cc14b85551df1016e00682d70a3e079a025c313060a282a022c24b1ae500be04d810680270e8c0098245005e09042bc8335012d00be3558271094e03ea009c54d0d4e03ea006c005007a06940098159008a0e9c1d48553001a01c4297802f1d3a0902022c1a50026014c0028f43166a01141d78169005f001c01740458026157c59a80451e86012c02983a302d2069416880bf016e12642bc82b7024e04bc300404580262cd47a1803d034a05640298ea7020202f2017c15300b5004e03380130132062403283a300e201ec2bc802f00b601142d4808b0c0217cc3a0409980ce004c0d28007007a016c0a983a302b201c4122824080e300846fb4067800a004c0d283a90aa23bbc01e80070062021a027c241066a08fc17981f91c360552022c007030d004e0d28005075e004c0d2803d014205648798c490452016a009c0050026028402d81db008a013c0ef80d31849013e0698c30808b07b40f180d3184500d600381e0802706941d74005809e001403880ab072e004c00380450b0a026410f804f0026001403880ab072e001c022858501320e4c2d88034808b004c00380ab06ee0e5c0028071009e00f407080b9076e02641ed80450ced004e055839306ea0e5c033828f04da398400980ee80cf001403880ab072e161403340ab800a01c402780d5037a0e6c05540d5816619da068c107030e332c04dc1d11ad901c62bb83951e460f62033c04f12c1001604d804f00e2001413086770a0d001604d804f000a019c03880d10133061c5ee407187360a3c038827a80cf001c04c8067214d026604d804f0132026c027828f00e2258204dc57701361632068c071051d026e1cc8395011f15340684005811e00142bb85a907320342002c04f0702026c03390a70142001433b81cc81a31a9c147409b811e013c1d8809984c20342047c397009e0e5401e809b01320e4c1bb83cf011e034633b8960811f09b41c5838d011e196205cc03d01c216a4778404f809e03541cb80d10a0d013e06a804f01720e3c06e83b10142420a06ec5850736141a05cc0b901aa013c029803d01c215641ec86a7054a06c425a814f034a09847308ef501ba19dc07181f50af61b62071c559233e0f6206ec03d01aa013c05c80e10ab20f64353814f04c23bd4730839b1eca467c01e85590d4e053c0d281af05ae0a0c111865e817300f405c40d5807a15dc1ca855301c202e61db85030d3e09c2027c0dd01aa0e0401e80e300ce0e5c841800502b219dc11e804f02a6090401080b881c703741d880d12139035606a80dd8736098433b909c81ab001c1478071213a019c84140b781c207dc0da40ab8cf608ca054c0d50cd6332c0f7852081470494098409d821e010e02183bd192901ce1ac8e151a99016e0d2805b02fa0284673405b800e016c06b8ced010a012202dcced07460e7402481a5038e0a942a68eef03fa000a027c1a5000e0ec403983a7070200140d48d90805f05740174035800e09e2017c007031200bc04280d7006a23940df90b4806b00bc003808501ae062401a89fd110e245201ac1a5014200bc003808501ae0b240c28d00805f00d400381a5009200bc050816d0e1a06b42ea86a10c2216041d34035800e069403d8049005e02840b6870d035a005c140800504ee0e040b58111056603ac256811304fe03f43078c3b017e0592017c39d01ea32b4159815f01ad00ae20680b6802f06941294007834a) (ReplayFast.packedGroup 6 0x122008c00f0302001c13e80c900220072007c03d00890036003800d20ee37c435d8325060a41fc05680ef01921954028800f002e16c46f790b50b7e00540fb80250081005e00390771be21aec1828325005e0d02007c007001a41dc6f886bb001e19540288305064a02b427581b9057a19a400d80130b0603bc0d2907f01921a446fc8017151600d4096899a802f269c0cf89ca801f005c077400d8026001c07781a5001a003c13e80c9000e02d42ce83b509d600b44ff802114164404028832d038100b604a84c9000e0ed427580272176106c20883ee801f00dc077400d81de003400a8085001d009e00386831be2437a007c1a501920254003827d015a06046288011182d00364438007801e28a4003800d132a106401c80c8801f001c007811900a9001e013800f000e003450e8031005a2c12018c89321a2265a016c68d0e9228a41898fa51439009e0078119001a0a34129801308ca00b413280f3004e052c4c9402d801e004c86d8a1a804f003c00986870d020994079815b12ad003e019800d132a27f450e809304ae01ca006c00d004e003c016833b064a0c1416588430fd60cfc50680570d7500b6016818109da00ec05f803f023235140068027001e01244de80db006100fe0c5803e807700b414989fc805b0034013800f010227f4016833103e624f48a486830a7a2e3c4f0402d9452032420989bc804f009c016907b0d0a1af40ab8958805b00340644027800e27f2006c03b034a03bc0068261098e099c0138265032227e2013c00d0562001c0778a2921b6434402c84c6801b2a045148a81004e00f40c0800d01ee005414c822a801b06040a1800d0059009e5408181004e177410d8e39000224f44ad40278302001c1158a81004e26fc86d90d1137604ac4dc40278302001c11584ed20c61a5c3aa802721a23f642b4805982562872013ca81145100862648095216e1a0c344868d0d6e1b8c3a483ff079638141b485df0041000e001802680ab000c0cb404f8006069a026c0030b81011e00190ac808b000c128403f817a02fc32e8c568077000c147403984ce027a01bc003052100ce00182748063089c7d3402f8676061a012c1a504b5008612e8432803f007c1348f97041216f4003810f0f55007e7cb8a2e800700c4136800301ca0c6419784c706a1000e136803100260954012811d004209ac017801f000500be018826d0026095439e802f017a04d41118c56805f00c43d08fc704aa23d4136821111ca01640d980a6804300c40128013023a095448f803104da182c001873d0026009408b84711a4634cc01083e91a32039c62940258062001c1368255005e00945dc8031000e09b412a802a805f00bc018818d002500c601b8305006600c413680d704aa12a43b481bb00a223640b49178806f09540198914806b37c435d86910b420434028403384da035c0188255006600d485a403384da00c406b8033006e033c03f8a1c806709b406b832d0062069412a849b094a00cc01b8a1d1452058c34886bd1b72072c08d403784da221c06b403384da035c85a8077015a28a2018c03104da035c12a891501f20332018c26d01ae436c077402f84d632d2015d10f03a500a66f5832709d2190c0cc84fa804f0974201803a80430f9465884431a65007e3058928802b035c009c00701dd003613682610539002616584eb0371001613681368003001400680010012005411d83a9075e15441bc84350b1a40c4009849902ce008459a8bdf004e013c05e801f0cde11dc09f402784aa0cdc0a28139026604f40154021807a453c0ac81a2802b0004004800507520de400a823b04a60ea408c9187075215448188121075a028a00ac001001200141d740098002001400a83ab001a008413380091f26043a004c02104ce009c078915b024a000400680ef001207c413740278042099c1bb8b351e860ac42fc872680430054000850700020054010800d00260b5c13080d7000a0a9c1548027014a090c0a94027834207140a98ad28043014c0544015801a002479482610052035c006801305ae09a41cf8021004e00041dd802f006e40c400a815319962fe45f7818b03560c0c0c5817f002500be3248bfd14c6060a014c121004e0034077858904ce119408781f11919009e013802f0aa63a7402e839f004e1a7c018827107722af40008029006600540a940338e2e01a406140318aa6009c0d980290242061a013c59d001a0e7c02e80ef07b2009c0909124805f014c55e839f07b201748928f41041e08cc112802680530034004800117ee1a7c0008bf2804f001400083ab004200540a9803d0a060f6400280010756008400a824902ce003400982d704d20af411d83bb004e332c0e781ab03fe020c0198649063a33d40c58d3b0161009e85085531e82011c70e82190c920a8c1094021896a2aec15240158002003400982d7066a059c12f8e0b000a0eac00a83d91e82089c1dd81871996073c5b486c90b9e00241264015800200141d482610756153477780868027004c00680088027003400982cd01dd004e000800518022ffc0098c0307ca2fb412c89fc8027004c39a804c802742747c181e4801301d40774001807a0034000910f00123c0401881410e29000600680b3221e074c0048223002600140008653018a3c0407783a706ea008412780151389))) (q (q (ReplayFast.packedGroup 4 0xcc00085450b7a030408c8044801f00cc000832f051a379c2de400d8b7a3dd418c811902290026003800521a224ba002c00105360014019801e800b0814000c033000200241658005001a28bc790899a801b0b2c26290c50d1a1d2454587df134d00260008033029a27fa002c2cb03fe0014000804b0066002451780bb09960d0c35d86bd0d0a37e453e8fbd211a17842f2802914390026862847701e61a340ad8749151625a2002c001009600cc33f86810d0a1afc6ae841d13fd00060198009000a27fc262800d0cfe1a144108b8f0192014470e85f10002252a006c005006627fc07984770019001600480330596003c0288011000e014416580c1124605cc40a83271456210c0bc80c9011a38742d881e904c20f642ff83790009003e00480330b560b2c1938843019238742f88014801300cc00783050596002402885ab13361f7c24884c9102a06dc0648a2b0c0a048c00ac00112b9002616580091336004629887ea801f00cc4ff80f308ee05840bd86870d0200360ad894a8013024c12b8246800f00440038009006627fa004c00d001e009c1328821098e02cc0644007801a001c05680088023003c08c800d000e004406480d900ea25a4003801101920c4c196907e8023003c00380ad216a02cc263400f800e02b40088c51001e) (ReplayFast.packedGroup 3 0x262de80090085001e0008f93000e248c00380f308ee00240018c91178a01d413088dd0336238a004c143000a00cc08740059f260002001c007000a00cc49180010006049400440038286002c130910f000643740a1800b04c2000c007800d0002004472c855d01e10046005826100290036005800f0002003412e81470232001c0028207125d002e0078011041a002c133801584160002008c001001e1754002814308aa00ac1ab400b8002003c2ea800d001611541ab400b8002003c0068315065e1754002814303a6002c03182ad169e0aac00c817502061e3c81f8119023d0036809800c801f00140a1800f0056)) (q (ReplayFast.packedGroup 2 0x4003829b000a000c004800a8007003c0008007053600142de9015065e011c144800302860a9c00680031e8606cc7c785191cc20eaa007c0050002001c14d832f051204cc1418173062e0d2c153829f001e014c17e843121da0132007c5bd0002000c0a1800d81460272004c2cd0011002e2de80231a0d) (ReplayFast.packedGroup 0 0xc02780010465000e00980018066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23002 : (runProg 6 (evenMask 217) (s23002,get4 s23002 0) p23002).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h56 h60 h63 h64 h78 h80 h84 h88 h91 h100 h103 h104 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s23002 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4464,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1098,Z5736,Z1098,Z1098⟩,⟨(R u45 Z2084 45),(R Z6831 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2997⟩,⟨⟨(R u65 Z221 65),(R Z4938 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1344,Z6114,Z1344,Z1344⟩,⟨(R u100 Z2273 100),Z7143,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3434⟩,⟨⟨Z495,Z5236,Z495,Z495⟩,⟨(R u29 Z1501 29),(R Z6356 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7437 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3733⟩,⟨⟨Z724,Z5458,Z724,Z724⟩,⟨Z1765,Z6586,Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R Z7608 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4604,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1145 u88 88),(R Z5823 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2157,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2157,Z2157⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z296 u72 72),Z4973,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u91 Z1391 91),Z6184,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2316 109),Z7245,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3495⟩,⟨⟨(R Z533 u27 27),(R Z5290 u103 103),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨Z1553,(R Z6420 u104 104),Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5495 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1859 100),Z6656,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2755 u56 56),(R Z7667 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1197 u88 88),Z5974,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2197,(R Z7056 u88 88),Z2197,Z2197⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R Z352 u103 103),(R Z5029 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1425,Z6256,Z1425,Z1425⟩,⟨(R u45 Z2334 45),(R Z7375 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3617⟩,⟨⟨Z560,(R Z5341 u84 84),Z560,Z560⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6468 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3874⟩,⟨⟨(R Z960 u27 27),(R (R Z5568 u56 56) u120 120),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1934,Z6737,Z1934,Z1934⟩,⟨(R u63 Z2801 63),Z7739,(R u63 Z2801 63),(R u63 Z2801 63)⟩,(R Z4306 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4686,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),Z6024,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,(R Z7095 u88 88),Z2240,Z2240⟩,Z3331⟩,⟨⟨(R u1 Z414 1),(R (R Z5200 u84 84) u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1484 93),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),(R (R Z7419 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3672⟩,⟨⟨Z605,(R Z5403 u84 84),Z605,Z605⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6524,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R (R Z7511 u64 64) u88 88),Z2575,Z2575⟩,Z4072⟩,⟨⟨Z1001,(R Z5630 u103 103),Z1001,Z1001⟩,⟨Z1978,Z6803,Z1978,Z1978⟩,(R u60 Z2947 60),Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4528,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1111,(R (R Z5743 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u109 Z2121 109),(R Z6905 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u65 Z233 65),(R Z4945 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1348,(R Z6124 u88 88),Z1348,Z1348⟩,⟨Z2281,Z7160,Z2281,Z2281⟩,Z3455⟩,⟨⟨Z505,Z5241,Z505,Z505⟩,⟨(R u29 Z1505 29),Z6378,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2482 u104 104),(R (R Z7442 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3739⟩,⟨⟨Z767,Z5474,Z767,Z767⟩,⟨(R Z1789 u36 36),(R Z6604 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2628,(R (R Z7635 u88 88) u104 104),Z2628,Z2628⟩,Z4200⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4608 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1154,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1154,Z1154⟩,⟨Z2175,(R (R Z6974 u88 88) u104 104),Z2175,Z2175⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z300,Z4982,Z300,Z300⟩,⟨(R u91 Z1395 91),(R Z6204 u104 104),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2320 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3505⟩,⟨⟨Z543,(R (R Z5299 u56 56) u120 120),Z543,Z543⟩,⟨(R u29 Z1567 29),Z6428,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3813⟩,⟨⟨Z907,Z5515,Z907,Z907⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6672 u64 64),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2770,(R Z7676 u88 88),Z2770,Z2770⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4650,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1203,(R Z5982 u88 88),Z1203,Z1203⟩,⟨Z2210,(R (R Z7068 u16 16) u80 80),Z2210,Z2210⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨(R u8 Z359 8),Z5036,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u60 Z1431 60),Z6278,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7398 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3632⟩,⟨⟨Z569,(R Z5350 u84 84),Z569,Z569⟩,⟨Z1645,(R Z6478 u88 88),Z1645,Z1645⟩,⟨(R u49 Z2531 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3879⟩,⟨⟨(R Z985 u84 84),(R (R Z5577 u56 56) u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1943,(R (R Z6764 u16 16) u80 80),Z1943,Z1943⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7776,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,Z4345⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4695 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,(R (R Z6044 u16 16) u80 80),Z1307,Z1307⟩,⟨(R u60 Z2245 60),Z7103,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3339⟩,⟨⟨Z459,Z5209,Z459,Z459⟩,⟨(R u93 Z1488 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3684⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5413 u56 56) u84 84) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1712,(R Z6538 u104 104),Z1712,Z1712⟩,⟨(R u49 Z2587 49),(R Z7565 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4088⟩,⟨⟨Z1005,(R (R Z5639 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1987,Z6815,Z1987,Z1987⟩,(R u60 Z2959 60),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4540 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,(R Z5794 u103 103),Z1128,Z1128⟩,⟨Z2140,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2140,Z2140⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u14 Z255 14),Z4953,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1354,Z6136,Z1354,Z1354⟩,⟨(R u45 Z2297 45),(R (R Z7195 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3462⟩,⟨⟨Z509,Z5261,Z509,Z509⟩,⟨(R u29 Z1509 29),(R Z6402 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7450 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3759⟩,⟨⟨(R Z774 u80 80),(R Z5481 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1817 u103 103),(R Z6616 u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2687 49),(R Z7641 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z4218⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4622 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1186,(R (R Z5853 u56 56) u120 120),Z1186,Z1186⟩,⟨Z2182,Z6986,Z2182,Z2182⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z320,(R Z5004 u103 103),Z320,Z320⟩,⟨(R u91 Z1407 91),Z6220,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2324 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3564⟩,⟨⟨(R u91 Z548 91),(R Z5314 u84 84),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1581 93),Z6444,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3823⟩,⟨⟨(R Z930 u84 84),Z5536,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R u100 Z1870 100) u104 104),Z6696,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2780,(R Z7706 u104 104),Z2780,Z2780⟩,(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4658 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1209 8),Z5996,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2225,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2225,Z2225⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u8 Z366 8),(R (R Z5043 u56 56) u120 120),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u91 Z1442 91),(R (R Z6298 u16 16) u80 80),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2358 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3639⟩,⟨⟨Z580,(R Z5384 u84 84),Z580,Z580⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6488 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z7494,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3883⟩,⟨⟨Z993,Z5601,Z993,Z993⟩,⟨Z1967,(R (R Z6782 u16 16) u80 80),Z1967,Z1967⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7803 u104 104),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4715 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1323,Z6076,Z1323,Z1323⟩,⟨(R u60 Z2252 60),(R Z7111 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3392⟩,⟨⟨(R u14 Z471 14),Z5215,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u93 Z1492 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3707⟩,⟨⟨(R Z617 u80 80),Z5429,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1736 u36 36),Z6556,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2591 49),(R Z7571 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4095⟩,⟨⟨Z1009,(R Z5717 u103 103),Z1009,Z1009⟩,⟨Z1999,(R Z6820 u88 88),Z1999,Z1999⟩,Z2979,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4598,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,(R (R Z5812 u56 56) u120 120),Z1140,Z1140⟩,⟨Z2150,(R (R Z6941 u16 16) u80 80),Z2150,Z2150⟩,(R u60 Z3060 60)⟩,⟨⟨Z283,(R (R Z4962 u56 56) u120 120),Z283,Z283⟩,⟨Z1358,Z6170,Z1358,Z1358⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3467⟩,⟨⟨Z513,(R (R Z5281 u56 56) u120 120),Z513,Z513⟩,⟨(R u93 Z1530 93),Z6412,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3764⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5488,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u100 Z1852 100),Z6636,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2720 113),(R Z7654 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4627 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1192,Z5956,Z1192,Z1192⟩,⟨Z2186,Z7016,Z2186,Z2186⟩,Z3207⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5010,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1411 91),Z6238,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2330 45),(R (R Z7342 u64 64) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3613⟩,⟨⟨(R u91 Z555 91),(R Z5325 u84 84),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1593 93),(R Z6458 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3861⟩,⟨⟨Z934,(R Z5559 u103 103),Z934,Z934⟩,⟨(R u109 Z1906 109),(R (R Z6733 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2784 u120 120),Z7716,(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4668,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1218 8),Z6008,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2236,(R (R Z7080 u16 16) u80 80),Z2236,Z2236⟩,Z3323⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5193 u84 84),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2382,Z2382⟩,Z3645⟩,⟨⟨(R Z590 u16 16),(R (R (R (R Z5393 u56 56) u84 84) u103 103) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6508,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7501 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3938⟩,⟨⟨Z997,(R Z5617 u103 103),Z997,Z997⟩,⟨(R Z1973 u104 104),(R (R Z6791 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2928 113),Z7830,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4380⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4924,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1335,Z6096,Z1335,Z1335⟩,⟨(R u60 Z2261 60),Z7121,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3422⟩,⟨⟨(R u14 Z478 14),Z5224,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1497 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u64 64),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3716⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5437,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u100 Z1751 100),(R Z6572 u104 104),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2605 113),(R Z7576 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4105 u56 56) u120 120)⟩,⟨⟨(R u93 Z1082 93),(R Z5725 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u8 Z2039 8),(R Z6825 u88 88),(R u8 Z2039 8),(R u8 Z2039 8)⟩,(R Z2993 u124 124),(R (R Z4453 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4518,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1101,Z5738,Z1101,Z1101⟩,⟨(R u109 Z2110 109),Z6835,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u65 Z226 65),(R Z4939 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1345,Z6118,Z1345,Z1345⟩,⟨Z2275,Z7152,Z2275,Z2275⟩,Z3451⟩,⟨⟨Z499,Z5238,Z499,Z499⟩,⟨(R u29 Z1502 29),Z6358,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7438 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3735⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5460 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1786 u36 36),Z6588,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2616 113),(R (R Z7611 u64 64) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4605 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1146,Z1146⟩,⟨Z2158,Z6948,Z2158,Z2158⟩,(R u60 Z3068 60)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4975 u56 56) u120 120),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u91 Z1392 91),(R Z6188 u88 88),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u109 Z2317 109),(R Z7269 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3496⟩,⟨⟨(R Z536 u27 27),(R (R Z5294 u56 56) u120 120),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1555 29),Z6422,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5497,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1860 100),Z6660,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2757 u56 56),(R Z7670 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1198 u88 88),Z5976,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2198,Z7059,Z2198,Z2198⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u8 Z354 8),(R Z5030 u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u60 Z1426 60),Z6258,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2335 45),(R (R Z7376 u64 64) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3618⟩,⟨⟨Z565,(R Z5343 u84 84),Z565,Z565⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6470 u88 88),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3875⟩,⟨⟨(R Z962 u27 27),Z5572,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1936,Z6742,Z1936,Z1936⟩,⟨(R u63 Z2804 63),(R (R Z7747 u64 64) u104 104),(R u63 Z2804 63),(R u63 Z2804 63)⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4687,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),(R Z6028 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,Z7098,Z2241,Z2241⟩,Z3333⟩,⟨⟨(R u1 Z420 1),(R Z5202 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1485 93),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2393 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3675⟩,⟨⟨Z606,(R (R (R Z5404 u56 56) u84 84) u120 120),Z606,Z606⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6528,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z7516,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4080⟩,⟨⟨Z1002,(R (R Z5634 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1982,(R Z6805 u64 64),Z1982,Z1982⟩,Z2952,(R (R Z4405 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4536,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z5748 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u109 Z2122 109),(R Z6920 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z244,(R (R (R Z4948 u56 56) u84 84) u120 120),Z244,Z244⟩,⟨Z1349,Z6130,Z1349,Z1349⟩,⟨(R u100 Z2283 100),(R (R Z7173 u16 16) u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3456⟩,⟨⟨(R Z506 u78 78),(R (R Z5243 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6380,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3741⟩,⟨⟨(R Z771 u80 80),Z5475,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u100 Z1799 100),(R Z6608 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2651 u36 36) u56 56),(R Z7636 u88 88),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1155,(R (R Z5839 u56 56) u120 120),Z1155,Z1155⟩,⟨Z2176,(R Z6975 u88 88),Z2176,Z2176⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u8 Z308 8),(R (R Z4987 u56 56) u120 120),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u91 Z1396 91),Z6210,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u109 Z2321 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3506⟩,⟨⟨(R u91 Z544 91),Z5301,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6432,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2515 113),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3816⟩,⟨⟨Z908,(R (R Z5517 u56 56) u120 120),Z908,Z908⟩,⟨(R (R u100 Z1867 100) u104 104),Z6676,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2777,(R (R Z7677 u64 64) u88 88),Z2777,Z2777⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4651,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u8 Z1204 8),(R Z5984 u88 88),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2211,(R (R Z7069 u16 16) u80 80),Z2211,Z2211⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u8 Z360 8),(R (R Z5038 u56 56) u120 120),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u60 Z1432 60),Z6280,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3633⟩,⟨⟨Z573,(R (R (R Z5369 u56 56) u84 84) u120 120),Z573,Z573⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6480 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3880⟩,⟨⟨Z990,(R (R Z5582 u56 56) u120 120),Z990,Z990⟩,⟨Z1946,(R (R Z6779 u16 16) u80 80),Z1946,Z1946⟩,⟨(R (R Z2835 u120 120) u127 127),Z7779,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4696 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1310,(R Z6056 u88 88),Z1310,Z1310⟩,⟨Z2246,(R Z7108 u88 88),Z2246,Z2246⟩,Z3352⟩,⟨⟨(R u14 Z460 14),Z5211,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u93 Z1489 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2397 45),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3689⟩,⟨⟨(R Z613 u80 80),Z5424,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1733 u36 36),(R Z6540 u104 104),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2588 49),(R Z7567 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4091 u103 103)⟩,⟨⟨Z1006,Z5641,Z1006,Z1006⟩,⟨Z1989,(R Z6817 u64 64),Z1989,Z1989⟩,(R u60 Z2962 60),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1131,(R (R Z5798 u56 56) u120 120),Z1131,Z1131⟩,⟨Z2144,(R (R Z6935 u16 16) u80 80),Z2144,Z2144⟩,(R u60 Z3054 60)⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R Z4958 u103 103),(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1355,(R Z6138 u104 104),Z1355,Z1355⟩,⟨(R u45 Z2299 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3463⟩,⟨⟨(R Z510 u78 78),Z5262,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6404 u88 88),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7451 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3760⟩,⟨⟨Z776,(R Z5482 u103 103),Z776,Z776⟩,⟨(R u100 Z1846 100),(R Z6620 u104 104),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2708 113),(R Z7646 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4219⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4623 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1187,Z5855,Z1187,Z1187⟩,⟨Z2183,Z6989,Z2183,Z2183⟩,(R Z3183 u61 61)⟩,⟨⟨Z340,Z5005,Z340,Z340⟩,⟨(R u91 Z1408 91),Z6224,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2325 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3566⟩,⟨⟨(R u91 Z550 91),(R Z5320 u84 84),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1582 93),(R Z6452 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2519 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3824⟩,⟨⟨(R Z931 u84 84),(R (R Z5538 u56 56) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1871,Z6704,Z1871,Z1871⟩,⟨(R Z2781 u120 120),(R Z7709 u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R Z4270 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4659 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1212,(R Z6000 u104 104),Z1212,Z1212⟩,⟨Z2229,(R (R Z7075 u16 16) u80 80),Z2229,Z2229⟩,Z3317⟩,⟨⟨(R u8 Z369 8),Z5045,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u91 Z1445 91),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2360 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3641⟩,⟨⟨Z581,(R (R (R Z5386 u56 56) u84 84) u120 120),Z581,Z581⟩,⟨(R (R Z1657 u80 80) u88 88),Z6496,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z7495,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3884⟩,⟨⟨Z994,Z5602,Z994,Z994⟩,⟨Z1969,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1969,Z1969⟩,⟨(R u49 Z2895 49),(R Z7808 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z4716 u56 56) u120 120),Z141,Z141⟩,⟨Z1327,Z6080,Z1327,Z1327⟩,⟨(R u60 Z2254 60),(R Z7112 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3393⟩,⟨⟨(R u14 Z472 14),Z5216,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u93 Z1493 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3708⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5432,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1737,Z6560,Z1737,Z1737⟩,⟨(R u113 Z2602 113),(R Z7572 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4096⟩,⟨⟨(R u93 Z1070 93),Z5718,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2001,(R Z6822 u88 88),Z2001,Z2001⟩,Z2989,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4599,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1142 u88 88),(R Z5817 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2151,(R (R Z6942 u16 16) u80 80),Z2151,Z2151⟩,(R u60 Z3061 60)⟩,⟨⟨Z292,Z4964,Z292,Z292⟩,⟨Z1359,(R (R Z6174 u16 16) u80 80),Z1359,Z1359⟩,⟨(R u109 Z2313 109),(R Z7235 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3488⟩,⟨⟨Z517,(R Z5285 u103 103),Z517,Z517⟩,⟨(R u93 Z1531 93),Z6414,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3767⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5490 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u100 Z1853 100),Z6640,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2731,(R (R Z7661 u88 88) u104 104),Z2731,Z2731⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4628 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,Z5962,Z1193,Z1193⟩,⟨Z2187,Z7019,Z2187,Z2187⟩,Z3208⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5023,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1412 91),Z6242,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2331 45),(R Z7362 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3614⟩,⟨⟨Z556,(R (R Z5332 u84 84) u103 103),Z556,Z556⟩,⟨Z1606,(R Z6460 u88 88),Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3866⟩,⟨⟨(R Z957 u27 27),(R Z5560 u103 103),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1924,Z6734,Z1924,Z1924⟩,⟨Z2785,Z7720,Z2785,Z2785⟩,(R Z4290 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4676,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1254,Z6012,Z1254,Z1254⟩,⟨Z2237,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2237,Z2237⟩,Z3324⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5194 u84 84),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3649⟩,⟨⟨(R Z591 u16 16),(R (R Z5395 u84 84) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6512,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7505 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4054⟩,⟨⟨Z998,(R (R Z5621 u56 56) u120 120),Z998,Z998⟩,⟨(R Z1974 u104 104),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2933 113),Z7840,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4386⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4929 u103 103),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1337,Z6102,Z1337,Z1337⟩,⟨Z2269,Z7122,Z2269,Z2269⟩,Z3424⟩,⟨⟨Z483,Z5228,Z483,Z483⟩,⟨(R u93 Z1498 93),Z6350,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2457 u16 16),(R (R Z7434 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3718⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5439 u56 56) u120 120),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u100 Z1753 100),Z6576,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2612 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4106 u56 56) u120 120)⟩,⟨⟨(R u93 Z1083 93),(R Z5726 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u8 Z2045 8),(R Z6826 u88 88),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R Z2994 u124 124),(R (R Z4454 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4523 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,(R (R Z5739 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u109 Z2115 109),(R Z6873 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2999⟩,⟨⟨(R u65 Z227 65),(R Z4941 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1346,Z6120,Z1346,Z1346⟩,⟨(R u100 Z2277 100),Z7155,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3452⟩,⟨⟨Z500,(R Z5239 u103 103),Z500,Z500⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6362,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2467,(R (R Z7439 u16 16) u80 80),Z2467,Z2467⟩,Z3737⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5462,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1787 u36 36),Z6592,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2617 113),(R Z7622 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4190 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z4606 u56 56) u120 120),Z35,Z35⟩,⟨(R Z1147 u88 88),(R Z5826 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2159,Z6953,Z2159,Z2159⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z298 u78 78),Z4977,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1393 91),Z6192,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2318 109),(R Z7291 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3498⟩,⟨⟨Z539,Z5296,Z539,Z539⟩,⟨(R u29 Z1556 29),Z6424,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3799⟩,⟨⟨Z894,(R (R Z5499 u56 56) u120 120),Z894,Z894⟩,⟨(R u100 Z1864 100),Z6664,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2768,(R Z7671 u88 88),Z2768,Z2768⟩,(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4643 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1199 u88 88),Z5978,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2199,Z7061,Z2199,Z2199⟩,Z3306⟩,⟨⟨(R u8 Z356 8),(R (R (R Z5032 u56 56) u103 103) u120 120),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u60 Z1428 60),Z6260,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7377,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3619⟩,⟨⟨Z567,(R Z5345 u84 84),Z567,Z567⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6472 u88 88),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3876⟩,⟨⟨(R u91 Z979 91),(R (R Z5573 u56 56) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1937,(R (R Z6749 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u63 Z2807 63),(R Z7769 u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4688,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z6036,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2242,(R Z7099 u104 104),Z2242,Z2242⟩,Z3335⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5204 u56 56) u84 84) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3679⟩,⟨⟨Z607,(R Z5406 u84 84),Z607,Z607⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6534,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z7525,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4086⟩,⟨⟨Z1003,Z5636,Z1003,Z1003⟩,⟨Z1983,(R Z6806 u88 88),Z1983,Z1983⟩,(R u60 Z2957 60),(R (R Z4406 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4538 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1116,(R Z5789 u103 103),Z1116,Z1116⟩,⟨Z2133,(R (R Z6932 u16 16) u80 80),Z2133,Z2133⟩,(R u91 Z3041 91)⟩,⟨⟨Z247,(R Z4950 u84 84),Z247,Z247⟩,⟨Z1352,Z6132,Z1352,Z1352⟩,⟨(R u100 Z2286 100),(R (R Z7188 u16 16) u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3458⟩,⟨⟨(R Z507 u78 78),Z5259,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1507 29),Z6390,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2484 u80 80),(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3756⟩,⟨⟨(R Z772 u80 80),(R (R Z5477 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u100 Z1800 100),(R Z6612 u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7637 u88 88),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4615,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1158,(R (R Z5843 u56 56) u120 120),Z1158,Z1158⟩,⟨Z2177,(R Z6979 u88 88),Z2177,Z2177⟩,Z3158⟩,⟨⟨(R u8 Z309 8),Z4989,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u91 Z1402 91),Z6212,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u109 Z2322 109),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3531⟩,⟨⟨Z545,(R (R Z5303 u56 56) u120 120),Z545,Z545⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6436,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2516 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3818⟩,⟨⟨Z926,Z5533,Z926,Z926⟩,⟨(R u100 Z1868 100),Z6680,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2778,(R (R Z7684 u64 64) u88 88),Z2778,Z2778⟩,(R Z4254 u84 84)⟩⟩,⟨⟨⟨Z88,Z4652,Z88,Z88⟩,⟨Z1206,Z5988,Z1206,Z1206⟩,⟨Z2212,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2212,Z2212⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u8 Z363 8),Z5040,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u60 Z1433 60),Z6282,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2356 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3635⟩,⟨⟨Z574,(R (R Z5382 u84 84) u103 103),Z574,Z574⟩,⟨(R Z1654 u88 88),(R Z6484 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2549 113),(R Z7489 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3881⟩,⟨⟨Z991,Z5599,Z991,Z991⟩,⟨Z1948,(R (R Z6780 u16 16) u80 80),Z1948,Z1948⟩,⟨(R (R Z2836 u103 103) u120 120),Z7785,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4704,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1321,Z6060,Z1321,Z1321⟩,⟨(R u60 Z2248 60),(R Z7109 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3357⟩,⟨⟨(R u14 Z465 14),Z5213,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1490 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3690⟩,⟨⟨(R Z614 u80 80),Z5425,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1734 u36 36),Z6548,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2589 49),(R Z7568 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z4092 u103 103)⟩,⟨⟨Z1007,(R (R Z5643 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1994,(R Z6818 u88 88),Z1994,Z1994⟩,Z2965,(R Z4439 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1138,(R (R Z5803 u56 56) u120 120),Z1138,Z1138⟩,⟨Z2145,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2145,Z2145⟩,(R u60 Z3055 60)⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z4959,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨Z1356,Z6148,Z1356,Z1356⟩,⟨(R u45 Z2302 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3464⟩,⟨⟨(R Z511 u78 78),(R (R Z5264 u56 56) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1527 93),Z6408,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1847 100),(R Z6624 u104 104),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2713 113),(R (R Z7652 u88 88) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4220⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4624 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1190,(R (R Z5858 u56 56) u120 120),Z1190,Z1190⟩,⟨Z2184,(R Z7000 u64 64),Z2184,Z2184⟩,Z3195⟩,⟨⟨Z343,Z5006,Z343,Z343⟩,⟨(R u91 Z1409 91),Z6228,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2326 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3589⟩,⟨⟨Z551,(R Z5321 u84 84),Z551,Z551⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z6454 u88 88),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2521 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3830⟩,⟨⟨(R Z932 u84 84),Z5540,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u45 Z1873 45),(R Z6712 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2782 u120 120),Z7712,(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4660 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u8 Z1213 8),Z6004,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2232,(R (R Z7076 u16 16) u80 80),Z2232,Z2232⟩,Z3319⟩,⟨⟨(R u8 Z372 8),(R (R Z5047 u56 56) u120 120),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1451,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1451,Z1451⟩,⟨(R u109 Z2361 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3642⟩,⟨⟨Z585,(R Z5388 u84 84),Z585,Z585⟩,⟨(R (R Z1658 u80 80) u88 88),Z6500,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z7498,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3885⟩,⟨⟨Z995,(R (R Z5604 u56 56) u120 120),Z995,Z995⟩,⟨(R Z1971 u104 104),(R (R Z6786 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2921 113),Z7820,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4362⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4921 u84 84),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1329,Z6084,Z1329,Z1329⟩,⟨Z2255,(R Z7114 u88 88),Z2255,Z2255⟩,Z3395⟩,⟨⟨Z475,(R (R Z5218 u56 56) u120 120),Z475,Z475⟩,⟨(R u93 Z1495 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3710⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5435 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u100 Z1749 100),Z6564,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2603 113),(R Z7574 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4099⟩,⟨⟨(R u93 Z1076 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2032,(R Z6823 u88 88),Z2032,Z2032⟩,Z2990,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4600,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5819 u56 56) u103 103) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2152,(R (R Z6943 u16 16) u80 80),Z2152,Z2152⟩,(R u60 Z3062 60)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4968,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u91 Z1388 91),Z6178,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2314 109),(R (R Z7237 u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3489⟩,⟨⟨Z519,(R Z5286 u103 103),Z519,Z519⟩,⟨(R u93 Z1533 93),Z6416,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3769⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5492,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1854 100),Z6644,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2734,(R (R Z7662 u88 88) u104 104),Z2734,Z2734⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4632 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1195 u88 88),Z5964,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2188,Z7024,Z2188,Z2188⟩,Z3209⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5025 u56 56) u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1413,(R Z6246 u88 88),Z1413,Z1413⟩,⟨(R u45 Z2332 45),Z7364,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3615⟩,⟨⟨(R u91 Z557 91),(R Z5335 u84 84),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1627 u16 16),(R (R Z6462 u88 88) u104 104),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2525 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3868⟩,⟨⟨(R Z958 u27 27),(R (R (R Z5562 u56 56) u103 103) u120 120),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1925,Z6735,Z1925,Z1925⟩,⟨(R Z2786 u120 120),Z7721,(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z4294 u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4679 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1278 u27 27),Z6016,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2238,Z7082,Z2238,Z2238⟩,Z3325⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5195 u84 84),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2384 45),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3651⟩,⟨⟨Z593,(R (R (R Z5399 u56 56) u84 84) u120 120),Z593,Z593⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6516,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7506 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4055⟩,⟨⟨Z999,Z5623,Z999,Z999⟩,⟨Z1975,(R Z6794 u88 88),Z1975,Z1975⟩,⟨Z2942,(R Z7847 u64 64),Z2942,Z2942⟩,(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4931,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1342,Z6106,Z1342,Z1342⟩,⟨(R u100 Z2270 100),Z7125,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3427⟩,⟨⟨Z488,Z5229,Z488,Z488⟩,⟨(R u93 Z1499 93),Z6352,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7435 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3719⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5455,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1756,Z6580,Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z7582,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4108 u56 56) u120 120)⟩,⟨⟨Z1091,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1091,Z1091⟩,⟨(R (R Z2051 u36 36) u56 56),(R (R Z6828 u64 64) u88 88),(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,(R Z2995 u124 124),(R (R Z4456 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4524 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,Z5741,Z1108,Z1108⟩,⟨(R u109 Z2116 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u65 Z232 65),(R Z4943 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1347,(R Z6122 u88 88),Z1347,Z1347⟩,⟨(R u100 Z2279 100),Z7156,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3454⟩,⟨⟨Z501,Z5240,Z501,Z501⟩,⟨(R u29 Z1504 29),Z6374,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2473,(R (R Z7441 u16 16) u80 80),Z2473,Z2473⟩,Z3738⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5473 u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1788 u36 36),Z6596,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2626,(R Z7631 u64 64),Z2626,Z2626⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4607 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1148,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1148,Z1148⟩,⟨Z2166,Z6956,Z2166,Z2166⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4980,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u91 Z1394 91),Z6200,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2319 109),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3500⟩,⟨⟨(R u91 Z541 91),Z5298,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6426,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2513 113),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3811⟩,⟨⟨Z906,(R (R Z5504 u56 56) u120 120),Z906,Z906⟩,⟨(R (R u100 Z1865 100) u104 104),Z6668,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2769,(R Z7675 u88 88),Z2769,Z2769⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4644 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1200,Z5980,Z1200,Z1200⟩,⟨Z2209,Z7066,Z2209,Z2209⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨(R u8 Z357 8),(R Z5034 u103 103),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u60 Z1429 60),Z6270,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2337 45),Z7386,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3620⟩,⟨⟨Z568,(R (R (R Z5348 u56 56) u84 84) u120 120),Z568,Z568⟩,⟨Z1639,(R Z6476 u88 88),Z1639,Z1639⟩,⟨(R u49 Z2530 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3878⟩,⟨⟨(R u91 Z980 91),Z5575,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1940,Z6761,Z1940,Z1940⟩,⟨(R Z2810 u56 56),(R Z7774 u104 104),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4694 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z6042 u16 16) u80 80),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2243,Z7101,Z2243,Z2243⟩,Z3337⟩,⟨⟨Z455,(R Z5206 u84 84),Z455,Z455⟩,⟨(R u93 Z1487 93),(R (R Z6324 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3680⟩,⟨⟨Z611,(R (R (R Z5408 u56 56) u84 84) u120 120),Z611,Z611⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6536,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7556 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4087⟩,⟨⟨Z1004,Z5638,Z1004,Z1004⟩,⟨Z1984,Z6811,Z1984,Z1984⟩,(R u60 Z2958 60),(R (R Z4408 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4539 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1127,Z1127⟩,⟨Z2136,(R (R Z6933 u16 16) u80 80),Z2136,Z2136⟩,(R u91 Z3045 91)⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z4952,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1353,Z6134,Z1353,Z1353⟩,⟨(R Z2291 u124 124),(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3460⟩,⟨⟨(R Z508 u78 78),(R Z5260 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6392,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7446 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3758⟩,⟨⟨(R Z773 u80 80),Z5479,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u100 Z1801 100),(R Z6614 u104 104),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2682 49),(R Z7640 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R (R Z5848 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2178,Z6985,Z2178,Z2178⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u8 Z310 8),Z5003,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u91 Z1406 91),Z6216,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u109 Z2323 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3555⟩,⟨⟨(R u91 Z546 91),(R (R Z5308 u56 56) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6440,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2517 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3821⟩,⟨⟨Z927,(R Z5534 u103 103),Z927,Z927⟩,⟨(R (R u100 Z1869 100) u104 104),Z6692,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2779,(R (R Z7686 u64 64) u88 88),Z2779,Z2779⟩,(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4656,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1207 8),Z5992,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2223,(R (R Z7073 u16 16) u80 80),Z2223,Z2223⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R u8 Z365 8),Z5042,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u91 Z1440 91),(R (R Z6294 u16 16) u80 80),(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2357 109),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3637⟩,⟨⟨Z579,(R Z5383 u84 84),Z579,Z579⟩,⟨(R Z1655 u80 80),(R Z6486 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),Z7490,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3882⟩,⟨⟨Z992,(R Z5600 u103 103),Z992,Z992⟩,⟨Z1957,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1957,Z1957⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7801 u104 104),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4714 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1322,Z6064,Z1322,Z1322⟩,⟨Z2249,(R (R Z7110 u88 88) u104 104),Z2249,Z2249⟩,Z3359⟩,⟨⟨(R u14 Z466 14),(R Z5214 u103 103),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1491 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3691⟩,⟨⟨(R Z616 u80 80),(R (R Z5427 u56 56) u120 120),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1735 u36 36),Z6552,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2590 49),(R Z7569 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4094⟩,⟨⟨Z1008,(R (R Z5648 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1996,(R Z6819 u88 88),Z1996,Z1996⟩,Z2978,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1139,(R (R Z5807 u56 56) u120 120),Z1139,Z1139⟩,⟨Z2146,(R (R Z6939 u16 16) u80 80),Z2146,Z2146⟩,(R u60 Z3056 60)⟩,⟨⟨(R u14 Z267 14),Z4960,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1357,Z6156,Z1357,Z1357⟩,⟨(R u45 Z2306 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3465⟩,⟨⟨Z512,Z5266,Z512,Z512⟩,⟨(R u93 Z1528 93),Z6410,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3763⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5486 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1848 100),Z6632,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2714 113),(R Z7653 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4222 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4625 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1191,(R (R Z5864 u56 56) u120 120),Z1191,Z1191⟩,⟨Z2185,(R Z7011 u104 104),Z2185,Z2185⟩,Z3197⟩,⟨⟨(R Z347 u72 72),(R (R Z5008 u56 56) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1410 91),(R (R Z6234 u16 16) u80 80),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2328 109),(R Z7336 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3591⟩,⟨⟨(R u91 Z554 91),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z6456 u88 88),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2522,(R (R Z7472 u16 16) u80 80),Z2522,Z2522⟩,Z3854⟩,⟨⟨(R Z933 u84 84),(R (R Z5555 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1905 109),(R (R Z6716 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2783 u120 120),Z7715,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R Z4282 u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4666,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1215 8),Z6006,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2235,(R (R Z7078 u16 16) u80 80),Z2235,Z2235⟩,Z3320⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z5052 u56 56) u120 120),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z6306 u16 16) u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2363 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3644⟩,⟨⟨(R Z588 u16 16),(R (R Z5391 u84 84) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1659,(R Z6504 u104 104),Z1659,Z1659⟩,⟨(R u113 Z2554 113),(R Z7500 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3886⟩,⟨⟨Z996,Z5606,Z996,Z996⟩,⟨(R Z1972 u104 104),(R (R Z6787 u16 16) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2927 113),Z7821,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4364⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4923,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1330,Z6092,Z1330,Z1330⟩,⟨(R u60 Z2258 60),(R Z7120 u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3417⟩,⟨⟨(R u14 Z476 14),Z5220,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1496 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2435,Z2435⟩,Z3715⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5436,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u100 Z1750 100),(R Z6570 u104 104),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2604 113),(R Z7575 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4104⟩,⟨⟨(R u93 Z1077 93),Z5723,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u8 Z2034 8),(R Z6824 u88 88),(R u8 Z2034 8),(R u8 Z2034 8)⟩,Z2991,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1144 u88 88),(R Z5821 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2156,(R (R Z6944 u16 16) u80 80),Z2156,Z2156⟩,(R u60 Z3066 60)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4971 u103 103),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u91 Z1389 91),Z6182,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u109 Z2315 109),(R Z7240 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3493⟩,⟨⟨Z521,(R (R (R Z5288 u56 56) u103 103) u120 120),Z521,Z521⟩,⟨(R u93 Z1535 93),(R Z6418 u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3773⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5494,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1858 100),Z6648,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2754,(R (R Z7663 u88 88) u104 104),Z2754,Z2754⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4633 u56 56) u103 103) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1196 u88 88),(R (R Z5970 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2189,(R Z7030 u64 64),Z2189,Z2189⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5027,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1424,Z6254,Z1424,Z1424⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7370 u104 104),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3616⟩,⟨⟨(R u91 Z558 91),(R (R (R Z5336 u56 56) u84 84) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6464 u88 88) u104 104),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3873⟩,⟨⟨Z959,(R Z5564 u103 103),Z959,Z959⟩,⟨Z1928,(R Z6736 u88 88),Z1928,Z1928⟩,⟨Z2787,Z7730,Z2787,Z2787⟩,(R (R (R Z4298 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4680 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z6020,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2239,(R Z7083 u88 88),Z2239,Z2239⟩,Z3328⟩,⟨⟨(R u1 Z408 1),(R Z5197 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6316 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7417 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3671⟩,⟨⟨Z599,(R Z5401 u84 84),Z599,Z599⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6520,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7509 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4070⟩,⟨⟨Z1000,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1000,Z1000⟩,⟨(R Z1976 u104 104),Z6799,(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2946,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4933 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,(R (R Z6110 u16 16) u80 80),Z1343,Z1343⟩,⟨Z2272,Z7138,Z2272,Z2272⟩,Z3433⟩,⟨⟨Z489,(R (R Z5231 u56 56) u120 120),Z489,Z489⟩,⟨Z1500,(R Z6354 u88 88),Z1500,Z1500⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3722⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5457,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1763,Z6584,Z1763,Z1763⟩,⟨(R u113 Z2614 113),Z7591,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4114⟩,⟨⟨Z1095,(R (R Z5734 u56 56) u120 120),Z1095,Z1095⟩,⟨Z2083,Z6830,Z2083,Z2083⟩,(R Z2996 u124 124),Z4462⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23002 ok23002)
