import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s25024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 622659) (lf 57349) (lf 57349)) (node (lf 29140078370853) (lf 92369580261406) (lf 29140078370853) (lf 29140078370853)) (node (lf 1925323) (lf 118756651761676) (lf 1925323) (lf 1925323)) (lf 16443547829)) (node (node (lf 79791760605869320014209028) (lf 702640712344371216) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926403915789) (lf 105564391079976) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076770979996205891734) (lf 1949806) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3440925)) (node (node (lf 10671497359) (lf 7895909108658213191704) (lf 10671497359) (lf 10671497359)) (node (lf 4362543157) (lf 123156980039726) (lf 4362543157) (lf 4362543157)) (node (lf 14967038111) (lf 9076689904751377694788) (lf 14967038111) (lf 14967038111)) (lf 3539297)) (node (node (lf 118207768879239) (lf 8265105198911463276568) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115624304824) (lf 963875879145537600) (lf 106115624304824) (lf 106115624304824)) (lf 7584161865) (lf 864780749122306076))) (node (node (node (lf 1597587) (lf 963877535526600768) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 7379481342685233922078) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 122059348295822) (lf 90169885884436) (lf 122059348295822) (lf 122059348295822)) (lf 7047159865)) (node (node (lf 6198790635083801870468) (lf 756683907336044560) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1433647) (lf 8855401018067335692328) (lf 1433647) (lf 1433647)) (node (lf 5973385241) (lf 118760544075846) (lf 5973385241) (lf 5973385241)) (lf 3391789)) (node (node (lf 79724123619464) (lf 92369177608216) (lf 79724123619464) (lf 79724123619464)) (node (lf 499755) (lf 12080218164) (lf 499755) (lf 499755)) (lf 1990887) (lf 3416479)) (node (node (lf 84628054252196339615170568) (lf 7895963154052764991516) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 109964384813188) (lf 123151745450060) (lf 109964384813188) (lf 109964384813188)) (lf 1080992018976014504) (lf 10940039198))) (node (node (node (lf 11074117765) (lf 131954482479180) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 10603888670) (lf 57727112241189) (lf 57727112241189)) (node (lf 1513271052548505616) (lf 8560181044298291658772) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 1974497)) (node (node (lf 24740957921293) (lf 7379508356586416799760) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308920467) (lf 105564659515436) (lf 16308920467) (lf 16308920467)) (node (lf 761931) (lf 127554355527716) (lf 761931) (lf 761931)) (lf 3506497)) (node (node (lf 46731190509587) (lf 7895990173451506008088) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074925) (lf 1008905279020564532) (lf 4094074925) (lf 4094074925)) (lf 15906709733) (lf 79169937760272)) (node (node (lf 972878684850667656) (lf 7084360458003596869660) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1646665) (lf 127552476479496) (lf 1646665) (lf 1646665)) (lf 1080994218402152620) (lf 864783498371137576))) (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (node (lf 828755251310133384) (lf 963857187447865374) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 103367511432038939215151174) (lf 108862657576996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293449)) (node (node (lf 774704907479523466) (lf 8855337954478412857360) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 134702322573461) (lf 1008900880974053420) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241820701) (lf 118760409858116) (lf 6241820701) (lf 6241820701)) (lf 3424597)) (node (node (lf 702645114753925252) (lf 864774696976515096) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 532543) (lf 131954818023496) (lf 532543) (lf 532543)) (lf 7449927719) (lf 900827138058944536)) (node (node (lf 1288081174635470862) (lf 7896071240443822080028) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 128107668906183) (lf 8560117987306438590472) (lf 128107668906183) (lf 128107668906183)) (lf 7584194665) (lf 900815593925050414)))) (node (node (node (node (lf 1138821) (lf 14362632278) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 7895963155152276619294) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5167947789) (lf 101164465455116) (lf 5167947789) (lf 5167947789)) (lf 974951)) (node (node (lf 92919001325703) (lf 6641539514444890226704) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068532865973856010252) (lf 864783492532666408) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 53332287348821) (lf 108863999754296) (lf 53332287348821) (lf 53332287348821)) (lf 3359007)) (node (node (lf 11745222795) (lf 6641539518842936737816) (lf 11745222795) (lf 11745222795)) (node (lf 4362543145) (lf 864786791604420654) (lf 4362543145) (lf 4362543145)) (node (lf 1585320401457348696) (lf 9003056050843736145988) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309929)) (node (node (lf 7895918115861830975622) (lf 86871887822876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 680003) (lf 1008911876090396736) (lf 680003) (lf 680003)) (lf 132506789404873) (lf 107212853313564))) (node (node (node (lf 2483101701) (lf 109964249694280) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 8855220868584682405918) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770662473870) (lf 107762072190996) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1693417238545760312)) (node (node (lf 7379454317793767399558) (lf 7379472327789397770256) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11142328850567594852390) (lf 783720898263105580) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5973286937) (lf 134153707094086) (lf 5973286937) (lf 5973286937)) (lf 3457327)) (node (node (lf 9731948680) (lf 6420241640352802766872) (lf 9731948680) (lf 9731948680)) (node (lf 1414164371881738282) (lf 131953475846196) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1925315) (lf 3441023)) (node (node (lf 101715094462613) (lf 94568469331996) (lf 101715094462613) (lf 101715094462613)) (node (lf 1630279) (lf 76974940848136) (lf 1630279) (lf 1630279)) (lf 16040943819) (lf 900827138461597726))) (node (node (node (lf 13221798021) (lf 117660831105108) (lf 13221798021) (lf 13221798021)) (node (lf 31338833158153) (lf 7379562407478526738462) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430134419) (lf 118757322850326) (lf 14430134419) (lf 14430134419)) (lf 3195139)) (node (node (lf 42333143932933) (lf 105562780467216) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339638579221) (lf 117659287601196) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827037) (lf 8560181053094384680996) (lf 1827037) (lf 1827037)) (lf 3195205)) (node (node (lf 29139004465157) (lf 7084360455804573614104) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953559213) (lf 1080962874132299828) (lf 12953559213) (lf 12953559213)) (lf 15906676933) (lf 963877532305375248)) (node (node (lf 1279072875734867988) (lf 7896017197248293535772) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 5973286983) (lf 90169080578056) (lf 5973286983) (lf 5973286983)) (lf 7584210991) (lf 963877533915988008))) (node (node (node (lf 13355835527) (lf 684626313834856464) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468488) (lf 1008893184392724510) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119311441748119) (lf 134151425392676) (lf 119311441748119) (lf 119311441748119)) (lf 3244303)) (node (node (lf 25840603766799) (lf 963849490866536464) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 1080958476085788716) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810589) (lf 127556637229126) (lf 1810589) (lf 1810589)) (lf 3424599)) (node (node (lf 810733705035423876) (lf 900803493458673688) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12953575599) (lf 16107044940) (lf 12953575599) (lf 12953575599)) (lf 16040927463) (lf 107212584943640)) (node (node (lf 122058542669974) (lf 7896107269240841109532) (lf 122058542669974) (lf 122058542669974)) (node (lf 119310502109321) (lf 9076680864566774104072) (lf 119310502109321) (lf 119310502109321)) (lf 16175177961) (lf 1080959579020197934)))) (node (node (node (node (lf 1138823) (lf 15033720928) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 7084324430306089467934) (lf 125905692598437) (lf 125905692598437)) (node (lf 16040681671) (lf 130851414065166) (lf 16040681671) (lf 16040681671)) (lf 135805928259798)) (node (node (lf 110510650499205) (lf 711647911062257680) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739076749) (lf 900812289551695912) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510288983) (lf 130854232637496) (lf 6510288983) (lf 6510288983)) (lf 3522847)) (node (node (lf 11745353871) (lf 711652309108768792) (lf 11745353871) (lf 11745353871)) (node (lf 106115288703129) (lf 8855337970971087274030) (lf 106115288703129) (lf 106115288703129)) (node (lf 843877) (lf 8707908156658962727000) (lf 843877) (lf 843877)) (lf 3457393)) (node (node (lf 963857191810515078) (lf 711654508668895260) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1728707) (lf 8855446067257749012544) (lf 1728707) (lf 1728707)) (lf 132506789388457) (lf 1008895937198424092))) (node (node (node (lf 2483200005) (lf 10939433036) (lf 2483200005) (lf 2483200005)) (node (lf 783718705347707014) (lf 810734799445983262) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7584096333) (lf 101165002326036) (lf 7584096333) (lf 7584096333)) (lf 1941725)) (node (node (lf 11476770955) (lf 95667175669776) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 98967589650476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709622395033) (lf 129757942218856) (lf 123709622395033) (lf 123709622395033)) (lf 3359035)) (node (node (lf 10134659219) (lf 7895981166252251250712) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 7896071253637961613364) (lf 1564851) (lf 1564851)) (lf 8929278100447367282850) (lf 878285499884830736)) (node (node (lf 119309428007063) (lf 8264916049926136627228) (lf 119309428007063) (lf 119309428007063)) (node (lf 14430052551) (lf 81372987424776) (lf 14430052551) (lf 14430052551)) (lf 62129722466349) (lf 963859941058854942))) (node (node (node (lf 4764803079) (lf 131948912214083) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335525) (lf 8265006123018195828766) (lf 101716168335525) (lf 101716168335525)) (node (lf 102762974726248130400632900) (lf 7305793441184017317910) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293443)) (node (node (lf 95118293049483) (lf 117657408552976) (lf 95118293049483) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 864785692092792876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827019) (lf 127554489745446) (lf 1827019) (lf 1827019)) (lf 3211591)) (node (node (lf 86321931657363) (lf 105563317338136) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685058205) (lf 12885590080) (lf 12685058205) (lf 12685058205)) (lf 15369543845) (lf 756694357796782104)) (node (node (lf 121506572181645) (lf 109961632350236) (lf 121506572181645) (lf 121506572181645)) (node (lf 5973286981) (lf 6789149491433807593480) (lf 5973286981) (lf 5973286981)) (lf 16175194343) (lf 11543085091))) (node (node (node (lf 7305658333200028598407) (lf 6198808649475800924176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3020251147) (lf 7084324435803647606824) (lf 3020251147) (lf 3020251147)) (node (lf 119311441649815) (lf 127554489745446) (lf 119311441649815) (lf 119311441649815)) (lf 3162391)) (node (node (lf 9961448981879765196806) (lf 6346382606463792283672) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 9002857885867424759972) (lf 810743595539005486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510338079) (lf 130856380121176) (lf 6510338079) (lf 6510338079)) (lf 3490139)) (node (node (lf 17044108140551) (lf 8855337958876459368472) (lf 17044108140551) (lf 17044108140551)) (node (lf 1581121) (lf 123159664394326) (lf 1581121) (lf 1581121)) (lf 16577847527) (lf 1080971123154092056)) (node (node (lf 319523) (lf 1080949679992700956) (lf 319523) (lf 319523)) (node (lf 972888033719779464) (lf 8707836055084459556872) (lf 972888033719779464) (lf 972888033719779464)) (lf 16443662515) (lf 1080962874132037667)))) (node (node (node (node (lf 1204363) (lf 900827140743299136) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 7895981169550786134046) (lf 125906229502117) (lf 125906229502117)) (node (lf 14966907023) (lf 7305793436785970806798) (lf 14966907023) (lf 14966907023)) (lf 7986683961)) (node (node (lf 92919001391241) (lf 6420223621556246741008) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062944631225090188) (lf 1080956277062467624) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287332425) (lf 127556503011396) (lf 53332287332425) (lf 53332287332425)) (lf 3162407)) (node (node (lf 1140973581) (lf 8855148807692109463576) (lf 1140973581) (lf 1140973581)) (node (lf 105565532881048) (lf 1008901980485746734) (lf 105565532881048) (lf 105565532881048)) (lf 1990885) (lf 3449251)) (node (node (lf 48929945346069) (lf 6641584557038233780252) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926681079912863791333380) (lf 1008916274136907848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1080992019110461608) (lf 756694358199435294))) (node (node (node (lf 10000343173) (lf 117660831105100) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 8855247890182446678046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510157841) (lf 130851816718356) (lf 6510157841) (lf 6510157841)) (lf 210014640652350)) (node (node (lf 909820592747806859) (lf 783705505637187600) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1071961176664227982) (lf 810742496564248620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1008925627905540248) (lf 6789149506826970382372) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3375425)) (node (node (lf 14161207443) (lf 7084333434206809341976) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 900818887158333492) (lf 1548349) (lf 1548349)) (lf 7315693605) (lf 878297594512916496)) (node (node (lf 119309428007049) (lf 783712102170083356) (lf 119309428007049) (lf 119309428007049)) (node (lf 15503909063) (lf 101164197019656) (lf 15503909063) (lf 15503909063)) (lf 16175177957) (lf 1080950779504255006))) (node (node (node (lf 4764917767) (lf 5829855753602429288464) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160359) (lf 7896107270340352737310) (lf 128105521160359) (lf 128105521160359)) (node (lf 102762974726246480931749908) (lf 91270471270436) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3514795)) (node (node (lf 95118293049477) (lf 864770298393133072) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973740197) (lf 900814489111822380) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510321749) (lf 127555697705016) (lf 6510321749) (lf 6510321749)) (lf 3211601)) (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548445) (lf 13422395464) (lf 1548445) (lf 1548445)) (lf 7986815079) (lf 783715955561054232)) (node (node (lf 120958896808076) (lf 123155772080156) (lf 120958896808076) (lf 120958896808076)) (node (lf 7047159881) (lf 118756383326216) (lf 7047159881) (lf 7047159881)) (lf 1080995317913796782) (lf 1080958476085649452))) (node (node (node (lf 79791760533807327459983364) (lf 85771570872336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452171) (lf 7084333443002902364200) (lf 11745452171) (lf 11745452171)) (node (lf 135804116066455) (lf 1622086) (lf 135804116066455) (lf 135804116066455)) (lf 3424537)) (node (node (lf 87420906365063) (lf 7084252369413516525592) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424645268) (lf 105564793733166) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101321431) (lf 8560172056890246201400) (lf 15101321431) (lf 15101321431)) (lf 3408225)) (node (node (lf 87421443301523) (lf 1080947480969445400) (lf 87421443301523) (lf 87421443301523)) (node (lf 175926223028284) (lf 900825484228100160) (lf 175926223028284) (lf 175926223028284)) (lf 16577781927) (lf 810737553593761820)) (node (node (lf 1368227) (lf 8265105201110486532124) (lf 1368227) (lf 1368227)) (node (lf 1044953874296242312) (lf 78074720927756) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 2007157) (lf 13087801408))))) (node (node (node (node (node (lf 155659) (lf 1335380) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 7084306415907579953182) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663115) (lf 129751768203276) (lf 1663115) (lf 1663115)) (lf 134706416615604)) (node (node (lf 84122371432583) (lf 8264843985735028801552) (lf 84122371432583) (lf 84122371432583)) (node (lf 11068316684945203691532) (lf 11274911784) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 9076798002144061472918) (lf 1998964) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473693)) (node (node (lf 11745239183) (lf 8264843990133075312664) (lf 11745239183) (lf 11745239183)) (node (lf 31339638497305) (lf 131953073193006) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826975) (lf 8560262135479863541828) (lf 1826975) (lf 1826975)) (lf 3195235)) (node (node (lf 118208171532435) (lf 6198817663272125448220) (lf 118208171532435) (lf 118208171532435)) (node (lf 565315) (lf 1008911876090331200) (lf 565315) (lf 565315)) (lf 7584161833) (lf 878307490923020316))) (node (node (node (lf 7158066364012550996100) (lf 1080969474624847936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 783713201681711134) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130855441318030) (lf 91269397528596) (lf 130855441318030) (lf 130855441318030)) (lf 1693418338862825560)) (node (node (lf 7379382255801213173892) (lf 6641602564839673528336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049810471) (lf 8855446054063609479208) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510288969) (lf 127556637229126) (lf 6510288969) (lf 6510288969)) (lf 3440941)) (node (node (lf 79724123619464) (lf 7084306412609045069848) (lf 79724123619464) (lf 79724123619464)) (node (lf 516147) (lf 12080283700) (lf 516147) (lf 516147)) (lf 1892547) (lf 3359103)) (node (node (lf 10330573028832560988168) (lf 8264898035527627112476) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1026930679425286276) (lf 131948912214092) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7449976939) (lf 13087522846))) (node (node (node (lf 13221601413) (lf 117653516222499) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174537) (lf 117658348077086) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728595) (lf 8707908119275567382548) (lf 1728595) (lf 1728595)) (lf 1974465)) (node (node (lf 42333143965709) (lf 810727102864588816) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089970077883973778) (lf 109962706092076) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 778323) (lf 8560118002699601379364) (lf 778323) (lf 778323)) (lf 3522881)) (node (node (lf 29139004497941) (lf 8264925054926368129048) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074909) (lf 1080962874132234292) (lf 4094074909) (lf 4094074909)) (lf 16443580645) (lf 89619861962768)) (node (node (lf 972878684850651272) (lf 7379508363183486566428) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4899528773) (lf 129751499767816) (lf 4899528773) (lf 4899528773)) (lf 1957999) (lf 900827139132686376))) (node (node (node (lf 13355786375) (lf 7084234350616960499728) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468516) (lf 1008893184392658974) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 103366625961301253300994070) (lf 118758262374436) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3326217)) (node (node (lf 774704907278172292) (lf 79170474967056) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103916265447589) (lf 1080958476085723180) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241755165) (lf 127556503011396) (lf 6241755165) (lf 6241755165)) (lf 3490133)) (node (node (lf 810733705035423890) (lf 7896071238244798824472) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228243487) (lf 688204) (lf 4228243487) (lf 4228243487)) (lf 7986798663) (lf 89620398833688)) (node (node (lf 105014031999119) (lf 8265006121918684200988) (lf 105014031999119) (lf 105014031999119)) (node (lf 119310502125705) (lf 7969876220142187741192) (lf 119310502125705) (lf 119310502125705)) (lf 1657386792662171752) (lf 95668450983982)))) (node (node (node (node (lf 1204357) (lf 14362001475) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 8855193846986918133790) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315496973) (lf 118756651761676) (lf 7315496973) (lf 7315496973)) (lf 974935)) (node (node (lf 110511187370119) (lf 86871082516496) (lf 110511187370119) (lf 110511187370119)) (node (lf 95119232770189) (lf 864783493069537320) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973401685) (lf 118759604551736) (lf 5973401685) (lf 5973401685)) (lf 3408159)) (node (node (lf 96217938911367) (lf 86871619387416) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362543129) (lf 7896071250339426730030) (lf 4362543129) (lf 4362543129)) (node (lf 15101321433) (lf 9076843027138708570180) (lf 15101321433) (lf 15101321433)) (lf 3342697)) (node (node (lf 963857191877664914) (lf 7084261378811794538524) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1614019) (lf 1080969471202066496) (lf 1614019) (lf 1614019)) (lf 132506789404841) (lf 89620667334684))) (node (node (node (lf 4630585349) (lf 963880284506996808) (lf 4630585349) (lf 4630585349)) (node (lf 10847144904496058220550) (lf 98966650126366) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6510190665) (lf 108861583835156) (lf 6510190665) (lf 6510190665)) (lf 2007277)) (node (node (lf 7379454317793767399556) (lf 774698305845559312) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11142328850567594852366) (lf 783720898799976492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709622509769) (lf 127557845188696) (lf 123709622509769) (lf 123709622509769)) (lf 3391797)) (node (node (lf 9731932296) (lf 6641602569237720039448) (lf 9731932296) (lf 9731932296)) (node (lf 1564861) (lf 7379562419573154644020) (lf 1564861) (lf 1564861)) (lf 1925283) (lf 3473791)) (node (node (lf 119307280507029) (lf 7379472334386467536924) (lf 119307280507029) (lf 119307280507029)) (node (lf 12027736550504451858498) (lf 76974940848136) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16040943787) (lf 107212987531294))) (node (node (node (lf 7231862348606289805445) (lf 123156241842260) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999397) (lf 864777994974527518) (lf 57728185999397) (lf 57728185999397)) (node (lf 16309182611) (lf 129752439291926) (lf 16309182611) (lf 16309182611)) (lf 3219847)) (node (node (lf 42334217805837) (lf 109960827043856) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140480991253) (lf 123156845821996) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810643) (lf 101166210285606) (lf 1810643) (lf 1810643)) (lf 3227973)) (node (node (lf 46731190509573) (lf 7379508360984463310872) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953559197) (lf 8855401024664405458996) (lf 12953559197) (lf 12953559197)) (lf 15906676901) (lf 1080971122617221136)) (node (node (lf 1279072875734867980) (lf 8264952078723155656732) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 7047028807) (lf 6789140484234552836104) (lf 7047028807) (lf 7047028807)) (lf 7449960495) (lf 1080956280485314600))) (node (node (node (lf 11208417415) (lf 7895891089861657165840) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962452104) (lf 1080950779504394270) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 122610110881991) (lf 1359910) (lf 122610110881991) (lf 122610110881991)) (lf 3260687)) (node (node (lf 25840603750411) (lf 1008885487811330064) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702591025301) (lf 8855401020266358947884) (lf 134702591025301) (lf 134702591025301)) (node (lf 1826911) (lf 129755660517446) (lf 1826911) (lf 1826911)) (lf 3490135)) (node (node (lf 1237015) (lf 900803493995544600) (lf 1237015) (lf 1237015)) (node (lf 12953575583) (lf 14362001492) (lf 12953575583) (lf 12953575583)) (lf 16577798375) (lf 963877532842246168)) (node (node (lf 122058542669966) (lf 85767544733724) (lf 122058542669966) (lf 122058542669966)) (node (lf 128106595131529) (lf 8707754990291166740488) (lf 128106595131529) (lf 128106595131529)) (lf 132507124990184) (lf 12080930868)))) (node (node (node (node (lf 1204359) (lf 15033172035) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 7379472335485979164702) (lf 99517145063557) (lf 99517145063557)) (node (lf 13624729743) (lf 107761669537806) (lf 13624729743) (lf 13624729743)) (lf 16577773782)) (node (node (lf 92919001325701) (lf 711647911599128592) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304812884109) (lf 8265042157312772997160) (lf 130304812884109) (lf 130304812884109)) (node (lf 53332287348761) (lf 134152767569976) (lf 53332287348761) (lf 53332287348761)) (lf 3178789)) (node (node (lf 6420178585566483398790) (lf 711652309645639704) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973658265) (lf 95663149383726) (lf 101716973658265) (lf 101716973658265)) (lf 106994141370981130044981282) (lf 3482023)) (node (node (lf 1253401) (lf 7895918118056491204636) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 109956800544840) (lf 46734412161093) (lf 46734412161093)) (lf 128108474212521) (lf 1008892084880957468))) (node (node (node (lf 4630683653) (lf 5637767235) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583082487970) (lf 810734799982854174) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 6510190609) (lf 107762072190996) (lf 6510190609) (lf 6510190609)) (lf 1941693)) (node (node (lf 13624254603) (lf 7084333429808762830864) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 7084360466799689891884) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159866687688) (lf 134155988795496) (lf 123159866687688) (lf 123159866687688)) (lf 3391803)) (node (node (lf 12013707411) (lf 8264916047727113371672) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 8265006135112823734324) (lf 1564843) (lf 1564843)) (lf 7047258181) (lf 878287698908119056)) (node (node (lf 101715094446217) (lf 8855211860285916020764) (lf 101715094446217) (lf 101715094446217)) (node (lf 15503794375) (lf 90169080578056) (lf 15503794375) (lf 15503794375)) (lf 16175177963) (lf 963877533244899358))) (node (node (node (lf 1543626759) (lf 1008923970718318659) (lf 1543626759) (lf 1543626759)) (node (lf 92919941079177) (lf 8855301933377975222302) (lf 92919941079177) (lf 92919941079177)) (node (lf 102762089264516544363790356) (lf 8560172038198548529174) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3350935)) (node (node (lf 86321394720901) (lf 123154966773776) (lf 86321394720901) (lf 86321394720901)) (node (lf 93091568025198314593337380) (lf 7896071249239915102252) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728715) (lf 8560118003799113007142) (lf 1728715) (lf 1728715)) (lf 3391821)) (node (node (lf 99516071190675) (lf 109961363914776) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548469) (lf 117660629778496) (lf 1548469) (lf 1548469)) (lf 9003074085041038983332) (lf 774702701744513048)) (node (node (lf 103364630315148) (lf 10469605404) (lf 103364630315148) (lf 103364630315148)) (node (lf 7047028805) (lf 8560036922513145774088) (lf 7047028805) (lf 7047028805)) (lf 16175194287) (lf 11544059948))) (node (node (node (lf 1122313) (lf 6346382602065745772560) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 774711499985092648) (lf 11745468587) (lf 11745468587)) (node (lf 135804250415255) (lf 134151559610406) (lf 135804250415255) (lf 135804250415255)) (lf 3277079)) (node (node (lf 87420906365067) (lf 6420169582758764707864) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759956) (lf 810743596075876398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778327) (lf 129757942218856) (lf 778327) (lf 778327)) (lf 3539291)) (node (node (lf 47830836387863) (lf 83568521478168) (lf 47830836387863) (lf 47830836387863)) (node (lf 1441187619047702584) (lf 131955757547606) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040911047) (lf 878288799225069596)) (node (node (lf 352291) (lf 963856087936303132) (lf 352291) (lf 352291)) (node (lf 1044945627757707400) (lf 8707908112678497615880) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577880243) (lf 1080962874132160564)))) (node (node (node (node (lf 1335435) (lf 105564055633984) (lf 1335435) (lf 1335435)) (node (lf 6641602578041397330052) (lf 8855211861385427648542) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16040648847) (lf 8560172033800502018062) (lf 16040648847) (lf 16040648847)) (lf 7852597337)) (node (node (lf 110511187435657) (lf 92368640737296) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763674252) (lf 963862685006069800) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510288981) (lf 129755526299716) (lf 6510288981) (lf 6510288981)) (lf 3227943)) (node (node (lf 1140973577) (lf 6346436649659320827928) (lf 1140973577) (lf 1140973577)) (node (lf 105565532782744) (lf 1080959575597416494) (lf 105565532782744) (lf 105565532782744)) (lf 1876163) (lf 3539321)) (node (node (lf 31337759301641) (lf 92369446043676) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681115941660810297348) (lf 1080973869248577608) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8855486620552901755048) (lf 878296495940796446))) (node (node (node (lf 11074084997) (lf 123156241842252) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 105563719991326) (lf 1384489) (lf 1384489)) (node (lf 7583899665) (lf 7969822183543728963604) (lf 7583899665) (lf 7583899665)) (lf 210014640521278)) (node (node (lf 1155085) (lf 8855220860888101011472) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 7896017206044386557996) (lf 1466419) (lf 1466419)) (node (lf 123159866572952) (lf 8560036937906308562980) (lf 123159866572952) (lf 123159866572952)) (lf 3408193)) (node (node (lf 945853788350218387) (lf 7379481339386699038744) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362575925) (lf 8855337974269622157364) (lf 4362575925) (lf 4362575925)) (lf 7852564549) (lf 10939924496)) (node (node (lf 828746454143238280) (lf 783712102706954268) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14430036103) (lf 107761266884616) (lf 14430036103) (lf 14430036103)) (lf 132507057823917) (lf 1080971123556745246))) (node (node (node (lf 4765048839) (lf 6346364587667236257808) (lf 4765048839) (lf 4765048839)) (node (lf 101716168319113) (lf 8265042151815214858270) (lf 101716168319113) (lf 101716168319113)) (node (lf 102762974726248130400518164) (lf 1343524) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3547567)) (node (node (lf 6346382602072256233604) (lf 864770298930003984) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973740181) (lf 8855337969871575646252) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510321741) (lf 129754720993336) (lf 6510321741) (lf 6510321741)) (lf 3244369)) (node (node (lf 99516071190661) (lf 131951596797976) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564735) (lf 13422461000) (lf 1564735) (lf 1564735)) (lf 7047274567) (lf 10939990040)) (node (node (lf 990895282651824268) (lf 131951865233436) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5973286921) (lf 127552476479496) (lf 5973286921) (lf 5973286921)) (lf 1974385) (lf 11677319203))) (node (node (node (lf 79791760605864921497911300) (lf 7084252365015470014480) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15772016811) (lf 7084360464600666636328) (lf 15772016811) (lf 15772016811)) (node (lf 9076798002144061571270) (lf 1769560) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3490073)) (node (node (lf 96216999387271) (lf 7379400274593406222360) (lf 96216999387271) (lf 96216999387271)) (node (lf 1515577) (lf 11677564974) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 9002893914660080746552) (lf 1843423) (lf 1843423)) (lf 3440993)) (node (node (lf 118207768879251) (lf 963853888913047576) (lf 118207768879251) (lf 118207768879251)) (node (lf 175926223028280) (lf 7896107289032050409536) (lf 175926223028280) (lf 175926223028280)) (lf 15503777959) (lf 10940022812)) (node (node (lf 1400995) (lf 8855401011470265925660) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 1146892) (lf 1663051) (lf 1663051)) (lf 7852679253) (lf 13423108168))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 688195) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608610) (lf 7379454321087469649950) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5167996997) (lf 90169349013516) (lf 5167996997) (lf 5167996997)) (lf 2023543)) (node (node (lf 92918464454791) (lf 8855139796094808195088) (lf 92918464454791) (lf 92918464454791)) (node (lf 11068532857727317475340) (lf 117659019165736) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9076798001593970114710) (lf 2015350) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490077)) (node (node (lf 96217938911371) (lf 6346391613663047041048) (lf 96217938911371) (lf 96217938911371)) (node (lf 3825639465) (lf 7379562416274619760686) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 8707908145663846449220) (lf 1843297) (lf 1843297)) (lf 3309923)) (node (node (lf 118208171532423) (lf 6346391615862070296604) (lf 118208171532423) (lf 118208171532423)) (node (lf 581699) (lf 1080969471202000960) (lf 581699) (lf 581699)) (lf 7047028777) (lf 900827138327379996))) (node (node (node (lf 1089541) (lf 109964249628744) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 7895990176750040891422) (lf 1368103) (lf 1368103)) (node (lf 130856783528078) (lf 1212436) (lf 130856783528078) (lf 130856783528078)) (lf 1693418338862694456)) (node (node (lf 7379454313395251101828) (lf 94567664025616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049777679) (lf 6641611587432091074604) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332287234073) (lf 129755660517446) (lf 53332287234073) (lf 53332287234073)) (lf 3457325)) (node (node (lf 79724123619464) (lf 7379454317788934766616) (lf 79724123619464) (lf 79724123619464)) (node (lf 516139) (lf 117659824472116) (lf 516139) (lf 516139)) (lf 1892515) (lf 3383707)) (node (node (lf 10330573028832560971784) (lf 6420241642551826022428) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1026930679425286276) (lf 1008923970718318676) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040960235) (lf 864777994168983582))) (node (node (node (lf 11074183301) (lf 117658683621460) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999399) (lf 123155906297886) (lf 57728185999399) (lf 57728185999399)) (node (lf 5839167571) (lf 1228822) (lf 5839167571) (lf 5839167571)) (lf 1843393)) (node (node (lf 42334217707533) (lf 810727103401459728) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 11543347244) (lf 1482805) (lf 1482805)) (node (lf 680011) (lf 7305793448880598712356) (lf 680011) (lf 680011)) (lf 3547567)) (node (node (lf 46731190542357) (lf 8855220865286147522584) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 963869282075836468) (lf 4094009373) (lf 4094009373)) (lf 15638241477) (lf 107212048007184)) (node (node (lf 1286173) (lf 810733699934355484) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 134149546344456) (lf 57729259987013) (lf 57729259987013)) (lf 7584211051) (lf 107213658619944))) (node (node (node (lf 10134610055) (lf 7379382255796850196496) (lf 10134610055) (lf 10134610055)) (node (lf 1044928033423917192) (lf 1080950779504328734) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 103367511432038939215151126) (lf 127554355527716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162383)) (node (node (lf 774704907479523460) (lf 1008885487811264528) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103916265447573) (lf 963864884029325356) (lf 103916265447573) (lf 103916265447573)) (node (lf 1843421) (lf 129755526299716) (lf 1843421) (lf 1843421)) (lf 3539285)) (node (node (lf 810731505810817156) (lf 8265006119719660945432) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516143) (lf 14362001484) (lf 516143) (lf 516143)) (lf 7986798631) (lf 107212584878104)) (node (node (lf 104464276177038) (lf 900805692481929244) (lf 104464276177038) (lf 104464276177038)) (node (lf 128106595147913) (lf 8560172030501967134728) (lf 128106595147913) (lf 128106595147913)) (lf 16175194349) (lf 107214061273134)))) (node (node (node (node (lf 1335429) (lf 14362894422) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 6641602572536254922782) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551661581) (lf 127552744914956) (lf 59928551661581) (lf 59928551661581)) (lf 16577872102)) (node (node (lf 84122371432581) (lf 7084261372214724771856) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125925) (lf 7896071247040891846696) (lf 130303739125925) (lf 130303739125925)) (node (lf 48934106603545) (lf 127555697705016) (lf 48934106603545) (lf 48934106603545)) (lf 3440927)) (node (node (lf 10671480967) (lf 7084261376612771282968) (lf 10671480967) (lf 10671480967)) (node (lf 3825541145) (lf 8265006131814288850990) (lf 3825541145) (lf 3825541145)) (node (lf 15101305049) (lf 8707908146763358076998) (lf 15101305049) (lf 15101305049)) (lf 3285391)) (node (node (lf 963853893275631750) (lf 7379409283991684235292) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1630403) (lf 8265105220901695832128) (lf 1630403) (lf 1630403)) (lf 128108608430249) (lf 85767544659996))) (node (node (node (lf 1409392645) (lf 1080973869248479299) (lf 1409392645) (lf 1409392645)) (node (lf 96218610196615) (lf 7084360459103108497438) (lf 96218610196615) (lf 96218610196615)) (node (lf 7583932489) (lf 127553281785876) (lf 7583932489) (lf 7583932489)) (lf 2007261)) (node (node (lf 1006739467) (lf 774698306382430224) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971407) (lf 7895990184446622285868) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709622509721) (lf 134154915053656) (lf 123709622509721) (lf 123709622509721)) (lf 3424565)) (node (node (lf 1204243) (lf 94568200896536) (lf 1204243) (lf 1204243)) (node (lf 1548467) (lf 864790089602433076) (lf 1548467) (lf 1548467)) (lf 1990851) (lf 3506559)) (node (node (lf 101715094462601) (lf 774704902915325980) (lf 101715094462601) (lf 101715094462601)) (node (lf 12027736542807803314182) (lf 78074452492296) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1071986469458493610) (lf 86867056287774))) (node (node (node (lf 1543577607) (lf 123151745450051) (lf 1543577607) (lf 1543577607)) (node (lf 57727112224777) (lf 864777995511398430) (lf 57727112224777) (lf 57727112224777)) (node (lf 1089988771729391762) (lf 101165136543766) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3227907)) (node (node (lf 86321394720907) (lf 9664299024) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638464533) (lf 131952938975276) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 107763280150566) (lf 1810635) (lf 1810635)) (lf 3342661)) (node (node (lf 46732801187861) (lf 810731500911099928) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581245) (lf 109964048269376) (lf 1581245) (lf 1581245)) (lf 16443547845) (lf 734172511369134104)) (node (node (lf 10478164998020038557708) (lf 8855247889082935050268) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4899528713) (lf 8560027915313891016712) (lf 4899528713) (lf 4899528713)) (lf 13503521126143666995246) (lf 783720904101576748))) (node (node (node (lf 13355901063) (lf 8855121781696298680336) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 8265105202209998159902) (lf 1400875) (lf 1400875)) (node (lf 135804653084887) (lf 101166210285606) (lf 135804653084887) (lf 135804653084887)) (lf 3326223)) (node (node (lf 25840603750407) (lf 5829873772398985314328) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322458773) (lf 98967723868206) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510338135) (lf 130855172161606) (lf 6510338135) (lf 6510338135)) (lf 3359067)) (node (node (lf 17044108140563) (lf 7896107267041817853976) (lf 17044108140563) (lf 17044108140563)) (node (lf 12819226783) (lf 15033172052) (lf 12819226783) (lf 12819226783)) (lf 15638257863) (lf 1008889885857701912)) (node (node (lf 999903581552427150) (lf 963856087936237596) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 128107668906121) (lf 9076689871766028861448) (lf 128107668906121) (lf 128107668906121)) (lf 16577896691) (lf 1008905279020367907)))) (node (node (node (node (lf 1335431) (lf 15033983072) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 774706002426953758) (lf 125906229469349) (lf 125906229469349)) (node (lf 16040681615) (lf 118756785979406) (lf 16040681615) (lf 16040681615)) (lf 7986913385)) (node (node (lf 110511187370117) (lf 8855148803294062952464) (lf 110511187370117) (lf 110511187370117)) (node (lf 846771849111306380) (lf 8855337967672552390696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5973401673) (lf 108864805060676) (lf 5973401673) (lf 5973401673)) (lf 3195173)) (node (node (lf 1187857) (lf 7895918115857467949080) (lf 1187857) (lf 1187857)) (node (lf 106115288604825) (lf 1080959575597350958) (lf 106115288604825) (lf 106115288604825)) (lf 1892581) (lf 3252619)) (node (node (lf 13745439023113) (lf 8264852999531353325596) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 1080973869248512072) (lf 55531042086981) (lf 55531042086981)) (lf 132506789159081) (lf 1080953531236483100))) (node (node (node (lf 4630814725) (lf 13086916684) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 7896017198347805163550) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7583932433) (lf 127553281785876) (lf 7583932433) (lf 7583932433)) (lf 134156258083004)) (node (node (lf 11476787339) (lf 7379481334988652527632) (lf 11476787339) (lf 11476787339)) (node (lf 1071952929991475342) (lf 7379508371979579588652) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123159866687640) (lf 135256305746036) (lf 123159866687640) (lf 123159866687640)) (lf 3473723)) (node (node (lf 14161191059) (lf 6641611576436974796824) (lf 14161191059) (lf 14161191059)) (node (lf 1466539) (lf 8855301945472603127860) (lf 1466539) (lf 1466539)) (lf 7047258149) (lf 878288798419763216)) (node (node (lf 119307280490633) (lf 95667980976156) (lf 119307280490633) (lf 119307280490633)) (node (lf 13490512007) (lf 91268592222216) (lf 13490512007) (lf 13490512007)) (lf 132507057873069) (lf 1008893184392585246))) (node (node (node (lf 2617368583) (lf 1080981571400237142) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402149) (lf 900806791993557022) (lf 128104447402149) (lf 128104447402149)) (node (lf 102762974726248130400632852) (lf 8560181045397803286550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3449251)) (node (node (lf 95117487743109) (lf 131951059927056) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593337364) (lf 8265006130714777223212) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122060556353738) (lf 107764488110136) (lf 122060556353738) (lf 122060556353738)) (lf 3457357)) (node (node (lf 99516339626131) (lf 10201169944) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992669) (lf 123158187999296) (lf 12684992669) (lf 12684992669)) (lf 1892455) (lf 774708756306296856)) (node (node (lf 120956816359564) (lf 10469670940) (lf 120956816359564) (lf 120956816359564)) (node (lf 4899512329) (lf 101164197019656) (lf 4899512329) (lf 4899512329)) (lf 16040943791) (lf 900827139401121836))) (node (node (node (lf 22541666230281) (lf 6420169578360718196752) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611234443) (lf 7895981175048344272936) (lf 11611234443) (lf 11611234443)) (node (lf 118211661586583) (lf 1507384) (lf 118211661586583) (lf 118211661586583)) (lf 3375385)) (node (node (lf 96216999387275) (lf 6641530511643681980440) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002839869819446395028) (lf 7896017207143898185774) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376054815) (lf 130857453863016) (lf 6376054815) (lf 6376054815)) (lf 3318163)) (node (node (lf 47830433718279) (lf 963853888912982040) (lf 47830433718279) (lf 47830433718279)) (node (lf 1441187619047702584) (lf 131956428636256) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040911015) (lf 774708756574732316)) (node (node (lf 417827) (lf 1008892084881096732) (lf 417827) (lf 417827)) (node (lf 8560262138234951729288) (lf 9076842994153359736840) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16309182643) (lf 12886237248)))) (node (node (node (node (lf 1597579) (lf 107215269232704) (lf 1597579) (lf 1597579)) (node (lf 8412526040113757855906) (lf 95668115193886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16040845455) (lf 8560181040999756775438) (lf 16040845455) (lf 16040845455)) (lf 7852597305)) (node (node (lf 110512261177481) (lf 7084306408210998558736) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707709974640019669132) (lf 1008898681950863400) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287332377) (lf 130855037943876) (lf 53332287332377) (lf 53332287332377)) (lf 3326247)) (node (node (lf 1140957193) (lf 6420223625954293252120) (lf 1140957193) (lf 1140957193)) (node (lf 864792845361676440) (lf 105565196386356) (lf 864792845361676440) (lf 864792845361676440)) (lf 1876131) (lf 3187075)) (node (node (lf 10330573011789929414664) (lf 7379454319987958022172) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125907571875973) (lf 8855446071655795523656) (lf 125907571875973) (lf 125907571875973)) (lf 1049465172316979368) (lf 783715955963707422))) (node (node (node (lf 13221568645) (lf 123151745384515) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174565) (lf 109961766567966) (lf 31338833174565) (lf 31338833174565)) (node (lf 7584096273) (lf 7305793440084505690132) (lf 7584096273) (lf 7584096273)) (lf 210014103650366)) (node (node (lf 24740957888523) (lf 98965710602256) (lf 24740957888523) (lf 24740957888523)) (node (lf 12148170899) (lf 8264952087519248678956) (lf 12148170899) (lf 12148170899)) (node (lf 778333) (lf 101166076067876) (lf 778333) (lf 778333)) (lf 3440961)) (node (node (lf 1220629) (lf 783709903146827800) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 98961684267060) (lf 4362575917) (lf 4362575917)) (lf 7852564517) (lf 878307490117713936)) (node (node (lf 972861642219094152) (lf 7895990175650529263644) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15503777927) (lf 108860778528776) (lf 15503777927) (lf 15503777927)) (lf 16175177901) (lf 783718705078321192))) (node (node (node (lf 9597689991) (lf 6420151563962208682000) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 8855337962174994251806) (lf 128104447385737) (lf 128104447385737)) (node (lf 1761367) (lf 101166076067876) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 702640716170477700) (lf 900799095412162576) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702591025331) (lf 94563637755948) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510321693) (lf 130854232637496) (lf 6510321693) (lf 6510321693)) (lf 3375445)) (node (node (lf 99516339626117) (lf 7379562404179991855128) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362592303) (lf 117661166649416) (lf 4362592303) (lf 4362592303)) (lf 7047274535) (lf 10201096216)) (node (node (lf 1302559) (lf 864776895462899740) (lf 1302559) (lf 1302559)) (node (lf 7047028745) (lf 130851011411976) (lf 7047028745) (lf 7047028745)) (lf 7584211053) (lf 11678277678))) (node (node (node (lf 79791760605869319544422404) (lf 7379400270195359711248) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633859947400709554314) (lf 810740297540993064) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8191327264458147414166) (lf 1900648) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375389)) (node (node (lf 9731956871) (lf 702645109854011416) (lf 9731956871) (lf 9731956871)) (node (lf 35737953542185) (lf 11677630510) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101321375) (lf 8707755023276515573828) (lf 15101321375) (lf 15101321375)) (lf 3490145)) (node (node (lf 87421443301511) (lf 1008889885857841176) (lf 87421443301511) (lf 87421443301511)) (node (lf 175926223011896) (lf 8265042170506912530496) (lf 175926223011896) (lf 175926223011896)) (lf 9076870068535266164902) (lf 10469531676)) (node (node (lf 1466531) (lf 6346436652957855711262) (lf 1466531) (lf 1466531)) (node (lf 7181279307) (lf 101164465455116) (lf 7181279307) (lf 7181279307)) (lf 7852433461) (lf 13422362691))))) (node (node (node (node (node (lf 1106053) (lf 1597524) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 756691603917439006) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7315497029) (lf 91268860657676) (lf 7315497029) (lf 7315497029)) (lf 974963)) (node (node (lf 110510650499207) (lf 6346391609265000529936) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068532865973856059404) (lf 123156577386536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1777753) (lf 107764488110136) (lf 1777753) (lf 1777753)) (lf 3522845)) (node (node (lf 10671480971) (lf 6420178589958019465240) (lf 10671480971) (lf 10671480971)) (node (lf 3825639449) (lf 864786791067549742) (lf 3825639449) (lf 3825639449)) (node (lf 6510338137) (lf 8781695121958818873412) (lf 6510338137) (lf 6510338137)) (lf 3211625)) (node (node (lf 711652314142883974) (lf 6641539521041959993372) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 614467) (lf 963875879145603136) (lf 614467) (lf 614467)) (lf 108807456308923179341512744) (lf 89620667269148))) (node (node (node (lf 872488965) (lf 109962102210632) (lf 872488965) (lf 872488965)) (node (lf 10846892702916925472774) (lf 8264925058224903012382) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 130856783495310) (lf 101165002326036) (lf 130856783495310) (lf 130856783495310)) (lf 1693418338057388088)) (node (node (lf 7379454317793297612932) (lf 7084324422609508073488) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142112669538808283150) (lf 95669054717996) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510288921) (lf 130855172161606) (lf 6510288921) (lf 6510288921)) (lf 3359023)) (node (node (lf 9731948684) (lf 8264898033328603856920) (lf 9731948684) (lf 9731948684)) (node (lf 417835) (lf 123157382692916) (lf 417835) (lf 417835)) (lf 1990891) (lf 3408255)) (node (node (lf 84122774184073) (lf 6641602571436743295004) (lf 84122774184073) (lf 84122774184073)) (node (lf 125357547602052) (lf 1080981565829988436) (lf 125357547602052) (lf 125357547602052)) (lf 15906726059) (lf 878307491057238046))) (node (node (node (lf 13221666949) (lf 117653516222531) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 131951999451166) (lf 57727112241161) (lf 57727112241161)) (node (lf 16309215443) (lf 101165136543766) (lf 16309215443) (lf 16309215443)) (lf 16107962560)) (node (node (lf 24740957888517) (lf 8264952072126085890064) (lf 24740957888517) (lf 24740957888517)) (node (lf 31339638579237) (lf 11543412780) (lf 31339638579237) (lf 31339638579237)) (node (lf 1558297154291384394) (lf 8560172045895129923620) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3178821)) (node (node (lf 46732801155093) (lf 98966247473176) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953559221) (lf 1008905279020630068) (lf 12953559221) (lf 12953559221)) (lf 15638241445) (lf 107212048072720)) (node (node (lf 1279072873654419468) (lf 810733700471226396) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 40136939708425) (lf 6125057697579801018376) (lf 40136939708425) (lf 40136939708425)) (lf 7584211047) (lf 92369916166184))) (node (node (node (lf 11208351879) (lf 684626313297985552) (lf 11208351879) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 963857187447930910) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119311441748167) (lf 129753378816036) (lf 119311441748167) (lf 119311441748167)) (lf 3211535)) (node (node (lf 1171471) (lf 1080943082922934288) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 1008900880974118956) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101304989) (lf 130855037943876) (lf 15101304989) (lf 15101304989)) (lf 3359063)) (node (node (lf 810733704834072708) (lf 8855301930079440338968) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516127) (lf 15033172044) (lf 516127) (lf 516127)) (lf 6912794663) (lf 83568521404440)) (node (node (lf 122056462221454) (lf 900805693018800156) (lf 122056462221454) (lf 122056462221454)) (node (lf 128107668906181) (lf 8707745983091911983112) (lf 128107668906181) (lf 128107668906181)) (lf 16175194345) (lf 1008901984982138926)))) (node (node (node (node (lf 1597573) (lf 15033172003) (lf 1597573) (lf 1597573)) (node (lf 95119098552453) (lf 94568603549726) (lf 95119098552453) (lf 95119098552453)) (node (lf 100344827939107644646129676) (lf 1163278) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16577872086)) (node (node (lf 92918464454789) (lf 7379409277394614468624) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739125901) (lf 8265006128515753967656) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287348809) (lf 129754720993336) (lf 53332287348809) (lf 53332287348809)) (lf 3490079)) (node (node (lf 11745222791) (lf 7379409281792660979736) (lf 11745222791) (lf 11745222791)) (node (lf 106115288703145) (lf 900815588623450158) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709958095064) (lf 9003056051943247773766) (lf 123709958095064) (lf 123709958095064)) (lf 3342703)) (node (node (lf 963857191877664902) (lf 711654508132024348) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1663171) (lf 8855401031261475225664) (lf 1663171) (lf 1663171)) (lf 132506789388489) (lf 963859940924637212))) (node (node (node (lf 4630618117) (lf 1080973874818842696) (lf 4630618117) (lf 4630618117)) (node (lf 127004935774343) (lf 7379508364282998194206) (lf 127004935774343) (lf 127004935774343)) (node (lf 5167980561) (lf 129752305074196) (lf 5167980561) (lf 5167980561)) (lf 2007229)) (node (node (lf 9597722763) (lf 8855211853688846254096) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 8264925065921484406828) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441666201) (lf 135254426697816) (lf 119311441666201) (lf 119311441666201)) (lf 3522869)) (node (node (lf 1543675923) (lf 774702703892070424) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 864790090139303988) (lf 1548459) (lf 1548459)) (lf 1990819) (lf 3539327)) (node (node (lf 119307280507017) (lf 7895981168451274506268) (lf 119307280507017) (lf 119307280507017)) (node (lf 98531217821732469624815622) (lf 81372987424776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941613) (lf 107212987596830))) (node (node (node (lf 2617319431) (lf 131948912214051) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 7896071241543333707806) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135043605) (lf 130851950936086) (lf 64327135043605) (lf 64327135043605)) (lf 3260675)) (node (node (lf 95117487743115) (lf 9664364560) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987297813) (lf 864785691555921964) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 118758396592166) (lf 1827027) (lf 1827027)) (lf 3162439)) (node (node (lf 83418980840614172431630340) (lf 7896017195049270280216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685058221) (lf 12885524544) (lf 12685058221) (lf 12685058221)) (lf 16443547813) (lf 878288798956634136)) (node (node (lf 103914386137229) (lf 105563585773596) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259986953) (lf 91268592222216) (lf 57729259986953) (lf 57729259986953)) (lf 16175194347) (lf 810742501865848876))) (node (node (node (lf 13356032135) (lf 5829873768000938803216) (lf 13356032135) (lf 13356032135)) (node (lf 3154485291) (lf 8855401012569777553438) (lf 3154485291) (lf 3154485291)) (node (lf 135804250415303) (lf 118758396592166) (lf 135804250415303) (lf 135804250415303)) (lf 3178773)) (node (node (lf 9961448974183116652550) (lf 6198808653873847435288) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 7084360467899201519662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 794719) (lf 127557845188696) (lf 794719) (lf 794719)) (lf 3391835)) (node (node (lf 47830433718291) (lf 8265042148516679974936) (lf 47830433718291) (lf 47830433718291)) (node (lf 105565935485086) (lf 16107044948) (lf 105565935485086) (lf 105565935485086)) (lf 15638257831) (lf 1080947480969371672)) (node (node (lf 303139) (lf 1008892084881031196) (lf 303139) (lf 303139)) (node (lf 1044953874296258756) (lf 8560262102494514708488) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16443662547) (lf 1008905279020490804)))) (node (node (node (node (lf 1597575) (lf 16107462768) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 774706002963824670) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040845511) (lf 134149948997646) (lf 16040845511) (lf 16040845511)) (lf 7986913337)) (node (node (lf 110512261111941) (lf 6346436645261274316816) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062952877763674276) (lf 1008898681950797864) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5973401625) (lf 118760409858116) (lf 5973401625) (lf 5973401625)) (lf 3326245)) (node (node (lf 9346855575561) (lf 8264852997332330070040) (lf 9346855575561) (lf 9346855575561)) (node (lf 105565532881064) (lf 963865983540953134) (lf 105565532881064) (lf 105565532881064)) (lf 1925349) (lf 3424633)) (node (node (lf 31337759301653) (lf 8855148809891132719132) (lf 31337759301653) (lf 31337759301653)) (node (lf 46734412128261) (lf 963880277192114248) (lf 46734412128261) (lf 46734412128261)) (lf 1080992019110461640) (lf 1080949679992627228))) (node (node (node (lf 9463472261) (lf 117653516156963) (lf 9463472261) (lf 9463472261)) (node (lf 1035920284480454790) (lf 8264952079822667284510) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7584096329) (lf 129752305074196) (lf 7584096329) (lf 7584096329)) (lf 210014640652382)) (node (node (lf 13624270987) (lf 783705505100316688) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 810742496027377708) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311374549144) (lf 91270471270436) (lf 119311374549144) (lf 119311374549144)) (lf 3350935)) (node (node (lf 12013723795) (lf 95667712540696) (lf 12013723795) (lf 12013723795)) (node (lf 104466222563498) (lf 900818886621462580) (lf 104466222563498) (lf 104466222563498)) (lf 7315693637) (lf 756694357259911184)) (node (node (lf 119309428007061) (lf 7084333436405832597532) (lf 119309428007061) (lf 119309428007061)) (node (lf 118210990497927) (lf 1114120) (lf 118210990497927) (lf 118210990497927)) (lf 15906726061) (lf 1080953531370700830))) (node (node (node (lf 2617434119) (lf 5756068777307456864272) (lf 2617434119) (lf 2617434119)) (node (lf 101716168335497) (lf 900806792530427934) (lf 101716168335497) (lf 101716168335497)) (node (lf 102762974708232082422267924) (lf 8707908120375079010326) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3482023)) (node (node (lf 95118293082253) (lf 7379562399781945344016) (lf 95118293082253) (lf 95118293082253)) (node (lf 93091568025198314593222676) (lf 900814488574951468) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810525) (lf 118759604551736) (lf 1810525) (lf 1810525)) (lf 3178833)) (node (node (lf 86321931657349) (lf 117657945423896) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548461) (lf 131954281152576) (lf 1548461) (lf 1548461)) (lf 7449944167) (lf 783709901133471768)) (node (node (lf 120958896808084) (lf 117658213859356) (lf 120958896808084) (lf 120958896808084)) (node (lf 57729259970569) (lf 107761266884616) (lf 57729259970569) (lf 57729259970569)) (lf 16040911023) (lf 94568939356204))) (node (node (node (lf 40133852274697) (lf 6641530507245635469328) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772000427) (lf 95668786282536) (lf 15772000427) (lf 15772000427)) (node (lf 122609976533143) (lf 1605700) (lf 122609976533143) (lf 122609976533143)) (lf 3408153)) (node (node (lf 9731956875) (lf 85772107743256) (lf 9731956875) (lf 9731956875)) (node (lf 9002857884217955877012) (lf 8264952088618760306734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778271) (lf 135255500439656) (lf 778271) (lf 778271)) (lf 3375457)) (node (node (lf 10256777027746147745798) (lf 1008889885857775640) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1441187619047702584) (lf 900825483691229248) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16577781959) (lf 783715955829489692)) (node (node (lf 1351843) (lf 1080949679992766492) (lf 1351843) (lf 1351843)) (node (lf 1044953874296258696) (lf 78074720927756) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1108019665060905138) (lf 12885450816)))) (node (node (node (node (lf 1335443) (lf 963875879145439267) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 7084333437505344225310) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130856783528134) (lf 82473304375316) (lf 130856783528134) (lf 130856783528134)) (lf 7852466233)) (node (node (lf 110512261243017) (lf 7379454313390888255504) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877763625100) (lf 1080956277062533160) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5973385289) (lf 134153572876356) (lf 5973385289) (lf 5973385289)) (lf 3375405)) (node (node (lf 79724190736521) (lf 6641584554839210524696) (lf 79724190736521) (lf 79724190736521)) (node (lf 516157) (lf 109963242962996) (lf 516157) (lf 516157)) (lf 1925351) (lf 3219847)) (node (node (lf 10330573028832560988180) (lf 756690504942682140) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 125357748953282) (lf 117653516222540) (lf 125357748953282) (lf 125357748953282)) (lf 1080992019110232232) (lf 878297595452440606))) (node (node (node (lf 10000375941) (lf 131952334995532) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 10603823134) (lf 22542605918217) (lf 22542605918217)) (node (lf 1513271053890715720) (lf 8560172037099036901396) (lf 1513271053890715720) (lf 1513271053890715720)) (lf 1720439936224313406)) (node (node (lf 42333143932939) (lf 7084360451406527102992) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308936883) (lf 8855247897879028072492) (lf 16308936883) (lf 16308936883)) (node (lf 761939) (lf 118758262374436) (lf 761939) (lf 761939)) (lf 3473729)) (node (node (lf 29139004465171) (lf 783709903683698712) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362575901) (lf 963869282075770932) (lf 4362575901) (lf 4362575901)) (lf 6778560549) (lf 900827137522073616)) (node (node (lf 972878684850667668) (lf 98966515908636) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8486466154191170060422) (lf 118756383326216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906676909) (lf 11275624488))) (node (node (node (lf 10134560903) (lf 6641512492847125954576) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160329) (lf 86867056361502) (lf 128105521160329) (lf 128105521160329)) (node (lf 65426915254295) (lf 107763145932836) (lf 65426915254295) (lf 65426915254295)) (lf 3211529)) (node (node (lf 774698310208405636) (lf 900799095949033488) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573477) (lf 963864884029259820) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241820749) (lf 134152767569976) (lf 6241820749) (lf 6241820749)) (lf 3391829)) (node (node (lf 6641530511650192507012) (lf 864774696439644184) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362592287) (lf 123158724870216) (lf 4362592287) (lf 4362592287)) (lf 7449927751) (lf 878307490654584856)) (node (node (lf 1288081174635470870) (lf 864776895999770652) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 119310502125765) (lf 7231952413996934955016) (lf 119310502125765) (lf 119310502125765)) (lf 7584211049) (lf 864786796906020910))) (node (node (node (lf 79791760605869320014209030) (lf 702640711807500304) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 8264952085320225423400) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061571222) (lf 1933420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391773)) (node (node (lf 96217938927759) (lf 702645110390882328) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737953542169) (lf 117659421818926) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827031) (lf 9002902928456405270596) (lf 1827031) (lf 1827031)) (lf 3514795)) (node (node (lf 118208171548823) (lf 1080947480969510936) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953575609) (lf 105558754033728) (lf 12953575609) (lf 12953575609)) (lf 1908841) (lf 13087506460)) (node (node (lf 1351717) (lf 6420223629252828135454) (lf 1351717) (lf 1351717)) (node (lf 5167996939) (lf 107761535320076) (lf 5167996939) (lf 5167996939)) (lf 16443662517) (lf 13423370312))))))
set_option maxRecDepth 524288 in
private def p25024 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a1a35ac6ff0d691b8e37f86fc8d6f1bfc371467b8dfe19ea336c6b70cd9198e35b86628ca31bd432846d58e261b52356c7190d591ace39086b28c9f1c8432746d38e421b4a376c7250dd91b6e38a86da8a271c1428944c78de6131a376c6ed098d1ad637884c68d671bbc26343298d6a0ca2327c6b30651001632780048c9b193400246518ca20012712c4e71b7908e60fc82389bbb07dc6ee4469872211a26d8c05b1b61192e1c5864a9ab30da46ac4d85871636126c4c38b1b1109f60fd827c846b07e411a423383f208ca111c1f7044508860fb8220843b07dc10e421f83ee087a118c1f904610e861c583a0877f0e341df42c383fa0b0a226c3910899086e0fb821a884f15dc21346af80de1aba6c0c38b1b01388e0bc8022853f03cc011429985320cbc14f4e21899a109270fc5d30bd537be1f1838d08de37ba70ec03d07dd386e26484cd08410e8e2a483a29c33095c030823783f215d411b4e17858a059270ac5a51a25384e0fc823903c9384626984849c1f07e42bc82328dbf1c8436f4e0d9a9e0dca705cd9709aa04e42264e0983e20a94114439b87060e6a115c1f10455371e0358dc68e3b0424011470b8cc61c2c2c34199825e06640bb46b183661ac2386c06d0e1911e620c84d4884f0e340368479077d000e00180ee8847108c26884268ccb1c743324e07836a1ac601c80a68d3b173434e86b70e1d144639286b106510eb628883ac9c0b00e4051418f83f2063a701c5430bce36a21d2c38b0749380626984d108f519c638e867087470e2c02183a285cb0b9416d83368e1b15b41c683e10e191c7e2728d988e071c7c3818512810307e411b407f8032038a000c07f000202026ffc0bb025511de23b84d49bfb040c0944dfb8cfe1a2a6d6c41b02511b266d686c89bf3073c0b34df79ad21b426fac5711ab6120e29385d88903120426784829be712ec1d884b49a770e2c69d46618dea19826f8c05f014d37be2bb8063077d37b601b811f0c2537ae2a1859c8d371a6c334c7150cd11c3623883be8ce7002c003818685f31c3433942f585f20cb417a4de989de0d9c31d8de79a52077a6b3c4ff076211ea0c7c06f1acd062e0c78013031537966f28de718ca09246464de7849a093c62e4de597822ee41258bb29bc707dc020821a9bc30d7c2788d9092930c3418489488d4b1c4c35240b7884e107c05b81129bbf09bc1554ddd8aa2088a6edc5a50bb1376605780da9baf0cac6eac4fd03d5374e083802284730db411c4189826206226e8c5150a2f145c2ec4d319a620aaa6e7c0c513dd1c2e35b870a9b9b0b840af4dcb826205926e4c0af0225184e05780de8c1f183c29086129b070e2c6c14dc783f215e411c4dc586d235ba6e1c4c9099a107a1d3c38b074d37061c5854d074d36fe14b829f04ea03726b5c36d1ad536f627e850e9b7702bc06e4db983f609d4011465d8ac601441d6865d00fd1b3e02886ce9b6f0da41c04db581fa04a26d9c0150a6136c62b383ad870a0eb21cfc38b073d36be0fc85750a6111a609c846908991a5603d86951b5b1c7c32f46cf870a0eb403d865d8d9e1c7432e47238e461c9436e4dab84e60ac2370c7190dc136a62b485989b4f0c2c5a64da586ba0dd26d1c6f90a111c5e19f83768cab195438b439987060e621d5c3850755368638e86ce9b3f316c63e824118d5081e0f782069b3b07e42ba8531002e08da6cdc3830a660f4c1cc4d9989f6143a6cbc5ef09a9365613980b502250396098816081c3038400480e49b2336442844d938c1618da6c8c3791b1f1bf437f86c082d31194374868c82c7058c0058168815707dc01d854f05d2096c11040a98156001c054464b808e0e82324c0050c9619226c6c63d1b17349c37b46798e3219e26c4c545073d361e2a185989b0b15241cf4d838a920e9a6c0c55100920e8a6bfc71f0d291a5e09983368ca7194c34b4d71841e008a344cd710d1135f62e182b69af707e411c4d79826e061a6bbc131030d35d62738d1a9ae7044415b4d718e4a1bda6b7c273056d35b618a8d589ad7140c08881ea8d5f07e42bd82388cb7196c3574d698e3e1b226b3c57b046d1b9e39286e69acb19fc37c46a18e421a82375c6ff0dd51ba632a86e89ac70d246a84d618d5a1c643404d5d89d235726afc6c90e3e1c1a6aec35903b132b61b083651609322e2c182011981187e13982b28c3b15ac2cb461b8a2a18322d0c5a10c36187464545a1991a187c655459f8b3e14542d04621992632b43108cb29ab715c4306471180ea2eda32bc6570e2135661a483809aaf0c541c04d558622348a6a9c1fb03fa0cda6a8c2730535353e35d867f8e4219fa6a6c31918e9352e106834f05291aae39086aa9a930e3c1c884d49a8f122c22284549a8b11142324d4385b23506139834f066d34fe1a8815903ad34f60ec81d506a2059269dc54d074934e634986998e3a1a6269bcd1d06f534d63978d3386ea1b0e32d86c29a6318f439586a98e261aa2353c7250d4d34be09880229a5b1ae4695c7250d1134a6396868f8dfe1a3a693c7250e4534961878d23868e0e02690c34f052d347e1bc8d1d8e461c9435c4d1b86aa076268cc35d0d0b0cfc1bc80c10d82072c32cc6590d090df6293851706b213a40eb863502b2180a1bdc37d063e0dea68bc4dd067e072268ac4f106be077a689c401083d) (q (ReplayFast.packedGroup 6 0xd423b485f814602940dc826288ef38c416784768d9b005c6d946638cc6217c0a288768cc705340a3885680031b3433180009eaf15247aac043074d3d4e0a382089ea314cc1cc4f4f8b4a17942ec4f478a823d1a001c00302ed34e669c82068d2b14fc01a8695040d3d3627b81e094e70a0411f8a729e9734b41bb4e5380de394a35fc6a50d7d009e1e680269e930e3420f4f478bd216627a2c8dd10fa032c4544f438ade1662745c4f71d1509662b782590b3114d602885348e131c242b94f418b4a36ba719ce3307313cfe1cc86c900f53cf627886889e7715bc11a4f39871a10a279bc35f06ed3cd606581ca8b5316a426a4f3383f607e41584f3189ba3a22797cd5d007e3bd2796c183030a008a795c4ef09ba1aca794c4bb09013c9e13c82b69e4b16e42d985309e4717fc30085309e43148428a86029e3f3574274835903ae00fc1d38dc10b7218d278ec50102fe079a78dc50102fe07a278cc4dd1e1d3c5e26e8f0f1e2b35942844f1389a6134423f468983c20a263448508850b0a2419082849e23349c69583671dce07842e180e70851384627f8e11085137a6302816b1bd13c3e1a280c103953c3607e83bb08453c2e04281289e13111424684549deb13a477a42d586020b52783c33d1d993c1604c812a898b13a469f42b9898a101422942b585720ccc15a4edf86a23b7a781c1030ba60ada6cbcd9708993c061808b1e9dff12b476d4efd8302070277dc54704453a5631d8e7f06023a5277cc60b08c93bde2738d3e9deb0d640eb4ef39a3a18ea778c1511ddf112409d4d5786d2355a776c06704613bae0c784229dd31724773c36709ee18f2772c15302b6008a771c34104020c1416b4ee1880602e276fc15903a53b761b48d54890714842414edb89ce366276cc49b12d53b5e2f98e669afb039c6be4ed5864e0b4a769c5710bb13b4610e8ecf8a9e152c31a4ecd84de0a1a16ac5fd067a3b1435d8375064a0c8c14382d50d5a1a8a762c6a10d563b12765c0fb02513b262e9810308493b1e0b58465888a122c2324ec5850e0c9c16a471b8cb61c6a759c4031d6516d62dd85b50a613b0e046812a9d4f13cc7534ec18c163afe1b0863a9d7b083415e82ee9d3f0d5406b81d302a2055c04180991b723a7a75dc4450916182c22a87230c753ad606a8eb49d7315bc2cb4eb78b9218f275ac0cf00453ace07b80b89d6308341304eaf89ce35d40eb803f01a2054401142338aea08ca752c3551d493ab611f8cd09d571a1c3724ea98d861c6a753c60b0c753a962738e709d47126c4f34e9f81ae074c14d829502ae3a7a750c2951d3f152c1104089862a02240e04e9d841a3a6474dc62b052d3a6610682f09d2f035c6ae4e958bfa1892749c3b90a613a462658d989d1f12b46cc4e8d895a0eec0c0848094430d941b38a209cef0db473b4e8b86ce18ec69481e09d13050c0e44e8782e62dca742c2f71d070cd414b4e818c4a39fe32a87289cfb139c7154e7b8682137c0658e79829a073273bc0ff1ba939d607f82b68dd71bac3964e738caa18a2738c0d703b139be33f86769cdb011410d4a1b9436032c4cb4e6b8a8e0872734c4e703b1382e01d821e87cb0f9470541d1807e059c0e884d49a5f019469744598dba1162733c13305850a7e033829e9ccb14040f44e63808204aa718c44f1c611bd603386f49cc31a641154e5f8082087a663c53f198d397628081ea9cb717c41614df9807e37e272cc06b010138e602183a08aa3154402483a68a6b156c1e780290a6a11aa2d5c5ab04f91c2e128818e88d71c2c03d446788d6119c26a4d3b808e34ea12ac2551c7111e620984789caf150c2cb46cf8a7e0e62013c55f004e04743674e55826207a2729c57b0469394603080a69c9f153c1104e4d869e3542725c17b027539262a3821e8ca70da469244778d9a194c104447588ea11da37fc5690dfd391e01d82989c8b15441104e4386920e04199829a9c83154410f4e3f80be06b40504e3d8076086a71dc4ff08f5385e6bf82089b27140c0f44cc7806a385c10442af8a0a191a14fc2af0aea35ea0c4c131053e062237ac2af0de9169e6638d92875b0a3c058c5a7016100be017840907590ca635283288db3142435986f8875b110436c86d71ad236841d644cf899e134c2124e398ade020271bc3a9084538d62d580b1816209f2379c36b0de523a6248849b11d1366e2038d9a9c671b2c220486b894e12444354d93805e364a718c53b073538be5ae8173147938b633380ee8c9b19340774e2b8696075a6fbc2bd02751bfe2f385968cd31bfc65e464d8cd219321d7c02f0ab6364c6fb83ae8db7134428746cb8db61b2a714c4fd03cd389e01e83a09c17018c3774cc98a06079a1d6c3ad0731331e6af8572998b331c66483d3198937362b9853300661c1c6b4839a92db15141d2469b8922129c4b645738a66161a114c573077d03c6114869b01e1364e2048d9a998f0f2c1e18cc68e4b15241d24721899e134c21047198806008a38ac0cd00451c4e27381d48e0b179c2cf46ff9982091465b46fd9b3213ec71046f58aea08d2379c50303d51bc62bd83be8ddf15b41df46c59a92382a310c5790c1916862d08620844f04cc6e6420589e6364a0f7c1ef0409082e0f7820a841307bc10441f183e2089a1d7c385075d08a60f882288d231b1434846878d8a) (ReplayFast.packedGroup 6 0x3fec32349439ff20cfc4bb867f0d760dec1bc835d12853fee106834f202e404c177803f1b7d3fe61598fdd1ff216f45c8cb91086a2e0a7fcc927022a0c4c106834f1ff139be73781a49b8b13846e24977867e3fec4bb4ead9b92001c6dd4cc189d23bd41758634924f0acc4938bcf063532de0be8cc897932f246608ead17b52f265e48247049a32da4bbc33f1f5a07247b0814512ed3a76270833f1b8b05140e44d9d8bae02041584927979e35044938c749a830acc5aa4bcf856625967ee8b5485bf0cd416f82968e23249c547830d12c90ace1a782b3061e0e04187834f06620ccc74e42b3950e416c5e7836904e63e7c2db85bf0c86350416c82bf056636a46ce8d9e8567416c5e7836904e6350c1888115056637140338bf90e212f3e543905b20be0c441a7871120922f3c31582d90072407c8165049a0b6417c1888711179e085c01b8298979f416c18881151c7e02846c9904685b30d3c16c904897932f241208bcea0bf0dfc82d505d874e15440218294a0b7356482d502d869e085c8164021801e00840b0505b869e302c82cc6431769415e0088230a0ab034405c50539ba63322828c60b1d15413e1d984228b6b16d4826c5ad0a6105a622281689bcf0d9c27b8de71dcd412e3058b70a0930a3419b50479602411402e8c0f01d22912822ca870e231c444ac504383d201940f54db1869e057406c81d2841731ac62d8c7718f236c429f86d11afe082a820cc6b181e0a946404bf9806e02825d6cbad023a2fe281fcbad02322eaa81ec58b0a6136566ca8dc9053540ee1d8903989fe107a81bc335052940d61a7838116a940ce01b80a29f7f13fc7df4d2980ba02940048112976b2ed45804c59889a13525dacb751a5229125d9cbb30492090c62c4bb3976a08f45d95031a06209141218bc0a06331c41278bb4a05f0d9475350118a0607a480881ea9a530d8c694502d806e0a5231fc6050c7d305610c8e828cef1b7c33b4c0b86d60e0208bcc0b17b2045c60a4d298b923ebc6948ee6a0570c2c63a4f8b8c0a170c31c45bb8b763e2a6b9c36d1ae540861199020a053383c11986af04623bb40358e10a04f001c11850258e4211f2811ce0f0d5e08c40358480a0431abc7768422a03f0cd417b4fdd898a3f726b9c5d31ae540763028f4ea0370cc415e90199ba607aa7eec36113b20cfc7ee50178b7a3d8a80ac1cb09c22db27cac34f1f2a0bba809c20d053140460bc8dd2a01f0de419e8aca84f709ec2d64fbf9f7e11f2806c6bf1e0d402e257900987620fc2803cfd11ef540161a98e9ca0073f447b050018c5a35247914fff81822fea7fec58318f93f767e88fdc9ff713847d64ff99b7e3d8c0ad82ee9fef0cfc7b04ff58762108a7f9c181076e12027f8c30906f53fbe0fe85a69afb3b9c6be8f4c9fdb05fc7af4faf89ee3eba7f5c5c30bd5388e0be8e229fd301740524dd3821a374a7f3c36303c11c76087871c82170af46a04105821604127f2c21702b60bd27f1c26300c209aa7f0c6a50d0513462688f989fbf0c245434fdd93b23d845b34fdb842e36ea7eccdc9000e184a7ebc15502ba008a7eac30b12b13f4e2fc86249fa3353c1bc4fcf9a5a0de27e6cd2d03c1249e184830b124d289e1ae835f144d16962d2829692870c2c4a14fcb8aea07e42988fc984ee0cda7e3c335065e0bc2082c10500453f160a980229e730e3c79c4fc3857e17da7e0c2f105e6011410f467b8cf61b022d6c4010b59169e15e80228aaf155c2d34fbf89a6107a7dec35f14893eee1ae8b009f73019c0404fb783b2075c01f86129f6b353c1bd4fb3823a2fea7d8c2bf066d3ebe07481e09f5b27d47b08ba08c23146428a86109f570afc17b4fa99f2a0bda7d3c3371aa609dc2984f49871e3d227cfc34f1f3d3e9603082309a8709cc1a78d4305293e8e05a827c9f43085c14c4f9f852e3e7616c83369f3708347b182ee9f3309dc2d64215842a09aa7cbce41043e00ec1fc4f95866a0a727c9c5cf0ba214c20ffc1ff04d53e461a881d69f1f08341354f8d89fe10927c5c34f04323e2613982969d3f0ec424044c19eea3a7a017c3c3005d0ae626082b88b4f0f4c2d343af87960eba7c3c54d073d3ade1b28eb69a8b13b46a24db38a7a36ca7c2c0fb1e153a261a18e889d330d3c74c4535849a14d234dc4a30d353df61a28f349e9f13dc7be46cf806a1b3a718c5711e9d00ce0198e309ce30d547384f7986d637527afc5031ef108e62a5823885c30b847af4f5d8a9a3d72720c0491c811bc603786f09bbb01246ee4f8186ce34ac6938f809f070dac78d4f8189ee3df40ef860502d611fa76aced505053cd62718f349e63138c1bb8d4f1e69359626e8343094e14246b28f30874736041d182949eff076479780de9efb0d9c31d4ef389e60d843058ef31edd3dee2708f0e9ec3138c7b04f7986da04440f64f7789de1422757c3551d5d3dd606b8ede9ee71bdc2844f7189da13742844f6f86160dea0b4c16903bd3db6199832b052d3dae27a817303bd3da608081229ecf140c7b2c10103d5362e2848d8b0c7535162448d449ec70cd4196820d052d3a0e1a78e8305e13d8606181ca9bf3126c5bc423980820a4411141cf847207a203fc03f039e01fc6fc4f5f8266396a663cd7f198d3d7602383a69eb7017c09881a703193d66237860e9b670b3c10444778a7e))) (q (q (ReplayFast.packedGroup 6 0x128c46f4913894e126c48947099e7a1a241b18af88cc32f641ea8ce080f3013c1e083e107be01e463e8c770cc2091c38450a98b2a09942a883f8a14f126c44950a59192428e2198b4ea13b0d7419e826f213a406a84ac4a7212942867a581e0a13f0d8c79e509d8a221ae26fcc4a31bf1426e2198a90915b126c45650998936297a84bc0d70255425624d8960a1271244498468989e20d7c344497b893625ea848c1011e39353e7be8d4f203534d61b08d351d4d423e296851b0c05423604c81289e6b032c2d88f348bc7178c3954da99e42176228bcda90ad2145a7b2c50306d63d9283bc67d1d1139b66f18e6d03a51b3683b86cd0a612b9e73c8ae685670acc5434e7f81b2055c0e94e798032004c08946cd8d9a00740894c0d88360fba603c26304c2027c2cb4bab980e2eac1238c0c826f04dc2f9c5f30585043e08782b48c4f0d0c3134a8f84022a3a313c4e11cf10b2673f8626858f0b1c16481cc9f5f0d947d7506582864192845c20118b5422629385c08c7315842b28638a10f0eec0384cb79ba632dc0115085828e3c22841c26f0682193a840c0e7084541fe20085c09ff70d9c7fd8ea6a0fb3bd47978164a0f70d5c19b50798a9a180a81ec591207941de00d8015022541d62bf807304c917d62fa8449058541ce593830116a938862648e208caf0d8432b5071889617da837c01900160372836c01901b925966958d2712c93d7e0b58f5ea0d70cec82d5069867e0de2833c3b107ed400e19f9002a0cb051c4fa506383ee07e4131506182c60514613505f806e037282dc3610559416635c90499a4e3a9a5a3c145168d411e3938ea6953b17b430643298bfa2a72166c44508a50b2616682c906520a0a163c341058d3cd67668fe11e6941162f68f210c190b2e1658282a00f401c34042ad86020dda05ac2ad01690b1e33e86830a221a9419382c7050539162a58e44a02b170c1024fdd9a563d32722c03b044135f61a184e1029a07224b2c3671af9157633f81c885b7012472242b3964e0bf45aa427985360a5c0208e4e8417010401f82ee80eb082c6b580751aba0acc2ae407580ea191c4b280751faa0b6c13c820b05663cbc77a84e906a6045463a82eb0c6a179430982b5181e095c7d2c11b176d0b6e05d896500ea3f5416d85ab9f7a40544ec42db80ea2d5213cc07512ca0c6c7ee407592ca0acc13c8d5d1f4a0c3c03a8aca84f3082c1b48353056604547d285ab09d23bd416d833704f23dfa4b2c9650c862dd421a8b66a07f06440de50358a063522818c33d050d40ae0038160a04b00e413050198022001c06f500d89ee0d9c0ef4f4d86ce3d325ccc58907660fca4becbb500760bba4b7c96f095212845cc496f92fa127c4b7407580ea2edc08a89d9201a3ffa7eec71118e93f567ea8b549f4b082c775c3471b6d38fe7d885309b9f037c0ed4d9d8762364e27f9024998f170c07382b497f33bac15a46579a6a18f22f1c6570bc52ed61778fdd043d175e2ea85d70a6126c62e18ee68c43188415a49178d9601ac1584903807e010417a46cb9b3a0ada105c2b3041635742aec6cb17f5082e15981150416038479786130236303a105c903122e082c4b286470bb608ec5db825704b6097c01b8c6b18b631f42ae85ab1dea055478f8c7707a615cc66387068b570acc2d549178416259480c420b92060b1408a8311061e0dfc321904501523e944d883c11aba2fec5da8d9300be38fc0058025007600f40c683b1122e082a4d8c90306fe0c3c188811517f2373c82346cb922e26c40618ae08b57045407040b5816a16aa21fc6cb087d406618d8902a01b2fe401b801101b501d64ac8075150d373e6c9805f17f12eb681f811b17592e962508ba49723403480d49178182373a481c903098a245c5c88b548dd71bac2304c0b8892135248bcc0b122d403e2818d492031245e5809059056625948078a512056245a80dc33d06f1403e1b28faf1a561ae48078b548d1b1a34803c679033d3a4e212842308023a4a605cc0b1205397e7ee8e5f05dd302e1a88c0a9fbb0bbc2a782f29f83181424249438a06406a246c13d1de905a627a848d02d124ce178854b1f81240e499894313c63f7481589029ff71cb43478f6a9ff3349c7a74fe39fc20a1a7d6c59507f13dee1b0837895cf01940c34aaf84de0a0a499c943056624cc4b28aaf16aa0d740608fd5202924ce1598aaf15aa2b9c7ee833f06ba24cc6a0c3791a9e3712557cb0d155e2c6419f8361200d33462708cd08d9f101c3674d238b920aaa668c1450942116a636c36b03d50676039819c97a70dac6914943868e302c5e98b0113b20d94636867d12862912636c3451ef63eb25e9c2b31595196632c872c97a30dac6aa424b849633425e3cbd1178e092c5e949439a563eba493d031177231b41238c8c8567249c4a182b3069e13a431a8bcf8b7a191a4bbc0d11fc6008a4a1c9430566191a4a1c92712ee2f3c4a18b919faa31d24a1c927128625de1758ef4928716f481a492793b2250c493834f04e6083414a8d4117223fe44bb867f0d763fec17d837a9ff7083474c82f5057a00fc0b04b918c563fea4a1cffb0b7a0acc4a18b90a02b0cfc1bb86bb0cfe40527fdc34f124e08347c48ffaa06b0d3c493820d052e0ccc81a4ffb9a823fec7dd82fb1ff2276419f8e0d12ed3fee08a82b3124e) (ReplayFast.packedGroup 6 0x36561a7810904e63e5c7264bc7869e36540048065178e36fa35bc50521ee13143e085bd069e01e408386b709663c6c199829b1f2f0a5c02080dc8d6f1f042de85eb0a0a01e43e090f70d6e16f46c485031e9204447768107069e31ec41390bb152206f410b8f96a1fb183424250fb867e072a87cc1fb052d43de03c8cd6a1eb0cfc0e590f38cfe1aec877c36106ed335e28284bb18f642e48554cbf89b613645bf4bd989b61364589424999ae2f641248cbe93fb27f4877842b111e1a2446b424f98ea2edc63e824f21353d462b98d5f1ea11ade18990c50a063d2485d86b7037605fc2594e4b8892392a878c33d1ef543be869889093fb10e421990d314a9260e27785090dee1be4695867f13063d340e4834513f943b626d84d911c5260e7a68982933b128c4ce50d986a613a419b82dd0c691f0686c8079098a1f046c48f4581c23ecc5fd8c77176e0f547a250bb8a063d2485d50b9887210cc24d8b92a13742e484d889ea1d736041cf864b0a9a0bd2874d0ab18f5439e1a884e91f6d439621588cca1b3141403c84bb043e42de0708c7b1f6642aa81ac43308722e4c24e89688c270d4c660421f9aba3cbc309407980f2165486e821e8d6f42ec0e145578d6e1b0210fc0790b2a155c1fb848707e60e2c2f5850506a6435c315800d0426087c021804704d6099417b82fb06260afc25a8f2509fe40ec7d9857909a612140b58fa909de21e428486fb0cf221844678145033d21be1b486ae8aaf141403c85950bd6104c20c83b110de08ec2ed90d70c26155a7d4c4dd1bb3136c26c89ea90df084c1358265216e011c1a986310c56316417b404980923ea2366c4910936299a03ccdd910de01e42de85eb069e16f46e186350bfe18042c482df21b236ec1a7829b1c9a0ccc13b8ccf206a1b3286cc34f1b8618d416f85ff0c0214141d383f11f2234fc17684b5052e13fc19990d885bf0d3c16f50e389b6438626c8834a1b33d246674dd990de01e46e18dd907e60d4c86b86350c020e9a6ecc86f21b217a42c48dd91c923ee45394f31868a3cc286cc35110de01e46e1861303b12116248849b108921be43790d921bb16f42f54e738a1239cc37d486f80f2087c0068007001e43641f98043008e0124321886f05ea18ac2f5486f86a60fdc24385eb1f6618ac17b8331066a0afc18d8f25095e183c2be8231022221e426e84ef0a121bdc37c89650cfe21ba86cc0791b8617a42c490d904f6365a86ccdc30012140c6898d97801a003c6c5c35312673c8c31a421f9b8605747c8411d89de362a03cc07921b2365c1d8841908260d4c08e85eb0b7a16e4318862b043e316449983a705ee06dc1fc411d87c236ec08e4f979c46078c6a94079a1b2056c01281931b2e0ec420c84130bb60d4c86e85eb0b7a16e4318862b01c2316417b8f97031e01e286fc4dd09b2220286ed0d902b6002c6cb83b1076601a41c685e907c2070c0de819103c6436c474c0e1023b31ec5db8bfb023a23a286dc00d042e3e7c13b8f231d09316615e8c58a1b30ec42828df312f631ea86bc5b9074d38ce20385371c65316615f8c589b2f13142828df31b2d43561a88fef05e60bc40fb8fd69b2f43546cb85eb1b060fe26cbc3b10832104c2f483511b2e13a40aa8f90a1ab14146f9815d06a243542f583f91eae074a86ac00b06a20ec420c84130bd2365e86884e91b2e18d2869c3671e79434627484d48fc341043f1842b0fc1433e1b1828884cf07dc0fc826690df21bc44341cf8af2371c0e750c583ee4312437c86f1efa2242866c0c313091f060708c7d17f62edc1ee811d1e89155e63e8bfb1902155c63b420b8416038a3ccc7990d121f02865c6f90e0219fc361837b149628465088f7d1315432618d90c78e12300463a509d93fa280c84e89fe9f4f152c7054e4b857a392a013cc89177232440138bfc80130024003811294e70a6462d8c6b18fe2fec5db840b14e533be2198b76999f0d3c7d348ff999e129424c88fe999f129c47d4bb3976631d2502c70919de333c5ec83dd14093f160e181c102a60642413c4a30936209a751c4a30922126c5cb4e2f89463a8a657c09d0251312601f8fc48cbb1a6c0c58ca1192e32ac6248caf177e0f14717865ca18b07e413050c39be604ac7ab83f2a18319fc7be50a98b2a42a435783f69d0b0d3c74250bf826a11e2502c247140942f601c8fc5014d3fa615e82f69f4b00e417b4a9198fe31ac62d8c77176e0f44203823f15213d560958f5507e1300651d83091401016e63f8c77080e28fa017cc9718de3284600805b005d2ea61ae8d4e92f7129c4bd411b8232046c5d44f9d80c600ec0524cd391d231ea661cfa5181d0a26278828903bd32ee06280c1131d32e61af8fcc92f712444bd4bcd80763fa25e5c05b075d0b8e1718f9c978f06f417381c08ea3129c3a84245979a09145e58241049a2f1a122cbcd049e09145e34bcb9796091c65c4bcd979a32ec11e8249178d32ee669823f17c12f366618cbb04862f3285dc15b02a6374a85cc43908562282492c4a7094624927d4c34f0086011c7d450b78626095c25a83f8a16b0cd419782f680f331ac6408bfb176e158408e80789f673ecc5db50b38922126c5c350b1877e1484226501f9b7e0a6414b803f203d42be0bf84af08f942b611e8c5a8b4f354c2d3833691d323a41d890ab8936)) (q (ReplayFast.packedGroup 6 0xd4c39e889d1d0a13247a48c48832304a408080fd1f8a150c31682eb037a31ec0c8813908f23d54751470d801600fc81f47098bd616f42fbc4ef1f5217dc2848709219517de85986cd082f3d3469586b906f5090e0a98e4a80b7190c262802f1f5204a4081810101ce04ac057848706a60dbc02d85bd1eae02c40718fb11aa6003c7928b99048d016e321802f0252040408184c51f52039c24385eb00b6090c2578d89048f1c2451e8bb707aa31da121c2fb0bd614147d484b309de0f846e1889d0bf215fc2438e7280b700bc32184c50252040c7d48101090e090c25790eb0252039c384805a848700bc2f58643025204040818505098a3ea407384b30b2a121c863407997ae33341218cd4805f01e41238a73005e14142e785d10bce17946f984bb1c360fcc44e8d971b8101e62628078849313c428486f71a4e3b9a10cc0e9213d01e6539802f198601e42578d9480f3141453982470bca190c259802f00f2330c2e785d10ba6179c243836f0c1e211439d870d0626436c7cf823311360fcc19a8d9f071a105c12482e90432132c2fb8cce908b1c347c78233108922863718f768e1b437c4458d7309e23c52123c24714e600bc2828df30845091e386802f11420c4c2118cc317f2394c123889a8e2f0d7c38b48a18e1a29cc0178cd304ce09a421184cf0bd60e342bd862b11423c926b9c8a510f23df44664cd38e1a00bc2118cc3031e2116493889a8e3303a47f3470d94e600bc2828bd30ada1c341f0884519a606ec0ad815309661c6428e90c50b392116539802f17a60f842b68e210bd22114669ca73005e2f4c1f0850509751c661c68f8d07761c62268d0dd069e17a45e9873d09a131b61b7833694e700bc5398c6d198643a2539c02f14e521161898deb113913462f38e210ada17a41c6884509a2362a636c3f717a7179c2114bad89fe11f2539ccc319a527f603683be8e1707f438548e99f1a0efa385c335057e413208bc4c9113901e63858117005e23a403c47379e460d3c39e8e8305e6086439b48e9869e179439e85cf0ba2140c1249001099613a470d901f071a08647c988a19eb23f0a03cc0790e16045c1a785e50e7a173c2e88503005e092480084cb09d2386c80f838d04323e4c4508fc280f31c2c2f381170bca17442e783f907ee10444748503069e1cf4800807891d30d3c39e85031266436a024c049074116d629882770b691c2e017870b084521162de834f0ada109439e84cd08020922385c1170b7a00bc2818425099a100444e85bd069e17ac39e856d2001109e28a83be822f00bc2828117108a3934282802f022e21142f28503084a134c79c84230c561c2c0fc857b00de384c79284271f851c2e3858505005e045c42285e904d24362385c02f0a0631b408b85e5084a100c26684230bd218ac47483530a063ce426289fd1ae60ad41b68f33066a1c2c0378fd705ed27f6357831b04ca0b9c1098dce908b17942818f390bd2413c53989fd07f217942118f590a0610942698f390c563f0c79281eb03ee21124fec62b13f929ce28185e5209e3ce421185e90c5627f41fc8df3036233224fec35321ae154400680471f563c92450c42703cd22761a98634913313bc75f4897881a31da438c40308412116198832b05e11cde15f8f92842b05640e1411794e600bc08b90c50e6e179c2e985d10b9e09a410a8503200209242658e1b071a01bc6d78e131b8e3f0a39bca73022e4314281802f084a108c2f584cd080215b4124c3531d59045e5398bd3022e173c2e885d30bce29cc281802f049213a470d80e11ca62eb449388711132227444b8ba9114109261a98d490c6a18042ff90011b5e249c3df41178a0600bc21284230bd61334200856d14e6140c017835313fa365c31a8e490c0240042ce83b107c2211412481170e6d29ce2828613005e29cc72690b694e7184c017850314e60c4c28283531fb6173c2e88d6b01c242a47d98df30e76386c7564a73805e3f6c2e885e70c2639046648f451cb236045394e418a0631b46648e59063606c41fc8e4114e53f6e30980e10a0600bc0f583330b5a0d4c21284230bd63ecc266856d0e763ab680086349c9b12ec78e84b2978f006400580de93fb10942118401080615b46cb80de805f190c017424f826a058203cc5511d0500be03c802f0bce093c7c786f5124e17941a7873d083a173c2e8841b20023e3c741855107e6426a39ec1f721f100be127834f00f210742e785d10836174c2f385e501ce176c66090db07e63ea40178e4d1d5a3ecc0738bc71f2e27f2017c34f0a0a33043998333021a07a401781b109751cce1a782971fb60a6a017c34f19820bec0f48f9f1aa6400480f821705163ecc017901102fe1cf43998749067e34d280fc34f203d00be106828b01023ecc01750db87160d3c2a882971b7e0ccc02390daa1cb13a431a50d9924e426a127d0d900f2179c2f2841b053e09a48738a7321ca093a499d0d109d20e4449950e58aa20fca86cc0790836179c2f2835319820a7c539855107e63d12017cf97005d29ce070826514e542ee219843913c93e5e25184a710c9091e5db8c7d048e31aa2bec3b30af9365687288ca8e7f1d14215873e8a5b0e4429685230c1a11ea03cc64300f11f067eb81d68d6f0dbc86c40798f8216f403c80e721ee13147d486b71b2a2f1c726c48713f9) (ReplayFast.packedGroup 6 0x3ba3e3c38b0f8e0e3464a4855871621541c68ca090ab0f0c670484585da0a62413c36d03d5203627d8f488f8f0e341e883c31941193e0f981f50c9d1f1604d83f08f330e341c785030f311f0e34086e108a51e6608084208817102c64d4771886210cc42a874b0926026c3b847518922129c41c876b0866026c3a447358e6a10cc3d5451f8a2a147c2e04737828e050c4cf470d94fa26640a2891e8e17018435845738ae62a8c2c08a928ae7160c2c28b9c873700d41cd455b9b36357c2ad85e10ae51c267808b4c835704c40d5818c8deb182c57f46b78c16203221fc6cf080e10fa34dc34b03a51a562b4857504c919ce0a290071b89198624d84d91eed0aae1bc83210555197627e836b03d118b602e80a28bef3f4468b45d58baa238421588e68bab10e42198b948b7310dc21e88dc8b67004c81545a186ce3a9a156c33b055914b627684910a110b9e1a181c8843b23a421140b186ca047202dc21b043a001c28a8080805f1b0c1bd402181620d44010802f0bd23302017c0b10c8613a401783510042016c3e2831b019a075c09482e701fa040c132852d1af5163e0188db284b3150c12c42c1858241c213dc5d504f5162e1a08ed48af713dc788457989e63aea268c3411d890626032818889730d8474a40b18a0a00bc02d80210c8602c438484b90206040409580bb05f60c6c8548fa918f6244c84a835f027223fa25cc31b0b7a083425d85950bd60a7c13242e38912297a119c9ed091227aa058c02f057602c209cc33f0c5902c63218139005e016c09480e7025602ec010831b0162165484a89131f523d3447f87c30d1504e6282864300b6008418d80b10b2a12ec63d40b18c8600bc094810306de03dc09580b10bd617442e78e350d2902c6321802100b60c6c11d802f0a0a04a4081836f06a603dc09581150b6616e405880e31f62354c171800f008619cc2988265173215ec2bc8f290a0a12e432e4021805e08cc84b80210bca00bc119805b0256035409c80170026058439b4139846600842f38f8f0ba2174c02d8235124e04e411980210bce174c7c785d1046a249c3218fa90b86163a15dc101025104e6243892520ce25ea010c02f0466425c119834f00b616f42f5873d057604e42c590171d3208342ff82ef004216d209cc233005e16f42f582bb00b604ac06a83a7069e1cf426880fd0b42121c4bd90090271168601782330c861344081805b1f52040407390c88273121c2ce869b0a4615b42b584ff1f7e3ad409c847a8577150c60a423380b600bc11985c30bca179c2e885cf06a60aec0948415083a24cc0fc90c51aa6249c1ad87c70ea213642a942bb846617942e785d10bce00bc38480f7016a0aec095458f8aa60d841b28a788aa713bc6c68508883311c44fe426784ce038a119c02f0466154c1c6812b025203f407b841308320d4c2c784e91e5e3bd486887c11e3e435429681550bde113428e90c50c5640242ce85ea8b1f163c315890301c5163e1c685eb0ada0d4c071820b1206180438545538466016c01785530bd218ac2d045538bd6370c44e854306a604ac21180f701fa04047aa858f1f2214b42ce90c51fae3d2427f85528b1f082c6bc8fbf0aa71a6c63d452d8a4614947eb449997c60f4c5f7428b894e424a133c01902c108ce119802f00b614142f490c3097508ce017870901fa040c08080e7090e016c28285eb0c8637cc6e184bb096a22742ca85890b1e13fc2ff8f3b1e92344c298823303ee2ecc3cc423389b613644184215868a072a02dc02f00b617942f385d30ba2173c133821506220d4c119873d0252040407e80f7083610741b783f71f3e4004024828b0a5a126433087fe851704ac624828b1d0908ce02d85e5042a174c189823304ce173c2e885e7005e1c24073810101fa03dc20d841d016a0c4435b8fa907ee0dbc18982fb140a17dc41382430a5a008c2a9812a842b016c2f38709042a3e3c37a8927069e179439e802f04ce106c1fb80f701fa1c34772873690530d6c19b421584ce085401782670e1203dc3e281c302b6038a3e2c12b005d1cde1a9873d0b9e174439b47c38cfe43ea15dc3530416038c198855284cf016c2e785d10bce1794017870901ee105420e82bb0626099c7c7826b04260d4c49980e302550aee02d8709083a00bc07b81010b9e17442e985e505760c440db812b1dea0dbc1a987c30e7a3e7c19a828b20020bda3e1c5e50ba60dbc2e785d10bce02d434ac0e30aa70d4c007800d0086010479185531c7d0aee384805b0dea00bc07b80fd0202174c2f385e505760d3c39e8f75124e039c243812b1f52035434a8243095e008c386c7c308561f1215dc05b0e121bd42f38927005e04042e985c30c860d4c0738487025613147d4870d1cbe0aec124909c8e1b04f44c14709825200ba24cc499105612244144499891e1264424469589de142437b8d2b1a4e249c7a68a09205e27fa1fcc49b1321091e7be8ac0832301441e1869480b700bc09480fd02560d4c0c884ff04863d2402d85bd0e7a3ad202dc1910c86131402d802f025604a40578fa90206040407380bb01c600fc021804103860bec1899029048e17a48048a9118f5091e1fc8d9f048e267487a8df88c5b38340e541918c86016c017812b098a04a4057810102060dbc07e80e71f8a0bec38485e90e1a038c7cf828b0322)))) (q (q (ReplayFast.packedGroup 6 0x3c8a3a7c00f1d69130600784c08313003c0c446cf801e36e2298c00f0a61008e007802280fb0f54367404d8052013403e4749801e431481e41a79b420eaa02fc03900be069c051474786be0cfc26e87459fa2072a39bc145038d1c56007829b052e02bc6b8470f87723842386c335065e0bba35bc00f01a61c522a5cc4717720654613441d883a248c180891e883b0c1c1858a7a87231cdc386438f9eae41e431a438d912e2fea155c00f0a963d02050cf7d1afa297a007c74f001e107440a838d071e201c27f86610af61bda007c00f083a1c3c0508ccf0f51028635b82ab1d15003e050838d0846039c0079051001e02841c7903b0e8a0d8420e88150e8e1d44248811c801f0e3405087490846039c1c7903b001e0e443a2870f0f661f2418484168e931d7c347872d0e92107440a84d909de1d14050838f20763b04424475f8e921d44050838d21023d323a8c41d102a136438787ae8e9f1c3c3d1474b89de3b023a3c70f0e8d1d263a28361083a2054387800f0e96121c257811d05561a243a3c60b0f650aae050838d2101090630584b8802f170431a400f85561da400b874709de003c60a8508801f003c00b87470f0609044cc4747801e1dfc3a390e31eed1d1e1b086f71a4e3a9c4cc874709fe1daa3a3c7010d863dba120c6f71a5613fc28182408e630c2c125c4dd1eee363c00e400f89ba003c3b48745067e3ddc37c867f0e8e092c3984747867e07247b087648e8b005c3fc4631867618c239acd2b1a4e345447f8ebe8483005c3af87a704822082318c2ff06ed17561b68e7489d71404413438b87aa0f0c5de42ab883a2052007c00f002e107440a82ab10321d84253830b06c2209426d8f770e021b0c1bb801d067a1e1474b87d485571074539401d867e43ba007c41d002e191c1c588150baa0aac1f684870f120284007801d0bd618c42de8d4901c613ac093850901ce1bdc37c8d2b0cfe3d343cc8734855702841c7903b055517566ae811f0ba91cfe0108646871702841c7903b07160e341f880a1101a12d239cc0e720811c3e050838d071e140c20f466989de3ada30fc3690c3d1756050838d084514a6277821c849737143a3424186ce3daa11ec669048208f4125452389223c5a28dc4f11e2d0e461c6838b0b2a027c1f9421d894e142200bc41d102a146c29483710e7e0e442918017071e028410e80e7071a107c27f81030f32333c51087a91056124479e45298a5220ba28dc41d102a02841c6838f083e140c28d86430e71146e1c680a10846370c3a285d501ce0e3c81d870f090e107440a83710a360e44869451b883a146a3a2c38d0142108c073838f083e140c3878487083a20543c4864321a61ce63d584310f751cd63d587731efa1e6a2eac41d0baa2052387c41d102a1c3c2eac6430ba91c3e050838f2076107440a82ab855631ea20ec80d0143028440a864108390906665824119b10e463218c14814302843cc85c307221cd441287ab0e1e0d9c24390e10aa51cd620e83910ba613bc2e1838d09b610ac3d48a211dce154c39684870d1e1b8c0f081df01ce05ac6c9852d10550e46050841d0b86174c1c887ab0f3e136c1b28553090e1f14253874e8723028427785c3071a0e3c77383670e5a1a3c0f080e7084213fc15590e30aa50aae24387c517c50286277841d0b860e3400b838f003a0aac3a284db0ba61ce41b2863d0e5a1b8c0508113084213fc29687488143170c27782ab083a1d142e9873906ca18f439686e309b63ddc39f838d002e003c1c58391090e0fbc1f88595014226743a842ab89de10742e1838d071e10cc2e987e506ca18f4395872d0e5e1aa434786c31f5e1cd4281842101ce35cc155881c9ae7190c20e473f8e7e10cc21c8824980b0804602482781fe209a5f7c0bb024d24ce2048407180523a61af901a90830c546af483986ba0de241ac4210fff039c7a64637813604a2294c4370856210220ec5290a4620d427d87ff0bb2107431b81290c8e1f1c70c8d588c6f20d427d8637099213fc3ff851b083a003c00e80e3024d146e294851b06b23a5c2e0863517de12d23ffc83509f61ffa41ac5230a5217641c6838f0842040c6a484e50fff175440a4771868a3cd23a5c38d071624ca31bc5c30a52148c2ec874b1ad61c7c40a838d071e0e2c27786370e5a1a3c37187ff09b614242ea83f102061dc427f84208fff1c7c40a84ef071a0e443d5836703be05ac5d68839106a136447446378e3e20541c884ef0c6e3b9c3028d67040a1eca3a5c70f0ffd17562ea874b086621026afc34b070124ce1f885230a360e341c583ef013e16622eac431126516e62ea84310b71351e6e281451cdd29ce1e08a7299a7363c1bb4ccf89661c3a3b4c4a709361da260ac4db10391e2626e84db0f112fbe69f908e97c7129c248876a97af13845cec5fd1a8d2e6687981c89527080465e4a918afe18a253ccd7d1d561152539c4bb0e1d28162de8f8893ff3aa4314499f86c2267a4fecc8917720f3c64643c7878e2f024cfc33b20b2416a4cec501215d070e04d81c2933313a46a449839ec63a62417c825086220ba499c43d0e891d9641a81450ec924961b2855292070d8408e48ff82d6181424048e98912142246ec16b1a291f161c6838b0f89226e1b58e5c90ab0ccc14a47c786d236aa387c85507921f1a336c70f0cda) (q (ReplayFast.packedGroup 6 0x204214ec1fb03ee0d5c2de829c8bef0cfc2fb45cd8fae206c3c387e30acb137468c418786863d82027c64110461e043e7804f0aca17341b6801f002a061c29785250c1a35c41ad837b0d72349c3ad87dd0faa10ec3fd47dd8f623fec40447d589563a7a3d0c3b10fa915963c08d8b0fb913462558d98809f1e0477b87eb1006208c3c08ef70a5e0d643d084e50c6a16bc77a8d5d01760e3c3e7835b0bfa0cec77b8d490a5e1494306813d03f207dc6498c9f196a31a46398377036614fc2b286bb178a134402748238c8a1fd23d0c51d0a5e3bdc301478f980632da3c0c77b0f02217c322876310360c2c1b087f910611e0642f86451b1a19043c783530ef61e0421a88228f1f0c643d08d9717f91e060fd81fd1052400a3bcc7810ef2267c3c74d9781861dea42fcd8d0c82139442f8d989b1f208c2e487de90bf0454292851d03f2003400a81f70962165c42f8fb292ef05344bb4d8d822a003400d80dc9b170a8429585250c82176464085c90b9935ee219843d107d1e560d8831a8eef1ddc2e487949af30cfc27181c88bc7178c7734d73861234d26b8c30b0eb5359627081451039352618087ea9807030406187d68f633a9c3d84281988e300c1408bfa9a830ddc35e865503f207dc253867b20ea18a269cc4a7049534be19f8d1c8ff30cfc3fc4cc79e9a331c773478b89ba13643c54d1d89e213741bb81390d7202ec69581e101ce049265ec1f903f60db465e4cf189de18f260bc49d0f81301e2cb826483ab13a40ea47a18fd61fd417f875a8227044c69783690f421efc1878d39180e200c862875b0942190c3ee852b0a4a14742ec88170b2e17241f68cf08f430dfc3b441139a5e0dac08987a0980f0c54292851d03f207dc60341139a3a35246978369002a006c1b581131a821474297873b01d2180c60b4d499a9234ba603c643180d35261b487dc9a3b13dc00f8d1d0fd61d6c32288111aca41f43bd4d1d8fd634bc1bf8ccf0f7e190c1828d1c9a831fac2fe88029a730c3c8314ccb8a4a14742cc4cbd81fe0ac25eaccbd17aa08fc6654d3386ae1cf2697c34d1aa53476292851d03f207dc11e8cbd1996166c11f809b17a9333e04c90c4997313d40b9880c996f1dd406287868f9f07ec0fe8359066d1d563e7875502861dd23b4c76918e931be65c837a989303a420b4c4798fe0a061408c5a8ed307e40fb90ad18d5187e032806d1c350ade15b87690561063e0c7861e8023004400380dc982b3d2c0ef49438022001c4a14be389c6030c09c4b9986be3f3c38c4b03893a13c41bd8d8f0f8129ee0b98493051129e60808cc894e70db407f81e48cbb173432e881916ad17362e68eda9443127c1c984df08b521266c984230da705ac2e18de68b9b3bd409e84870b9a235432e8b570da6256c1858ef31ede2dcc35e84ab0cf22122369c65d16ae3bdc2568b29133e2dca2e6cb690cba2d5c1b08edb090e28844ad8ea5159a0cf427383591dea04f418585cd0b5e18d42fc8b6f09be15e45b984ab16c20e4c22d8d330dc917365b48a2112b619745ab830b1aba033405d8ef5027a3cbc1b08edb090e3a94566833d022a29cc52384f7101a3fec1bb817116e61ae435d84ab1a56349c35086d316c23d3475f863d1e0e18242e68b6f09be0e4c2074a739442256c32e8b5706163a94566833d102e04045398d3516e529ce3b08e2894432dbc2738a211d1e2dca510cef516d2137c09e865d16ae0d8477b8b2912ef17f42bc494389fa1e6c07c81e68cbb288432e8a4706ce25dc5b7894311aa2da426f834b102e13a477a8d5d098a1eec09e815116521adc2fe80830af22dcc215900b16c128863228b749333126c3e0497789d2256c32e8a470696075c09e864516ea250c5b484db12ee2c0c1b184a71e7a0a24073816b023a154c30285c3054a3a1c70886af1be631ba4bbcdb705f6129c26d88d509e2142437b86fb1a5619e40d280731e9a039c09449438c8a247c5ba492396c210bc5b4491f88662da247fc4930a1121260d2807716c1197640b865d10922dd232ec34b09ce39a432e81d6909321245b4489789da1f02424cf6508662352417c449030611fa415c36106163a9c68e801c8cbb19743e48f78904f13c438c482587622eb2339c3610c610aae13982b11aa20aac14a410984e603440848ee08cdb128418586728b9b0ff41ff866d0b99208669385a0903b0cfc5cc467b834a19ec1bb481986e2191a40ac103211920361af868d8d1a077a403c33f1a811fe67068dc4845713840a68a7882d305cc0b4404f805208fc0278d3904551f9604a808b00451f563908d668a6f00ac1ea804f1e7d000629b83d500020e623e4c0af007e003a3e2c1eb0e0f0cac0ec46c99f6a3c3a1cdc4e509fa0d640eb8e691e5e37540f480af001d00c60188d691afe3d4c1cd45878062161c6e68707028e385a026c53f009a1b241cd47c189b21422231c44509da118a3ddc0431eae0e9c2a68634801f003c69747b3801e1f022dac00f0b691ebe0078d8a8f57003c7f745a7801e169a3d4c00f18911e9e00790bc8f47003c7eb479f801e32da3cdc00f1c451e6600790528baf003c2eb4789801e3a4a3c2c00f1f251e0e00789768eff003c4a1471d801e1c723b9c00f1ba5041600781048ed7003c7e54769801e3d023b2c00f1d5d1d860078f2c8ebf003c7924751801e) (ReplayFast.packedGroup 6 0xe861d0839f000e109a3b7c4870ef619043c3876f0ee621423c0c06301451dfe0a8851c8ef71bac21687fc8ef31394268477589ce0d546ba800d03ad1bae375871e8dab0d8436a422b8bfa08aa3b9c383071213840a287c31d391bae3b983610956121c40586d587120e143058ea709e61baa1cec3b1175a3efc6c984470892179c6068265073a0622359c6b3208d103e36a840e8ee719143fb469186160072263c389070e131c34881de8ed3116c3b2c0e70ec70784745868f0c0a1cb44d887618762380481d44bf9a561a3c35c872d1e6e186475f41238136048a22dc3b11091115e22b84bf08b5041608281ec8ebf0e1c1c486b28eb312fc25e860b08c11d566438c8d078a3222377c0690ddd1d4627286348817102c3fd474f82a2175a3a6c03f20da05821bac33d06e91d0e61387398e721d0c47d814d12d51d0e0a1814713cd1ce64e1894b028a2ce2129c2530f79003600687c88e3b00344a14715801a1f9235bc00d0e29175e00686b6801f003400745cd801a1dd22dac00d0b6914c600687ae8a5f00343d4452b801a1e9a292c00d0f451476006879e87d700343cd438d801a1e62151c00d0bad0a4e006877e84cb00343c241fb801a1e020fcc00d201d07de006871c831300343b94105801a04120afc00d0ec1044e006875e81bf00343a840dd801a1d3a06dc00d0ec9013e006818880470034298401b801a008a00ac5dd0bc233d2006c0150226013c00680158ed20052006c015047607e42928f4704ca03740fb81fb1a42003400d829301b614742ce80df07d631fc5fd815f071a1e3c4554293802a149428e823b03f2167404d80de84cb131406e41f9802a07e40fb8d9e81bb044c06e40f18402162a06fc01503f207dc62d8c6b047e2eda06ec01504760c5a027c01504760c6a00fc3651a61005600f87bf009e07e4006801503ee17343e783591aba3bd4078835b06da04f406e80df0a561c1c320826304c217e42ca85e70146047c08982930fe9037e3df804f01e2037400f87cf06da35742e681f9001a07dc00d80df0c820a8c132809d023e179425d8c7b0f0625ba151c5e901e1057e0fb8280803f013c00f80f181e21f3a00fc7bf009e03740fc801f03ee41f40af826104ca17a4309415f803e037483e8d5d0f9e044c0fc800d002a07dc0af82630b2a028c08f81f903ee098c2f382b506dd0a4e14982a30f9a1f9c19e830b1a810a8e0fc9040852707e4820875882bf35743e785cd022607e430985e506de37b415a40dd86b213a42e6851d03f214bc0fb801b098a180c38385e91efe0264132404f8226204402780dd0fea057c3c885cd0e721d3418583770d821b8c253878b1eed057e3fa8811009e03741498d711e621d8c69c883a81bb003400d85cd01c619042e6800d003e07dc0788d5306a62fec0af8633188e1d54612404f90221efc027880905463c1406e42a38b9a1ce4272800d003602ec06d8ccf01320bec1898e8f02521de407382a302720ddc25e86b91a56349c0f087b085471394151404f90221efc3fa877b0b9a1f4c19f804f06f21aec33f88030429013e02780bb01963c143a142a38c820a8a408c3611013044c3fa480389ba138442547fb92662ffa205c93308151fae18289488fd3182c64247e382d63f023f0c4b11b31125e1b6907a842308447c4410f845a043a164c60b1d4e125c16447df842e1eaa326c053015a19323eecbc720f91f2e7908e5680df01bc12a470786b243920f2c1e703ca1324383418d8016001c0c647bd807639423dbc33f1b211ece180873c88c71224231473789c21cda3cec14d17ad1e26280882e87371f3c1cd470b84ae1c2a3c3c65d13b51e0e0fc87e0858f0d14163478181b21e0a3bfc4ff0f111dde1ae8b9080933614024477586a21eca2dac7850b6907f60fe877e8eb710e421e8a948e7b334c28445cd8e7a0d5c2e6473d83f607f4078907a85271f4c69987d30eb60a4c0fd81fd0b7a1cf23adc7d303f607dc14a83570fa51cf607883368e730cf419f87748c7312c46de452b89d218d428e852f0f010a8e27e873d0a1d03c63ad835b06560374295852501e232f42ec87770f0e0a8c31c87cd1a9e1f8a31ccc810b92205a151c0f10a56149406e8cbd0bb20cac3ad87770f0e18e464081f918d60d6c19f83770d721a9c0fd81f7052a02ec3eb87e3107e1ce41518d228f0f14ac29280dd197a176408981f90fbe363c39c810118211dde295852501ba32f42ec86390f0e1ddc640478781ba14ac28e852f09d23a5c2e0878718e914de29f853681e3044c07887f48e7b149428e81f903ee02642588c0681e31d6c06e80f10c731cf43df40f18f6e07e4635875b06b60374027837b0d72349c3de879d020618e4607805501e11ef61bd86b91a4e34ac63a87b70eb603743e587e90f7a3d3477380e70bbe04a412f8c7c8f9707e466347b785421d6c06e852b0a4a07e42ec8739190217243db87cb082e1cf617d873c8faf138c09c47878c6a1e0666086028eb707dc0fc823b1996367a39ec5250a3a418c862809d0b2d1cee69b8ee881bb1cec027c0dd009e204206ecd7b01ba0d64274811500363dfc2e6c5bd0e79046619f835f09e20de408c8fcc81bb013c0898647022a00340fb801b01ba0a7406d878f17f50a761ab8a0481bb0454006801b01ba0a74089804f0eb6173441d475b8866))) (q (q (ReplayFast.packedGroup 6 0x2e2423c721108d214601c81d4909b11e4423484b9be61ef2423cbad090a121c41fc605120520f623c848481b303641078298905b10cc84c8f7690171c0436182ac8f9f0604405479b8b86039c7c084d31f191dfe6fc83b11075076e0ed873f81a21f3a39ac5bd1aa1135e3bf84d70e7e20b441e8db106ce13c4282879b0d12142408e85530512039c37b86050b8605ac7088df30e691e6e1aa84870f36132c68d81d7206a0ec422d800d107520b6416883d89b2136c5b1482d89fe0d9c278850510621e6c284811d05121bdc302816b1f0237cc242479b890e20041d890b88e7f135c3bf83670a0a1e6c6d89095197e04742a982891e7a18142e1816b01ce38441dd83b101461cfa3cdccbf0f35200627f8bad1bd211ea3cdc3670a0a4254418882d023a154c1448f3d0dee18142e1816b01ce13fc7088df31f01135e262865106aa1dfc278883f1002135c26c84db1a36075c59e80d102a20cec180906b0036195c35c81810b8634ac6938f4d1e9e039c302879a90031dfc41f865106ce3bd46ae815101a2006c0c083bb1076121c344811d107a154a39ac4ff09e23e0439a84cb08920eec400483f8ca20d9c65f8ef51aba0544068801b03020eec41d8487023a154c79e883d8c0a170c0738e10907712043028e8b01ce364a418c3550996112468d81d701b205923bfc8310efe28ec489881b1eee1c043618f6f121520ce106829c90631dfc3a385010a0a13a483e84490306079c23c8485208a20be5e78706905b13bc219850916fe12744af48298936293240dc4d909b6297a3bfc77f103613142198a30904712bc7f9481b902e41ac36086e30cc210cc52f48178866292a409cfc1023902260c0808890230eec240480b82f6006a404c3b707e106fe0bd8151037d2016257801b0e2a3bf2401c0b703023efa400c01b01a2346a3a3c78b1b620e340c4818502be1b3c3a3477f8ca2147678d83311e3a05fc083851d0efe3bba17ac70d1d360bd23fec20d1a960a643158fc685c30b8473387070ff7146484447f78026001c0b247e792f62e944c041f98a0639540fc47d98fb219043f3449f893e1fd62fe862884f709ec29847f3893e17f42c089fe8fdf0db41cd47e796e62d9421a88d088af0c0424f839308ad1f663ec8b708fcb0bfc250814708ad1f66468843316c91f4e19e8d908e63129c39842cb8d420cec1ae826f0596420a3e7c0d900351f3626c84db173d1db677a81570eda35723e4c49b15c91f0e37189988f7f05dc002c2f900091ed61b084dd0d091ea626e84db13d916de2df85b700451e8e1a181ca8deb183c37a8c8481e30c14078479386ba2bfa328c3551cfd144e32885128d37055c06c869a848b02a4122464d841a34821c1c3830c9900161c180048a270e0c289470387061c0a328c3830ca119261c186488e8f100c82a411982321d1a3c6c49d162d1e0e4bd84b518f51dee77a800d1ab91db6068877e8ecf353c2d880cb1efa0c947f090308ebf0d8468f8eb68ebb17e4548455786d6140c10f81ea898f0c2c39e44599afa19fc37c8998884f39b462d4389813204921c3c4870f790e0e26384270f0613bc1c184dd07120e1c79586d9090e1a2c39387a31f061ea47738f4d201a3d3c2e18458898f1d743c184ef070613741c48387094e1b6222cc0e702d6114e30287bc884f1e0c277838309ba0e241c38f2b0db21aec39387f7067e0d8444c861906ed103e2078682870b0d748014383870a109c229884d09421db426387b50f263bd4262813d0fde17f43bd83830712155c22c44c7870a109c3c98453109a1284245876d10a63bd40bf815702a20e321c7c35501ae076a0f6c50102be07b21c2c38508a6126c3c6438588a61d9c22987a30ef6114c1c7877d07060e1477a8d5d1e5e05442638f1d015e006c0348c94898f13bc24387a906ce131c3af816b0e4e1a2c7a78ee71e9a18142e180e70f7b3c4c7c6438f88a60d64274848707060e146ae84c507621ef43d4899d088e0e3c64a47bd89de0d9c263875f02d61c9c80e84808f3315ac2ccc7b10b311df63be8f870f3207523dcc5d71ab91ec62a185410e0d1ebe1dd8bac8ecf129c3b347ad808637023d4c49b0f591e9e04d812a8f47124424d88468ec318ec31e86050b861d823cfc26f003d1d9e24d87668f1f140407981e70f1e1f123bec0471a761c9438344538f061df477a84ef027a20141c1838908a51e4628087908f370eec70847999eae1c1a22bc33b0bfa115c1bb47978a02226c1b58d5d1dea00340f4479189d204040f387c51e5e1e3e066815e8f1711240c181551bed1e1677a8d5d019a3cbc3bf4783884e204a3bdc4270ef6213426f883c83cb03cc0f2477b89b21e0a079c0f901e6006a229c4d90ef6114a3c1c4db106515261ac84e90f7607540238f5d074e1524383477b8dbe368a3b7c1470ef5188e2c086228aaf0e241c3876e884f19143fb84271001115e2ab84568ef717f422b46eb82be38a2246c67f027a35e2228c4e50a1d109e228842709ca36f2228c451091a1dec3208850891b19043bd86eb093e20b2228c4270ef61bac1c18389070e190442887b909be13dc376867d0dba11442fc848d0f2e35f47be87f30fb2012464b448d8706137c1c483870dda1b7424684528ee705ac53c476f89ee1bb2213c4270edd1b563078c84884f121c25686d51015) (ReplayFast.packedGroup 6 0x3f405340978a021e2c04b80d3019a03cc0af81e6812f14043c5815d03ca057c079809682bb0d440ae81d281730ec4080887117a6061a05ac8e70b9222da04bc1eb066602e43e2405790a21e02004c73309fe335c1d88bc5012e088c573800900420dbc02e8353016e17442f285cf016a14c47d884cb21f9002666b809704462b9c399821f001239e40b08fd9076213fc22e83af00ba02dc6fa829f09020fa41f68056875f3ecc5db8c25188a23540ca843110cd025e5e28cd7076213fc3998223020e043415780211bda2f3404b85e70bd216242be40978e6600846f683b108ba20a424383e91f52025c8148c6b18f231f45fd8bcb18ed025e08383b109fe025c0c4815f0bea11241ad881280af31ac63c8c7d188a2fec63b8057075d2f3629281d484472f1466b83b1055e108c70d85d10bca173c29840458446011402081d48fbb1ccc1ac84e90fba0762428c03710a12f1e25d87bc978b0c645d6c60d18e916b62d680de831f0da413987af175a063c36549db813e16544ed41ed9dda07b2399c0a50c861cca5d2c5c31fe92e4601d8b9080cb12ec27f8df3016e40ec7fa8dc300ca134c41e4b9180721c3481647338e66235458dc431119907b682b81ec924b1724492459b924e166c5d945a98ae216a21d1cd8107460a5a577c7b10b2d2b961d884ff1fea20ec39085a884cb1f3c1324a959ba20e9a2d2c2770b492a4682e83f293b70c54134499d866a04ec3674981876220fa30dc5190c3507b681381ec923f121c2a948c59b963bd2426c70d1a951abe10682f4892f1abc24b483f89fe108c3908df5090920ee1d88e1a892f125c2b68268904b13fc21184211c021004769449784d2125c130454784d209842a386fe8e670294321843d123d17d627f81e9030606222f9c6cf066e0b0c2f9847e869309cc1a48ea11ac5063e20d818e8b37151c2cd45a98b5217622a6c3bb0d9d0bbe2b4852105250b0e2fa8336854f111c2fa8fc900450996257882483b7060c16140a583b6029446441db814a428a0c3c3ef007a0fda052c0a5030e076c157834f0e6a0a7410682171b76174c5fc40a5830e099415784ff03b60a9c86f834f004216f439984af035e06e40da854d05de02946948846814b0eec05242ef9e363c741988bcd05dd1cce2de8021090e437c28284bb07da0d847f5855284cb0994157883b030e090c0ed84ff00420ec404a8715011616f436784030e66108241dc2a71b2909960ed82a721be24cc41f82af1076061c27f83b11ace380426584470b7a107c44e860104c920ee0ed8187069e008405485bd041a404c01b8dbe90530ec40108e1d10e115361a78f9a80930e7c2a68048814b02947ce80371f29130e2618998904f10f453242a7854e0cfc7bd82a70d761b0433f86e31fee19845b1480382be3bba31ec49b12e50a9e0ed82a710521bdc695883b0762209c401863c904f076c416463d9312209c4da457d9a26370c29842a783b620a438086c30dee1a9c69381871ad620ec15789b506c20ec42808379064213bc31e88990b8618142118d131b86039c2de82a70a6208942c4857c9077076c85d482d887a10cc4f8482983b610cc33089ea8fff126c39e477f89ba13644ef46d3829a207224bc5470b2d0f3e1398496878f128c46b4187855e076c7d489db030e1dfc1d8880309de1b4c28486f70df21c04693867f0d860f3c1e383610ec241ac25788c310ee198c6bc46d389fe121c49990a7133a1b4c41d477f9302061e0ed89db1f520abc46283b110061dfc3ff84ef0a121bdc37c8d2b0cfe061a3ffc3b11f5213fc1b085530b8640ec05b8dc30846134c032884c8eff076c15788c50762200c4ed87ff0efd200e1ab85bd0ba60a746a88423008236ea3bfd0951052121c27f88030da61dfa3ffc4871f520ec427783610ec21cb434786e3105a1ffc4244a05890e0ec448984f106be1d944244187940a061c4c58faf136d28165168faf15dd276e15781db13b62604502817f095e0e72502c1630cc627fe18c860d184d26060ed898111b227f621588d6930342ac7d4898093b70abc0ed88c521463ea44ed84ef06c23ddc37b87011a4e1b0c3b084af0c1a0dea4edc487073a05fc1b0860d09de10cc3b0872f0d860ddc00e833b138923164628852830f061c173814d16fd23160ed90b9086610e44f28b370602092a401c4af100521c61d884ff073a057c0838870893b295c24e890e917f10cc52a44118822119a1e7c8db118a26c444943c790f635f445f43c5879e276c1e283c693b7328c1eb8bbc879f325464c83cf1775270e48c849d14d522064fe803d0ea9198e331888110d2050c46249b186be0ab24cec487100642aa4b7c30b119125ae14d8299008a1b3a4a1c721090905ee0c0817b09ad18364a1860c90070ec4401494789362c221dbc3b707e9250e1858301128d18364a883071639135e39f8d5c83b7152426b8505105e25ac24390ab1266076c3b690a72156121c1d88801088e180c3d883ee83b713a42ff81db000e3fcc1db808b128618324b5c4d721da25ac4b789819eee1c04361898092df13144b74981a0d622f24b7c96b09ae43b47bb87010d863dbc430496b89ae23224a5c0e708b5076e1aa81590486076a4a1c5150ad60e9c1fa49338936129c434489b89362c6a42fc36515f104161b6810490a710e467740b9899a)) (q (ReplayFast.packedGroup 6 0xd942a980b504321e5c413477b867217d43998571094e0d9427785090aa61be405a85c90cfe2b8c78789f08beb0ce457d8009067217d426c8b628beb3d9451f8955094e17d23b2d0c1070d1d8e28388708e6b0314866462582d636722c3c3b10acd1276251849c867300243218338822713fc2b38f810772111c0894339867214dc2c34617885610c425389708b0f0ce42dc833909b600247b2842b08622c442fa8a5c8af73df456645078a0e121c489845b06ce1d9219cc3390ae3190c004433989b6002419c873309de10c4219886d1176129c1b2850910e21be444a867f0f2e156a2b3cd271a5613fc2bd900d1e9e134c3f1455b910a3df4457433980123d941d884310ab6121c41280e706720d941b38a288673121c25383388ab710c42778f65076213fc26d85090dee1be437d84a50cfe1b7c33c891914520d9405888510c0a170c81d8ff51b8629ac269883d02d6156c3bd89968ab71cdc0a28409033e185c668455786ca241a29bc4a709463b62299c431086621b2289c90d206908fe4f8843713c904c611f8536806314fc018405980b204c220bc34f1d790e46244889684473d942ab41fb86ae1cd20f2c7330fb107562998586833b0d7c60a41318ace398205cc29103f502960c98390805f0f0c2ad4009833a02e4004851303ca14141118571024a13fc25d8829005e04c4052402f861613c427f802f0cc22b7419e90f10cae105c3cd86b882630d6428285bd01ae20bc31281d505321fdc4b5854f0262112430185ed08fd15c63b185708fa70d5c2de86348ec713c418584a71f52218a111c1e50172002449e89691222128c11185f483cb067405c800912aa0d84253876303ca1e442778847087222ac87687d2908f2e4c56b84d90fa51d8e4aa873113a5144e0ce80b900120e5c289830b094e1d8c5328b150f0217d23b1c43714aa2c0c5c94513817200241cb84a70b7206743c8830b0a2610dc12589f08a271cc44f2439792d210dc4bc4009833a02e41cb8009024a144c3b1882909e2108426c84a50d7218c48788b3d0c4a2b72414c81b09de131c19e833b142a189451847638ae23ea421045718e62263a289c009072e02e40ce8125061615c42898ba30e762c4a2b8ca2314ca206c2e48850824b0d741af8a228013067400487911f5204921cbc0b9033a0e5c48882230841144e26c849b10510e5e0ce80b9072e1ccc49790f10d821b8c3308972872f1e4409284dd11f90ce648c84f10ec50a9e7fa8ae50ae21e8205cc42b033a02e44238397054e0c2c25384db06c20ce4278886286730c2c25384db0a0a1cc44c684ef10a23ddc26385c30df60cf432a851314250a9e0ce884706c202e426d8433094e0a9c39984ef098e142419e86f7094a221a153c0b9033a0c2c25383b1072e136c15384f11e7a0a24263850901ce05ac19c86fb10763fd445b86550bca18147e98634854f02e40ce8847072e136c39883b109fe06741b784ef098e262419e8a0f06b214142de882f0c4a035c14c8f21153a07542a782a70fee35dc2424397833a10c405c84db094e3ddc38086c3072d211e05c84db086610ac0ce8847123e1ccc4548f9706c213bc185833d0e79247e3c8873113a1211e05c819d108e0d8439984db0866067427784c7067a2292423c4db024902e626d842b0172211c49d890f1db217d2486cd270ec1211e26d80b9033a242c210c361140a21c2092c3b106c213fc0808ff50842211c2e1840302be154c048848707e2010c09240b98856254c48684db0866067449b84ef06c202e4399885b067a24cc6c840b982023fd42e180b8921b10c44ad4863805e142242fc733115500be017870090270cf4263c4a7098d0e1e27887270d161be47a78ee7201a3d3428486050b8605ac07383868c7f257c2198862894b0d9c31f419d90be0674583895f1496204c5bb84a5197e17d61b285050162154c79e85f5051122de27f8942902722dc42f819d12be129c65f8812916f067442f895f1496277426e890c833b136c215885f033a2924582836712ba141425388511e7a0a2405885f58b86039c0b586050be9067626d885f116e129c0ce885f09b622dc409c81306ce21c2409c3b109fe287c1b280b110a218142e18ff52076134c3bd8484833b136c215885f033a204a486c367094e21c231fc3b109fe34ac69381e103be039c0b58ff50e42170c31f8484833b14140ce8a49160a25741b184a710a2047479e82890b861814073816b178d067627788b7094e06741b28367143d06761d884ff0a12154c08e86f70df21bec2e186051a5619fc33c8ff52072039c26981e1090a29344c583af02d605140ce8020916f24e44868365212a21c679e855301ce2e9242fcb4f086623242158b4d0202254426d8ff50b86217c428c4a70aa502e61b2891f0171204e4098851160e2e1427786690e5a1b8c60b8b7e90a310c45ab482985123cf40b580e71301204e4af843112cd1e0626d84d917451dbe19d86568c4b141405280d7105e16f4312475d89ba136c4dc45138b7a20bc3ae85ea872f1a443c34395872e0e542894629905e035c312c84503a915661a083070bfa051c3b786250c520b5c0d28ee3006a0e541c9855908d517d63de8ff5097515f60978382875f262c7448a2c848f136c111c4d912e507ae12389ce83cb3a5c0524187867a36920aec1270256) (ReplayFast.packedGroup 6 0x816102832707f9081627780eb00122d9410286f71a4e1b9c1ff86430c1640bc5bf84651ebe2c1a253cfa9094e03ac00484eb064e27b2275c731094d131e46680c11589129e0758643169d0ffe2758a3e87fb00240758b6484cf00fc133420589da23fa07dcb8b0bfa4212075c43301d6136c19380fa832f0cd419782f281f7065c075800909b60ff407d8ac8832f065c07584db00120c9c468820506e214142de830b0fce092c31489d687fb1b043718528832f10cc07584db00120c9c1fe88d109b61cc40cb89c9067a3a5c55d43278926182c48142d1864e0b421fec4db0676065a1cac8a71efa21ea0fcc4e91e5e07e477a40eb81d6002418fc6490fb103ae1ca831f01d63d9424984ed09b6142437b8d2716ae19a46b58af8872b03ac004839508622e3a1cacf65063f0024075820509b613ac30b420588622dca0bac0ff122e29ca0b7cf2f118903ae0758d6b00120c7c32184ef16a6136c25385090dee349c275860b040a1e9426d8009094e142437c86df0dee1b9c2828ef5096a1524526813d192e11142328f090bf61b64230817502de0ff41ff855f072903ae00480eb0c1e131a075c4db0012190c27784a70a121bdc693831f0cea293c58590cf213e3d3c773816d02e203ac30386090b96002440f84a70a0a12d42a48b87072a338233ac4eb205e287a324c60f0fd1127607e849c863f0c7c00486490cea136c27784a70a121be433f86f71a4e03fc1b68b5303d640546b746759eca1926004864309b62d4c51d84eb86ce29ea18fc4db001213ac26d800909de129c28486f70df2349c33f864316a640bc753831f1b8a2c22275c4ef094e142437b8d27136a40bc4eb44c78fd23d945a943978c1602c2004c00902262552004c4c700121ccc1cb421d867a0cec55b4009801213ac10e8e97072f044c51f8113072e0c2c2828ac5067a43bc299c79b0d710e5e1cb8113169d087608983970439144e19e833f1359087610e84dd13a50876277821d0e021b0c5a7869113a501be08185d30846387c03782b4872f14cc089864312f20e5c21e8866872f14cc0898643001213ac4b984d90226244428983968a6700246b585328a6f239c7878ae28a67044c51f86430a6614dc21e85b921da144a29bc5b90f02144a299c00906d2044c28284ef020614cc6af8ef505f6129c09e85370f8204a403981a50cea1e6c52f453780120da42998ef5027a129c6af82fb0df514ce0898a3f0c86044c4e98b6909ba10dc5ac851386ce1d8a263cd6b0011044e0048d6b0225065e2778361098d044e08981971215141e28f8f46893b021c094442191e223a447c427b8c9238b2108c2111efd065e0cb811304f614ca1d7cc0b20f909ee3fb84f109b6002421885090856121c4b8810308b5065e0898643032e136c215863f08661084432419789e2136c282879b00121bdc28485d30a2614da089c113032e12741d7419788661fdc0cb888a842302cc7c64113832e141c0cb873309b6044c3218433111a13bc44383611025044e0cb82110dee34ac6938f4f0c0a3b9c2e1900d02d613a4399821f001214143ee81130e1e09ea089c1131be6159a2b8c0c5135108460cb82110a0f13bc26d8509086624ca108c1970e661be433f82110c8615c2108c1970e66190c1084197832e136c29441978a0e1e5c0cb45078a0e20940cb80090e021b0c1b086311456040c27f85d31d92388478684030b99141e2838825147503ee19e830b21dd03d607a80fb0035209627884db043a1fde37b85050f37349c7a786051dce170c695900d02d63d34073884b0acd16ee47489a8875f13bc1d7457194220c2c3cd41978a0e065c15743af89b60eba24ec4f109b608721d7c431138614220cbc1970012040c27f8ec904af049c09484030ae1084637c867f094e07ac18587f6832f095c0048507032e07ec2de80d5042220cc2dd8c01074e2092108c5070012095c0cb85bd06ae0a743068827042209cc26d84ef075e142424e83b10b2a027454843af8df21c0433f86c3145619cc1d748278b7a209a0cbc0090a0e095c0fd80d5017616f427884db175a16ec1d38825043a1bdc37c8d2b0cfe40340cb81c70616273a412c825191d209e64782db104b101c64342578a0e002418d83190206174c010825705691fde27884db0a121be4380867f0d8607ac00e90ef0fc70cf44d4479b894e13bc26d85090df21c0433f86c314220d841bb824b0c7b0cf44c24037806e029a181c41d06062522283c5070c7a1e5e218865c8ef7069403981288df71bec33c81a500e637f231ec00906d2141c6af81030ba638847fa8129056a1c2c715451382063fd2283c5130a0e185e2188a468a0f141c28985f588621e1a283c5130a0e002215bc10b1f3e16fc6a18fb101ba03ec15b450786d2141c37b86f912ca19fc1398f7d08622b32283c4f109b6142428386168a27002428983690206174c79385c1824e04a42b8c03701c5144e1b482731e0512f670a85c086733df40658fe280cb10ac21988a880130ce457d80090a263ea43cb85f50a2643b440d83390bea1ccc289857104de0d9426c84bd0a0a3ebc074868f1d16007c39686050b8610e45c980650ec115c626c8adc8a270ce42fa87330ae2219c004863d125e0d9428988fd0432088c488451389de3c3c78b867d090e144a2b8c77b0ae217d419c8009094e))))) (q (q (q (ReplayFast.packedGroup 6 0x1141368b271faa0c644ac84a9022a2a4c2ed8b5506c229141a083770d7a195433c86bb0dbe1aac35c8d271a5640347a78b6d02e218242fe814709421f941ff855905ae19ec01a83d71ea112a63c88674884f13dc33e86811a56129433c8f4d16fa039c254877a84db09b45ba43ff89421fd204bc0970ce909b61368f650c8d09b6565826d0afa0ffc76e864687ff15f413684c507fd09b6522857d0b8a191c1a683691aae18a453f8b41084e09b44e54629950e160c8458e6b18f9184e2fe814d1afa358477145c58c8e17141a683ff084e2a1a13ec27d075a0df22e2c57d0c8e0c541ff8099008a3bd46ae82610e9e019c094457d959629142be86bf0b8a184c1b486288c270da46af86530c26147c7a38ffd150d1afe2e2817707fe13a40ec84f716023fec13785c9003e2dc46f380e7077605ac41f462996ce09b44ec45c5964e2d9c2d88b6d0bfa17121ffc3ff16cd09b61a285b11efa0ce4136867c884f109c1008b410b62160c63f850718f91716641862b18fd15f640c8b5488431fe45d0414b825e052c1c1414182821efa1ffc57d13b10b2e19e83fe808b0d642748ecf0089007616382cb0c5205dc580833f0d7e0b344078d79084204f405d85c51fbe007235fc7ed20e60072359c4af07e11aa67c782770bfe1d22314ce9713b10b2e162907302ee0b1c74b86a913b2138c5229091148a0b2c046862885973eec15d82ca8d532764407801d160112063058e81205d0b2e536897714d10b1e5658177058e12041658a451fda19d6307904b19090b2e0bb82cb06be353a240cacb058a41cc24082c520e61aa418b867513462a4c71e8e6b00b6249a354c9d909d20d640eb8d5d1f0a1d3a33ac4e906b2075c6ae874f01063b2a163c2c7160112061b08f30858f2b2c0bb82c717520b2e4ec84c5164d0b1e565835d02ee09bc16584e301960b1a165c301133e061c35c8d2705962dc48488a4485973b9c7a785c320962764274835903ae3574786874e858f0b1c240833f0cfe0b2c0e641218c52040406a808d0241048e05d812282eb09cc0ba44c181fa04820e9c0d706aa074c0a88651098204842d6866b81fa006a14ac2731aa20a5472281208ccf040c31b46299ece29e4199817902fa0fac06e8eb28c47037409046218776159a007c00f038112ce25981c08713189c755879c82eb29cc1b680ff02f205f40ba80dd0711187e041801a8c0f03f484345fb86020dd22e5c3011b49171e0a9815b003517161068313109916b613a8eb28afb2b2c3b88b008aaf0d4c198833305e618ac2d6452986660cc418990048a2312bc6ce41f583e607d428844eb86ce155a253c3b11b86134224aca790202187c71082291c35080e7538723040512362d0860b092a1ca432a862287ff0ffc76644818d76061a1ffc6bf030d0fbe07e8f0a86a3182c4a043218ad618442ce42f986120072166c3611fa1007627183610fae032405f801d103a1ae46958d2704af40bc19041d986a23e440aa85d703b1089622286b282ef256432081768407122c166417792b21914112895b12a2255449681770ece23da0bbc177067a16c46ae80bb0eee0d841bc86b91a4e3a9c21689410ef224ea0bbc95104ae25540bb87ef040610d442c4203925a0d8480d86b91a56349c8068ea71e9e10b40b587d90c0a1f544a941778fde35741b08177120a406c35c8d271d4e10b448a8779121d05de1b08177203624b20bbc3610176045415086b90d7634ac69386a1201a3d347538ee71e9e014c2e285c70c0e24b42d89031050a07cc13880ef0cce19ac38182f9040605dc09685d71f0a248212bc3ef125e23f412b80e11ffe219a12bc3ef06c2144c1bc86b91a4e13ec73b810312223b9c2e1825708490fbe1f780e107de0ffc5fd442189c643ea1f7ce7709020d7c21086b90d7634ac693867f1d4e123419f83ee891b13dc48084a5085a23ea1f7c4e31efa35e40e5802d07dd10861af906908411206476876712090896112895a864340347a6812f01da1efa112c22506422552112c951044a15f44aa852909020d74246872f0d860de47f8833f11dd12361ae8ea70ef2255a240c8f309d60cfc69a877912810896112895a87fb0404093422592aa15f44a8822506433a9424042a989564022112c529044a129c154838511ed0aa642b833f0ebe13cc3bc87d8844b14a41ab809d06c2089415d88ed05520c0419f82fb06f2242435d848d0d5d0aa6294809d044a0d844768dff0fad089608a83fd05f624dc27b83610b923ba43af872b06420cfc19d86a9055223d41128eb087fb07741b0873b11e6138c40e801d0fae1ae40648d2b07f915f64ad89550afa120621a886088fb11f424084471ab618822bec5290ef213942be85cb0b7e18ac081849d024e183c5fc80dd05820a8a2e5c27306ae18d414b82790a9e17fc08182a317f115f604e8dfc8abf0b7c13c454386ae16fc2a186348a5310b44a944eb92720c2448e44b58fd61072253c93906c224e442e900311e50fbe3a98115054239dc1f7890487ff0ffc06280c311e10ffe42b80cb10b509b6136896487fb241c3ab83efa01a15f47a64327864e27140a389ea864f050c0a28b3c83f30dac0fc42c9801203ac3248b64840b002407584a7040a1f3424984d90a0a190c2a484b5197e0c2c3a583610e520b24374857f0eb20ea41e583ef1725) (q (ReplayFast.packedGroup 6 0x7fe05884dd00120b244a7817d89220e5a0bcca7902f205f43dc89be837b0cfc1ae80f901761d1207ccf67066629e47b48eb303fd02c608b80b1037a081407c89b4840b00241648941127e13b430582050e9506f60de90910de906f600482c9037a08b44a041bd837a124c3c641bd927e12244a040b18162045a0aac08f025502c615880b102aa03e484881bd024226a2125c491093627ca0dec33d13ae35cc4cd8099004105560aa860f190a182c5b28ba902422b220aac1bd09923c6c0bf815502b60cc4195857d090e0bec12540b18a0a0dc405886468517182c5b940b181620a2a102c7290dd23b1c53c40b1801225ec74b8fa9040a0024058860b12ad0a2e102828b001229e447b8ef51eb60082145c30f001212441458ba912e90c3e277835d0215085e19e8aae837b0d3c2648f1b01aa085c42a40f99a7e3b7c06980cd01f10556264815b099205fc04681bc822f045c0aa8361061e406c55281e50922182c48184db15e10c3e08b81550d821b8c3308af282ab045c458811702a908b61168f7082ab05540f2830f098a1d74123430f82aa0794248873305920d4449e84db120505560aa84c5061e0b24494430f82aa1314187836120361b043718661127d0c3e0aa84c5059105560aa89a5067a0d841bc86c10dc619844dd41558f6a10cc5544117822e055445e411782aa045c1ce876d061d0e760aa811706b213a41ce8ef51aba3cbc7db90190a3a33240d587d9092231ea1cec155061f0b24219894c822f0d7408b81e509da124408589c509b6091e116852c822f045c4d390f10d821b8c33089c682ab091c0aa830f0e661f6427684c521be0e74284822d845a1bda187c2b106ba131418784ef079f437c0858d91067a21ca187c30f073b12443ec430f890e05fc1ce90aa82ab091c187800905921f64276874b0e521ba477a8f2f10d205541c6816b1df10c3e123835d00120b243ec886b10ae13b40854247848e0c3c26281e506ba3ea4155430f848e1ccc2828782848f091c2628fa9061e0f3c24d89a906ba0cf4210c4ef1b210f3e21989ea861f0cfc68c838510722b74360849b11410ac61b882ae848f0d74164824700121f64155c52d20921bda116cd270e95045e26e83851a322ada085c4dd0f6d0416055849881ff360c1f940ab87a20f641ed8be480df32c41e98c9a806b0244043801a803b00d41ab80ab00de007413985d501fe0db41e78fb105560ac408580d501ba15d4116806b0b6e04142af8116803b01bc7b2801c856f3d6c53c426d81aa3e8200ec0351d2e00740c98fd516aa3eec213406f815600d41ab806f04da09cc7758369056d09b601a806f1d2e02ac00e819304da190c4ec8b0116ea2db454385c90b06132c0a28c810c6a011c54a426d9d2e0d5c106830f0ffa0bd406a8125057a0582092c30f200a0ccc692406f824a00d432385bd00dd0496210826d024a191a213c9d90ff22db2210c01d03263f5401a80ab04da191c2de9013017616ac5aa4125803a00d40c987110c5216f421384210176049414c8551081518a652889951aca29a2213c1930e22108409284270a670d843eb442797123fec0a284270e6d10860c989e313463fec7f8853313f104965c18125084102ae0558f65164e007401a80ab1d2e2764314836904e62d9c52284e312ca41da314c0ab0c862c9c01a80ab1d2e00747b289d916022dd45b38629148918d661c8517186918a62718ee90cb23a22055cb5501562c9a254c56d084502ae00e82ff04da064c18c80aa884f109c5c640ab8326058c2548c27168e272a00ec0ab0c8600d405585bd00de0072313c0830ba312bc404401d803a2d5214ac2950d9d173e70d84230fa6173c2e880de8c2716f412180dd01fa0eec7868e1b0b9e1744298401d806a05dc00e81211489181e2de864d01320c4c3548982803b00745b3406f80de0a722f1c4ff0f9e1212055c64702ee02ac18880351aaa0cc4294836b06663b740a98d210aa2132e2658b748ab3090c2ac808301b9156606782430f9e40a430380dc89972d9c5228b01150e17242c185e3080e338c28b8ce682a70d5c3158fe505e20bcc1488153098316b400d829581061302055c03506ae191c0bb80ab04e60da46ab81030f8e1b2c030812881572dd401a864701563d9405d8e971602291477487270cfe2c9c4ec862716d902ae01a83570c8e05dc14a864702ee156401a8e43062a0a641ab829b0f4e04ac1ab808d010602ac0d686b10c6a132c4ce45598b5e15622e2c0991c8915665ba81770c8e2c043d38f651e0a15cc52285c90bc50a566ab8103052914be38d849e89933c7412180f281f30fac26584c903d2079c19880f901e614bc09d426d9d2e00d20ffc08d07d5025e87884e1068a1ae435d8d2b0cfe3d3480690fb0392014c06380bd028100d6565826d0c862d540ff85c503263f541b08559012e00d22e2c1ff02ee424433a41ff83fe2d522bec1bb013225f20b4c3670c1605a20ffc1ff1faa15f2292c5251de915f67de833d06ee1ae45228d271d4e1e6c5b844bb9e1a076219cc34506710b1e27086d2806b09b4321803503ff064c5aa82c716cd00d6136864315962c9c5aa803504da0c644ac82ff20ca058c1a089d916da17f42508d7d0c26351c61d8681150e01cc25d86ad0b2a07fc16b455993b23cc45b344a982c6419461340359596) (ReplayFast.packedGroup 6 0x1b0437182f8828303bc6b580091dba28ea077c14101de126c4ea40ef82822754077814102960d7c00484d90d120a24073816b13a60aac4eb842b0a2227420a5c643139d05060a5814108422d8c0a7c35f1efa08b4798414b82820a8424d811906be0d1426e84f10a121be4327814a828303bc0a0864316a10506077849b06ce1374004864303260474102845d028103be1e780ef09822752077c3cf05420b1400481930a26046426e835f09e2406c2fb86b90d7634ac33f8d1503c20854029812f018e02f40a780ef0cca19ba289c3cf0993126c210c4dd08410f3e1e780091dba273a1e7c4c900120f3c00484311dba2dfa264c49b09ba00240c983670556050627884dd0a121be433f83451e7a0a24029864f0281130626c849b067a3782210c3451bc10f3e76e8b8a872f0d9c3b0439591d21ae42788439094a27921c7d00d07063d3206bc49b01ad0d1e24d8ac68623121c6ce90b8861f1cd465d8a1485f3198452042c99dba0022158c39511b10a9e24d8b7e853734b44744009859200241368956852b157437c426f80763e92136c45d0c91090e1a284dd039107fe2c685930045070e27486c50e0d056610990250e19054e77c89d4824b13640be4097801e190c04b400f801e2dcc2188b64801f025c321800e82270ec42ca83f6816b3c547be401f89b610cc27790a70a11003e0ad801f012e003c0898311068e02d43998d5506620ccc294815304da156414d40b5822613141b18311016a10c43c3857b09e2136c33e867f1a561be40ef850902d610ac24381c10136126c5cd40b589b610cc218855b0cfe0e1a00fc00f0162185a007c0970c86025c004815b003e2da418880b51f522494188848709d6049404d800f054d035e2518ad8816b090c0ac8edf019a034c2eb87cf010606ea00fc00901ae056c2628fa90e6613c40e180b510be09241378487003e252c2dc41c389e21c6421e868b105a19fc29b40d7812e056c05880d681d7023430f40d78c8613bc53286690e5a1b8c4cc8a5e812f025c3ec82af02b602c40e181ff01ae03ac26d8193098a0a5430382b1072e126c42182f915350ac627889a104960c244314295898a136c14a89af067e1f246f04295898a13c41ae84db067a2ea41258d9081d70d7426d84c513260cfc366842081af136c075891501ae240419f85050fce378206bc4db0fb2141427482951262035c1c785bd108a20ba14ac33d12f637820ffc09716a5070e04b80b114c22e040e189ed067e1ea45cf81eb893637820e1c4c5059225d204bc1c303d6056c00482af012e0ac4121835303fe0a540f241ff886607fc18784c90946126c7178ba915b10c3e26d83631e7a0a24073816b0a2213c426d85090e021b0c878830f067e10ac4d5430f89b637820ffc4f1061e42ac45681ff21e10c3e1b184f1079d025e0e181eb02b60abc15880090486025c26080971f52144c1878de109d7126c2518b92861f1324004409789e200240c987330a262e6443f88e310be1d0404b41eb82b6070c15782b1197e00245a781eb03ca0c3c6fc84c981360082187c3631e7a039c2de826d069e090c30985cf0a9a0a6a0f5c1eb0936277c3b28ad083d713c428486f90cfe07aa0e1c0b102b60abc27580090562070c12184c9061e13062de826d0c261302264c0090562070c1a9824309920a562de861304da0a5414d44c989de0ac440d835d0991070e40d835d0e66070a275c0b11475132e24d8a16838713bc26490a70936070a264cd91021618f224cc4dd09b22642249c5c90f3d109e19f84dd1bc10e7624d89f6872f0cfc6f0435189ba13644fb430f8936285c4c88ba914bd0ac626280088387285c2b28990830f266437b86f91a5619fc8068f4d00a605020adc11715d9052e26e835f09e21bdc37c8d2b0cfe34540f08d17029643ea007c15b01ee003a092c4af0385045e08b80b1030e287409286430922126c58b82b10936128c243831104862c3c0e1815b0762201407b88488563226c24d843d1171049632186f5098a1d7427885090dee34ac18889b505623554198835b024a077c0f0816b01ce04742a98a770c0a170c38785112052155c2cd81b518f50ac627885090df219fc37b8d2b08ba064c7a6900d00a62bf43ed8141154d061e0c3849b15f908b633e86191ff107fe25286b8830f02c450e8af9022e13c41af810b098a26d20a0c345042a02f40e4802d0281045e05882c909d600245ec82ab128102c60588117030e3d9457c4187822e02c40c381ff1f061bd20ffc8b308662c1a0c3c117059224da08bc1171eca07fa08bc11703ca05e63998648822f07fc0c381791f06088c3ec8117137d07fe0c380b1163906f60ff89c0830f02c40c381bd1eca424453c816b040a0d94277863b0e521ba45a98d4516a108163058b52837b061c05881bd214a3e0c08b87d883ff137415541bd97a213144e741878162061c0bcc17901620b240de81f910ae10cc47e41bd859218fa0bcc1790162061e16484ef1eca00244b1860b205e1ca43748a7902d611944b041798592002426e817911a221a4244839682f3002408b843312e9045e24884dd072d02c6058817915e2136c0de81172122061a0dec24715e9061e0bc80b1059224d20bcc0b1022e061c0bc84dd0379061e058811706e207fc00482c911ea253c817872f1d2e1b0c30681871255))) (q (q (ReplayFast.packedGroup 6 0x284032800301ce040c0a784f109ba03bc08c8404829f01940a741198cfa19fc69586f903c214241b189468143019408c812500ca262c278800301ce040c4db836303c234ac37b899913bd019600180e700ca0cfc05084f106be3f3c0f040a1814205f60928a0e8143028403284dd024a03bc1b086850429028600180a109e2039c1af81e11a561ae487882ad1a561bdc278811b81de266455c40a180ca000c092810302fa0284092811a814304940328003020605f41b080a1055905f60778a0d14622ea40ad40a18d7619fc050411b8282285a04aca390cd2056a032c00301ce092c278835f03c234ac35c80ef21e20ab44d340038006019404a88a708662b3a04ac125000601940be80e101de085c11280c117ee214c219811b165a027c04a8a8904363012112c4f109ba0ac433e867f1a4e1be42848487078e168422d87d8842f205c446417d80ca000c08cc87b08662772032c125044a019408c87b508662852032c22509ba000c10b84f101de08ac45182230a12121c455806502fa2342115c003042e089426e822b21f63df4263422b89e219f433f8d2b1a4e1be41c38d151132142422f88d0842f08940018216844b000c092822b01c2090c4d484331f520892121c30f17f508ae0018878844b13c419e835f1b2223a435c8d2b1a2a349c44c839508be1f6210bc12501de085644481411125052618087fe825f128c59b411d89e2137428489250dee34ac80686f90cfe13741a28243042a031c0978d2b06ce07d41c7400381de085c001814f023a05244ef8ad116fe0e3433e8d2b1a4e10ac5bc845b201a3d3c22f8b868293126c08e412396561294598411d8006053c278877f01de142437c867f0292000c077814f09e21dfc28486f90cfe048c37b8d271a56085c1b3900d1dce04740b585c30c0a1ef475389e0829f049407783468293277c1c68ad082470e341e74003842e0894091822b000603b419f84dd06be13c4180873d1a3a026c06b40ed81de2ac2001c22b06be0ae40a0842701da052408a8193029e0d7c0014149873a2c4a076c33f09ba0d7c27890f1059a1ae42fb81cb1a56349c0fa8149027e02f468a81e10c76117c07680050331000e16482a10bb60d7c2788d2b1a4e345431d845f0946000a15cc22b01de132459140039a56000a119c4f10f6508ae7d4822b046627ac15c849113e610ac22d89e6846713c411582231331000e1af84f11a2a000c0f0422386be202a091c225042e3ea4111823302460be45718ae91afa19f433f8d2b0df234541c8842b02d62bac6ce8ada85f310c45624123842e08947d4822304660d7c09182f917460e761808f3085f3088c7d481410465048e119833f06be23a43b386bb0bee19fc21b814d0396048c5c9423381de08cc11fcab708622afa119c4f101de0be4284823309362d22119c8e90ece10dc35c8b3d166e34ac2448d150c4a2cfa111c223135a10c44d942239f52088c1ce88e908621ae4119823f1a5623746ce400380a6110436b86650ce2000a1bcc49116890be61af87010d86406a112c125049608940928a4102820494077849b1465089624c83790449092e09283f9024a03bc1258986842f049407784871f52085c21082f909e2142437c867f0809108610b89ce880b0e3456883cf9afa2aca1c6cf7d04862dfc0a68b2c842f3ea4243838d09e20d7c28487010d860ab410b438d824a08947d4848704590de60a084ef14be142438086871efa285a1a3c98b05f328b40a08a4c85931ae415642b986be13c419d87b284971264116c33b09de0d843d94217890e049411284f10456137410b422b81de26fa112c0ef1455088e27885090e021b0c2dd42178a121be433f8bef21f5080e4c58d7d1499070e3a58ab282fb267c4534125824a05f410f8f1d1aba0d642748f7f01663bd40a88f2f01de14142818223071a070c0e886470bca133a0bec7850249054e4cf8b9e828335f433f86f90936130c1154125824a054c0be8f831ad602c41a1814109de080c5688b091e323c5c1b2867d0872121c693876116f1080e27784dd06c21ed455588390d7236446938439090e1d8456c417d82a604940a08433173e2b1c2778522828304940a088ce82a72754092c15309de1164092415382fa054c7c189ce82a7140c0be84d909de273c1b5824b03d214240b586f70dce054c4eb417d89de35ac058836106760de43e186c0828305f46b581411eca2d445638afd17522d8a0bec9d5028313646b580b1028235f41a1867d0cfe349c35d86f902fa0e4426c82031e360d6c0bf8f1d06ee0bec2778ebf1eee18142438789038202340794203a1e22b220a0cf651ad642440a089d682fb3d940be909116a505f62768489088a04940a68b4f158239ec33e86810dda1b8415c4141824a04047b38a7906b605ac0a0869f01f202ec4d489b5139e42344cd8201042d050669386e719e2118c2e18e36824b35ac058411786ce0894202820281df0b140778097016205f40a0811700121314092899082fb0b14077811706c6050404b8009098a3764155414189ba0b14077809702fa045a032c45b00c903be00484c51ad603bc0a08a0e829712443e4414181de0d1c0a080ef13510506077814109e2137428486f90cfe345c87d802d0dee34ac68a812f02320a843e8838e828303bc1648ac081df35ac077814121e2) (ReplayFast.packedGroup 6 0x2d433e80d70b0e052a05ec01f135101ae0be801f803e190c001401f803e01ac21e84331745007e00f806b119d01b62e184031f1901ae001864300d603d432e406b80da01ac09280ef017a03d408e84f10282266437b8d270b42161c4fd411d8282265a07ac43d00d902f621e89cd1472126c28d406d803e235400f8b1a80d7049403680bd000601ac07786431dea04f41a584d9093603d4278821913321be4355811d0bfa3b8c21e875b1aae2c4208ec43d167503d621e8a5c817b000c035834b09b2007c09280ef093601b444788c109e217f428486f90d563bd409e8ee3113e190c6ab88e1124a22d2038c3bb0bc501b6001806b0c8610dc32e406b8936007c09280ef00d601b485d8f1709e222fa036c4d910fa223c460834500e101ae00f8439024a03bc035834100da21e405ac4d900e3053405e406d88562242035c877111202d4461401f8006190c00f404581360d2c77a8f2f1aba15240a880cd0bae011418a81a906fe0b8419b827d01ea0ed41fa80710ade1662022cef502a235742eb8549008a026c0e0806b00da0fd413085990a0e3c84383411981ea045e27f83bb08f9031e2518b38803f007c5b7843116c5007e24d801e817b13c414a850880cb25947b9401f8006190c001801f01de01940228ef5027a054c05e80c70b3e1e5c08b8ba31532046c5ca411799162a0a063cd5d1dea1d3c041831504c209ac1178aee817b02f45a1842b167502f62188b2080cb045c278801f08ba064c032834102320d443c3850902821bdc37c884f1a5619fc8068f4d0396072402980bd018e04fc3df41198862045c08a811d13a5019608b801f08ba064c077814900ca04620a4c4f106a227343f881871691046608a811d1389045e001834d003e049407781171dea28ac09e8153023210ac2188a5c8233206c5328a5f14aa249408d8a231aae281a08bc0ef024a28ac52081411311007e0018643003d03c62fe84811369019605a89be803f000c00f812501de019477a84ef027a046408b843116e63bd409e84db01e22dba08bc4db08622d2c08b8b4882333bd409e84db145610c45378a6b0bfa2e742bc86e506b6196c4208ee31415019600f80650bea02d627884db0169019600f812501de019408c843114dd04660928119086229aa08cc1250862286c1c4899680cb10c451c401f803e3bd409e812500ca28fc5b28b6309b203c65ce88210db901960778b20803f03bc59089d302822d8a001c01f1582052400f8003054e126c21988da80070464032801f197e052409284ef0a121bdc69381c3095e000c1cb8a4c8007019407781250006007c0a48cbf0232152415784ef038612bc0e885090df21bdc6938397018a12bc35586a1145a17f411280f114050746277888d0a121bdc6938396838710cc4fe4119803e32fc09281190a121bdc69381490fb2168451d4065803e05240928a4b09e22dfc4cc86f90dbe000c1ac84e9003e2dfc0778b2d0bfa32fc77a8d5d1efe04f40a880b300c905260a48003003e42cc0a98df88293052400f80030386054c2158b4c8387000c77a8d5d0e9e052400f8cbf024a03bc08c85090df21b7c24e8ef5027a10ac5958b7b173a2de20a4c01f169d01960328454823717f418285850a5e3b8a07fc0ff0bd5046627684f1149d01361eb824d08d5007e08d8119009a13c400f84db0292088c28484331159052600f80ec8237013400f81488233000c026835f09e2007c0a484db02320cec08d815301ae1eca08dc33b06be13c40a587b28233007c0268003029213c4077811b02321bdc0a98d2703862aea0a4c0ef043a2adc56e84d902910466077842b1569013600f8125142a136c26580ef045a283200fc01f09e2013426d811903d603bc115833d03a226c41af86b91a5607840738d1502d6349c24383010cae22642e18452845710cc45e401f83d6013409280ef045641ac36086e3003d08ae2198888844b027c7d6421785a20a0a10ac2d30646406a0f5c003009a04640778ef51aba1d3c0f5835f02a6085415683bb0ace1ae210acb2306be13c426d833d0856126c384873c83d7000c08c804d024a03bc0a98a4109b60cf42158a2f0602126c05041539dea35743a780830a9217420a4c35f09e20522026c04d042a0d7c08c80ef02a607ac26c90ed055a1ae42b383b108722e4a0f5c0ef02a607441af84f1067a0c0424d84bf033a238c0f0816b01ce0c420a9c33d167a13640f5404d80063bd46ae874f0106152410a835f09e203bc0228119067a064c31384eb1642054c17d81b7033a1cf46318bbf192e136410083d50099054e275815309b22e4c1808bb907aa321a10ac125147d053e276814e83a30cf40a9c35f0465046608c81150fb2049407781d111d210cc36086e30722054c59e41d1822a1f64277881b067a0d846c8843305c5046608c87d921da091a0a7c4910f650466092833d01de04640e887cd000613bc2a48ef51aba1d3c041814f090e085424d84a3172d08566ae8ef50e9e020c1f880690c6d07460778215024a000c08c84ef1dea35743a7808303a1085626c84db133e2cf20e8c33d0922053e1af85050d120a2439e80e702d60bec31b84b2823313bc40d86cd0a121c04361824720d628d2050c4ef06c21cf2032c443088a074427f87d88007000c03280a10232049410b80e701de10147ee867c8233)) (q (ReplayFast.packedGroup 6 0x63c00780211ab206dc77a4021801e191400180b701120084033800f0d3609b43ec83550c863bd46ae8799208a408c30d8ed70e0e022c11083ad066e0dfc05c40b781120084033800f0d3609b43ec861b074e190c77a8d5d0f320544068873f0e2a0eda044c021001e09b43ec8315011206fc26b4021801e190c001826d0fb212bc010859f00ce3bd46ae81b7016e022c38382391c1e02e611e832914fd02de8228066804309b43ec806708de11b4007869b1f06210418a8331017200840688e431c6202da05cc067001e411418a826d0fb212bc00986431aba1c1c2df861d017101c60018a8680cf09b43ec817b1dea35740a8873f1022000c13687d9001e357477a81510e7e208c32181b7036a019c2cf80d10d3613fc1dd902900e2134c469841f1ba2088411e8aa3086a2a5a033c64304da1f646ae8ef502a21cfc068817b0d36208c24b84ff107e01c403384d30a8e107a045c0030ae6167c659400f8116036c3288013001e07dc007808b04da1f6425680db0302045a007c26d0fb2022c06d818106aa139c0eb8d75095a1db474687af088e003c82283ad0ea1022e045826d0fb209cc1aa81090c8e20bc2de829d0ba609e406c854f021e180c2f88020811703a40788ef502a2357439f813d0a9209b43ec876d0006022c51380cf146e298c534845714b5022e1dd808b0d6503a60018b33171217f45c18b0d01e23bd40a88d5d0e7e04f413687d90eda294407480030776159c74586dd0c0a28844118b7c81e3000c46940cf800641cc6248003160103260018b54818f000c33a40bf8602080410a4075800601d2056c00311d502860018b88812f0cac7db40958ff61132035c5ef0899003e7338c6c80130cac0f4400588061eaa001c00f0012000c0bc8003000a0792032c13502c9011605986c4805b0cec17e837280431f3c778801a801f0024002c0050cce003a00fc0190395003e0028021001e056c1b1801f09ba000c1558097017a0524005817d1649003e001800f004201145238431147d0086002802109e2007c26e83670c6e1e9c07380bb03c237ec3d14021805a000c0108005017a3d940a4800b02fa290a016c01f001e064c08a8491005a008403283651eca2872032c021003e003c75387270dbe1e747b28a6b0862297a010c2af001f190c007836709e2007c002809b07820714032802100d62cbc4cc81bd02461bda035c01f001e001404d84dd067e34bc1848de1090e126c1bc811314f901960078367003e0014001809b09ba050403282ab170e12bc1d8900910020fdc2a284470b1216d2032c3011a5d003e3218003000a026c0078045004228aa007c003000a007c0a08121149a000c090801f02820d0c2de809b09ba0c041b08139029e02ec14c85512016299a002c00f000a10c45ac4005801e00145b0400f801e001404a800304e60da40ba801f094601ac27784dd00c9025600282ae801f003c002801f032604542518f6500d600b627784dd06ce0a2479e850905561bdc37c80970cfe00b40ad8925165101ae21b8a46801f13bc002801f09ba064c08a84a300d6142437b86f91a4e19fc007836705123cf42d08097005a056c07f8925166900b66938d2b09ba0d0c3d182e703ea02b4016813f019d003e27785090e021b0c37b8d27014241ac3a5800f012902865298925143d00160d4864301e201ac00f8cad09ba0aac04b80a1000a2cac19f8de10936031a002c0a1195a05045bc80051725028665684dd0556025c517814114ad001626e82ab067e13bc180906b027220740ce90a101421ae405f80c9027e014c0cc81f5000903c60d4864301e103fe26e833f1bc210ac2478097025d03c607884a302b6007c26e84ef06ca0aac04b810b08562cb2078c0030242007c08a84a3068613740e2819309de142437b86f90e0234ac693867f0d861e8c173906b005a04fc10183671e9a403432780ad019f095c1c1401f8006074c0e18003013604ac06a80cf029205f4090863701ce007c4c7905113d9007e0e1814b0136007c01089be803f000c0a581c3013604ac06a863701e2165400f89db1ada21bc14f80fe803f000c0a581210386026c31b80e7035204ac06a80cf029205f426d801f139d03c60a581c30136000c0d4812b01aa033c0a4817d13ae12444cd830501e2275200fc11d03a21a240a9801e83a300844c3411d86c213bc19d83012142264c08e899083970c4c2e384168387274421589d28353174c081908d17f1061e05e866a82fb112413241538922025a0a5c14b03a6000a0a5c7870862274a0a4c7a7093a0372092c7cf08fd0476245824082330c1c1ff40f5866a157a000c407000103be2798ef881db0cec2e540d782b62bda04bc2c5012d02f606785ac816b13fc41e40b1869e1aba036c35705e90006015800080d70484001404582ea02c200fd0511391000e00f8ac70006190c00f8acd093602f405a80031dea04f42748045069601ac26c85fd06ce15e43ec821f1efe01b412440bd808a007c077843d1145011605e80b500d6136400f8ef5027a011457183670bfa10ac2bc8adb02a62baa022c0ef0006007c05a80451dea35743a7806b09e213641b382ab1332249407686f70c422ab2022c487008a035a076cef51aba1d3c0a88f2f069636dc0d481b702322b2205ec01f01de08fa05ac01f00d603b405e83431afa) (ReplayFast.packedGroup 6 0x2e44440874282b3083c17d838104d62e4430640e981d219042cf40e9890e190421181111f460624107827f0202041c0828dc30a86165c2b7864501d2097c0ac8bac81d308ec6c4826105f60c640cf80e901ad067e0b58003027a1d340cf8fb30cf2235435e837b042d03a685a862b02f62354074819d8bba32020c7d0331c8d041627387751efd009e68783d319fd005e0568337002e129c01390eb1b0a0b743a84027802e0cdc0fe80ad0c82129c280904303d23d9c1cd864509ca008c22e8d9908e6063c013817b0067235421688cc804f3214082823b00660b943a68e05004d04163ca8c7480670094162823b042600cc16e862b1922321c62e8c8f0bba0672019c1f7020a317c6308c690ac60eac6d08c210d8e00ca082c1050412158c0d38692831f000c4b78da702f710bc21d8b68826f08ec1224017866e04dc00b417581c2058c001860d063230c4604866301860c9a00bc0ad09ca14040f486410306076c72d85190a4e005a09bc175015a0e6c011850102c619143208e65026e076c30683190586146423d84ab0746165c3aa874282eb140429081db03d102b6056817c8187030c2b840ad815a052c21a8112815b05d4056818082eb05d432180c882eb008c00180ad06e20bfc6a6414b803a03c2056c01d0385008e7c19091015a12b40ba814b0046022c10c80c882eb02b4256909101e1052e05684ad043902b6056850108a1035e5b08b59086a232a056cf83019208747f6814b015a035c0a58fed20d61aec33f8d7d02ea02b40a5cf8321220874011818e815b0d7419f821d1f06424404583770d7619fc0bd814b1afa02b20bdc35d067e0ddc35d867f070a0724270817a843b42440e1421986f61aec33f8215842a063a0e4c33f1fee07240a7814d02f5085e46b842d11b108567fb817c82bf02f40808f6714f20ccc0c1818502be40b4311421186162a02084c1630211080e62582031785082e1dd83b5096d080e0ca8c2e83ef07dc634853b18bd07de29f853d193d029e25b80a707763c3439085a9116d07d662a83c318a507ae3078c8503cb182c54241e184da2e9a0e9c5fd091906c668385dd1a0906ae26686da82ff12b40abc26d13f503be00e865d01de2464415899681df1974077897f105627da077c0ef10561e1a077ce77128a0d7475387290dd21dcc07741199dee000a07ccb29028e27da026c4a1028e17f417f835f067613dc83584b90d1a1aec35e87e50cf618240b886ab0caa00ac16b81190a7e0132022c157003a011407c835d14f205ac5ae8ea70c1613cc39486e908ca2d6a0abca7902fe254c00e84e514f2060c0d580f902ae1aec33f89d11d3a2d6a0d5cf2f0f1d055e34889d081f33d945a640f38e3a13f4273874f02ae03cc3e240459eca0784022800301f206ac53c816b1cee06c44da41ab83561e4473b8afe83630cfc33641ab88ba39dc37a40f99cee2be2022ce7709fa1c747b28f6714f2424409080f90f0a0cc419581d3092a36640d581b1008a02e457c40458416011417941e19cee2bf20e9c4e50c7107461858d34821712ac08541cb8d061a0435286ad042d07165d98f3b1bc9022e04581c380ea03c20e0c34f066e169c3ef80d50365007e09483ef003e061a0dfc7210452133a0dec4491dde2674196829683670cb481b41a987aa38ca0bbc193038a4182001c00302ed0676001843e8333000c7de4191800623920c7c00313b106060018b2682fb000c5b3417b80062e820bcc00316d905d60018b1882b7000c522415380062af20a7c0031681052e00188c68293000c599414180062b2a09fc00315c104e600189e2825f000c4f741238006272a08ec00313e9046e0018882822f000c4d1411380062dd2085c4f70ed1042618e841d014a309a082cca9192a11dc61540ff985a0f2c61540ed815e047c82f40e9994a2f0c63381911935036603183be81a3104c233401d8006007205cc003003a19240688e7701721904592830109ca18e43c98b730bf62d7435e85810caa127c5b540d18c9202e41b08b2501a203b407482a10e3e12c45338a59029a046c06c40e989ca19043f08a6f01d22962076c3010e2e3cc435d867f1afa2e7a068c30106c21c7c25889f313d2190406887f30bf5036e04d859e81b3289440a8a08817302ac05c80d90c922c9206cc121000600742728301133e03643f080da81b30c044cf80d101d2040c8468a4317f2170c06c40e9860203a406c85c9137a0b1c58b40e98b020c045338a25093e3aa407640db972e0b1c4f440d989ee0c043b740d193f60b1c5d340b981722aec4d38003003a0d8430584f31d4e1ca439686e90d1e2ae4222848b09c203bc35a846102d60fec1d48a7909f620d450640cf80061c7c00e40b9933e2b22055c0030c82007204bc26d0fb23c7404b8f1a813f09b43ec8eff004709b43ec809f0f62008c37f80211aba0d64274821f0421008e13687d9095e027c3d886470bd216241be87070046111c2f68d66813f3bd405c81b3036e027c3be80ab016d02e60458c74813f09b43ec84af1dea02e413687d9019e027c0338c74819f35747978ef502a2201405984af09d2070423a83f6817306cc83340b780062d7a055c10501560f741ea8d028117000c839408980062b545478b3280cf000c1594021801e1a6c13687d906aa008413983691aae0b0c1a480d10f9e)))) (q (q (ReplayFast.packedGroup 6 0xc9a05cc5bf018e007432280bd1d4a190402383570fc23a3c09080a101f2008c315801b1fd202e4065842d1659032e01180cb13be27840e9898a8197008c065842d16fd032e1c4842d1701030e14880bb003a191405e8ea50c82011c1ab80cb01863a3c6cc817f0c5603e400d8fe901722ca45c78389171503e60418db4818703e406e81870006032c00e864116d20a4405d86451d4a030c03680fb9652012407d406d8c560074322835705ee01b415f831b0b6e02141de86950845030e00e80f901ba000c06582910b7e031c32280bd1d4a19040618f0d0776008c37f8071005a0214024831b00d903e6065801d0c820a443228ea506ae18ac7f480f881f7055c2718343039a1a0437080fb05fe207207dc0fb171d03fe30782c081f3000c02489fe81d30bbc72b40cb803a011c32080c70b7e0a440508003019604f45b4828f0176191405e8ea506ae366406b84870c56055c27181c70d0219e4070807301da069418684b705f632bc01a841d02660bc2070c1290206061c1b7869681431f846cc81b7036a0284094859f030e42fc03840d7856e0aea065c13d051e007427d80bd1d4a011c747816302c216cc15e81c118160d6c1fd801d0c822da414880bb1d4a0d5c065801d0c8a011c26880230c560e4c17889f717160bec3eb40cb803a19045b485af0176032c3c340c7818e16fc1d340cb89c6103c0e340c98bbe3372063c357003a37043a840c3806a0aa205bc04709ca070a056cbbb079a3252049c35f0cf5022e30588d0804f009c1e183cb1a1101de03b830d0612254203bc211124101c61f983c50045019e1c9802280bb177c640405b9e620c9419c4057850a0a1c014827104f50116322801c805f12dc287402d805a31041e18c3e805b0f2c1e98c3c801f3a9477b800e804702dc272805b169a015c0168b61008a28f4017835f12a6008c6d384f716b6201c4e88ea51aba3bd45ac8ac3017604f419e85b105aa195c58f85c30975016e32280b6800f13ec272874701860ebc4188479082a001a02bc0b70c82035a017c0b709ca3a3c011402d8c8202da011c6d50c162d72008c01d01e2004421a817c8043139c38981d7206601746eb401180ae000c0898643004601c40118113029601d40338115005a00842de8011053200bc16d831719b63354206817c8023019c2de8357002241bc02d829d052e08c413a905f062e2f5202dc06705b601047278167062e30c466a8cdf089e05e2017c317181100b603a811500e2190c04f802d01c200bc0a08c051c7a39ac02d8baa805b053c01681528047052c08a811301160c4c18a809f0046174c087807703f641bc06440238296022c18a81150626027c03b808b0296044c2de80ad029604541ab802301160c541b78313013e031c27f801120de37246618313037206b404985f2819316f41ab85d3053a09cc12886b7056902b614c825b1f65022e0a581130c86022a017c115005d022e08a808b18e9008e0a5811500460c7a02bc0570159030e280816f03cd02b60ad80ad018d01de0708bfb005f030c017813e80af07740c980cb003a0324078819900ea183418c8181018e18c435c86bb0cfe159c2c380b7042a01dc02b8bb88197190c08940c5860e2ca2060cc350bc230da05fc0bf18360f0c60e40bf87a60f2c60c40a984be167a051c08f1cc502861358eb904c102260fa83d30796314202cc103024d011e272801c8067086c6f18031807604aa016c031022a027c0168149008e048a016c02d022a027c0188033008e0162016c115013e00c40198047022e0d0401686a30d421ab435d80be805b045404f80310066011c08b8201068203141418325005a1aec355858b00b317f408e404789c61b22019c27f022a027c01880c5011204e42718033029a0282019c34103960732018c115011500be01781910196046a017c0c5018204ba012c5611c11005e211800781460094003801706d60db41958331004602b4001850108ba04040f184a7008e370c20f81d709a612140e7861b073e00cc6d38031047600bc6138c1f185630a4611831900b20b141098693184214fc104402f8006186c1cf8739042600bc17b8c9d0c56190464d85dd16c100c6054831b0a9500be012823b04260bdc3158a9d0aaa15ac0178ca7194631842ef81d4805f0eac368803118ca00bc6334033820200cc320817a806719040194047815a005c05180470072129c0f181010a02107c26984850c36190430e81c88147005c19880f9014603a207cc0ad0a0210a420186ea8147005c1b580230312028c3c58bc48147140400b81e30312112424280ad0c360434253864b00460404051836b06b6000c6dd86410c3a0f146d38fb310fa237c3fc88d681d3041c4018188802f005c01180ad1ece0cbc196864506a60d6483d817480932ca40a180f8802f39940c18017004602b400185010846107c6898101020e04440d58fa3020a129c0748159015207b40c2818f078a192c6c08049026e029407f418f8702369c63a4185815a008c322831a82b3008c05680171cca060c2808d130846107c0d584a701d204447d18101020e04140c48159034e19142808d13084604447d180ad066a19040568423094e008c18c8049030606241078501083e06ac2438101020e04140c2818f0c560bdc137819e831f063c0e4c3c501ad069e107826b00be) (q (ReplayFast.packedGroup 6 0x19145c7404d89ee064c08a833d009a0c2c594865701da170c76d80fd01a903ae0018d5d019a3bd40a880eb0c822e9c5b4854902322ca43228b8f0bfa0c0476d84b1036e019c07a8cfb1e422bba029c05300ad03ce0798bbb017e2f02079c0ad01e503d607a80c3017e2f8207acbdf015a33e2079c0c3193103b627381d881d30c2c69a833f0fc5037671c8e270255032e06580dc81cb039464c80b11945039605f80e1816e3252025c0690095037e5f480b117d9027e308861c80d709a413586f100d501d603a809e804b168c0128561054a1a7206ecc99011232aa06ac20b0845032e05f80a9192d032641d8d9880f70f0403d40c787820e62011c43b0045030e1ea8022817f0f4c01140bd87b6008a05cc3cd004502de1e58022816b0f2401140b18786008a056c3dd004502a61ec8022805700ac0d440a783260c0a02ac15101e5009602a8024813f045404f40a5816e2272050c4e70e2600e469e408987a2008a035cd8100e1017666d85e119b1012e2b6803181a20efa00ec05d18f9000600080d502aa0004018801d01aa3b0c3228076808f11e4068806a8063000406a8031007204aa018c00101aa00c401e812a806300741ab800101aa19043228ec300620a640d9804b0122011c18e862b04dd00c606a8030808f008c2cf8c8707a6323200dc42d00450006000801b024d00d60648c8c805b280c0b48a8a804f294c0b98b8e8037061c00e8001018e191432080471b3204ac00d862b004e04cc0da8035011231f40168023013a0c6a044c3ed015100d6095803518e901be1368aa0806b36640da80771d321832013c01d003618ac000810301fa0ff40638645017a3a941ab803506de009c18d831905b242d46a540278006009c3068bfd190e309c2048326806b00740958047020603f41fe8645017a19043f08e8f0132167c1b7902103d6367c14681c10b89009e0cb85a680370074000812b008e366406386410532006c009825d0b3d006e09583ed0027102c5b4800d98fe178463e4001818e0074320804706ae02ec0098751001a006c0808103030e047c00087e109a200d40388543004e15a470184830bb2180c10685a4804f000c00e83570ea213ec3228ea50c82107c269806d004e0b7c0c5813a80db067463f4035808e00743f0800309a236643228ea50c820ecc1f0841308363e642988027002b005463f4001803a011c00d8d99023e031c000801f005f034425b401f80da008a000c01d008e006c08f818701fa00341ab80130ea202ec06386411d1e000400f8f21077e395c038400181fa011c00e8e8f0326008c6cc810306ae1d443228ea50c8204542cf80711ca611e420d83bf089611a479081bb05f60ba40008b6902fe14cc5ab40018b0206c46798bc900022f6a00dc00d003a0d5c0098751017a011c6cc812900361f8474780f901d602640d780f5037e04ea00dc129003a011c6cc800d06ae004c3a880c71d4a190400d802f04f209cc13b803507c636a421140358006008c2cf8034805f006c0018129001a007400980c71d4a190404e8023005e00d601a8c7c805f007432080470a8600ba01ac57f00de178402483d3185100b61e98c768037000c094801d008e3664006835700261d4406384fb017a19042ff8601006a134414980e900460a8c04483ef041a02c400d82fb082206f4016816b025201cc00e80471b32121c3228ea50c82068c63e86790d7a0dec4e781450b022e2a044cdf1014d00d600e83570ea20b7c09480471b32191405e84b7006a02741f1872102761e54030c07718e9009e07d8b68801b0074023835700261d44006802700c23a946cc8129036a058c25b82eb05da02741f6823d03d5018600e804706ae004c3a880c7017a190407e8187023e04d423c807100c21f842e387ca80c3003400e804706ae004c3a880c7023e03f40c3813508f201c427d84d5080236640818ea502c612dc2ff82eb05da07fc0e281ea804f00741ab80130ea2031c27d8ea50c82011c01380fd030e047c09a84d508f21004038854304aa15bc05080df02c5009e006801d008e0d5c00987511d4a366409481b500c2058c25b82ed1a4202741398230801b0074023835700261d447528e8f044e00340138047003a3a3c1ab87511d4a04a4268825302c63db42ff86010ed60a4a006c047003a3a3c00980c709f63a940c3800d023e04d46058479016a10040b180710ad614c2013c01d017a3a943208047003a3a3c09484d102c616cc29582eb0c020bb40748262802702ec063801d0c8a02f47528641008e0d5c13f85bf05220a3c06180b9002618ac05280ed1b3202b4268816301ca05842d98023005e0b1415e81c10a56057c178823b0e160dbc15082b50822009c66280bf011214f402981ef0d261a642c081f118e102b600e80471b320d5c75280bd0c8a12dc01a809d0266058c18d82f0814b0074009828f0c8a0d5c15d80e080db0e2c056401381760a4406180b9017a0d5c315801305ee3fa43d5818700d9004e00e86410b7e02ec14880c30172000c32280131d4a061c06e849d005e04a40428061063a08f4084402f8dfe12a42cb4013803a1914315829109f63a940238013019603fc2db802f003a191475280471b32000c18c860d184e0414076809d07da413c11b823d0149041615d818b0a95032e00183190c1a13440118c27085a) (ReplayFast.packedGroup 6 0x24006809b19c602c42088ce8801b176c00484b7010602642cf801504520392004c10f001a02741f68009012e0c7425a805c80130434243810f022e0034039809d017a025c18e84b503c2002401384df16d100260f0800902ee055a013cb2903c2051c0148b8f004e068433b8b9c80532ca40a38029197201140bb89fa805303bc537400d821e043463f800d0052058c05080970e0e0c7425a8f210bc2361c66c402980520034087810d000631fc08a803f1dea0124015811518660f7c1f382db18f230d429a8c5a807f0034094810d18fe178403680a918f900a6006810f021a000c63f803f009e0144096812900da02a40144051863a03d201fc1290256043c0868c7f02c600fc05a80a10bba01945ee400d801a2eda027cef500922eba014cbb117b61784024400d821e00340518029015e04a2014c12902c6059409a80b51d2e014a006c23b021e04340018c7f18b6013c0068ef500923092006c539005204a408a806d083631e4028807b0cbe35a46bf82070b62031c00683e718ed01f662281951849013e03e81290256043c0868003007e0284027819b18ea320c00682590f5a041a027c10f02c602d408b804f18fe177462780658236019203ec23b021e04940868c7f18b601f459482cf184901f60148129022a01b420d8c7900a201ec32f8d691afe163c060807d07ce30ca092c5f90e0e058a07ac4b51771019620a8064815f3bd409580af01ab000407140bd821e000a054c1030a2d013605e80a91b12013205ec0a9017a2fac05b8bf2817b02b405c8d0c8153035464d83a1024a02a41dc80bd0832192c07a8d891886065462b40bd9b1202f2092c0a917ce36245f940a9815a2f9c09280a917e104961d084710c96080c07ac00302320e8206fc0b7015a2fb2065c0df018602e4680407f81ba032c03f80ab019b15b404940c58ad2024a033c12b025202bc000809b01ba01c403480c51dea038c0058067023242c423c40c580d202bc000803f01c61d3c033c125096d0096066809b1eba047c0da80030156007409e814104760214076814301ea00545b480c500ce1c2c0a28ccd19ca339c0128c12828b101c05f8cf282873d7407241419eba381c03180e4827b024c2cf8f21010a1492092c09b01a10286087865d02c5006600c80cd014103860708ce280cf323405f8c86803b043400e403199920ee4018401d9b0a0074045814101c9007600e81090115007609080db090e024c0a280970c56022c0a18031025201cc03180d9024a37bc23384110006100c2e085251dea04f4642801d018a2ca40d286790d7a052464c867300cd052605f8615193d0516000808a806301a40184121813604820a1c03d0e4905062f48109012502261f286ef025101fe044807e820f041c63b840718fd01d614c8074824b026c092408d8226023203fcc9701623282033cb8b00ce2da2008c07f00210116022801081db03b400840c981920042050c0a10021001e003801080430084008410b8216004209fce91002104ee22880108273129c00841378fc20042099c7ef002104c63bc8010825f1344008412d9cfa0042092ce8f0021048e712801082433664008411d89f2004208dc50b002104662568010822f12ac008411389f60042087c4b100210436320801081b7143400840b589ce004204dc4e500210236046809b016a328406e80b1192d02d6046809b01ba022605a808919290236008809b011a026408683e50ada3a4406d85e70b3a1bf430d80f70249036e06d810d8136037406541098002147a01ac4b5063a00d205ec0bd1a21041e08a8c5b18ee2edc0988c6a81fb03f406180bf17e903f668580ad17d103c601e807080cb019426a408b81fe022c46640938b3e024c2cb40db8132036a069c23d1c8a249a021c96d007b00f402140978c8a0042045c01b01fe235203ac28101f901861af829b03bd010e021812a80ab183c0458c84801f1c1404986fe801307e40308075001e13f4273809700aa1c4c0eb80d3019a0fac004407580c207e403a878501e1018608381f900c1041e0fc831a8027047c20d85eb0025041608280bf01623432082cd05016e33f207fc023124503f62058ac481eb104425b407f800201fc3a840938b22164c0498b6901ea019c5b740fb8132035a07ac54518ed035e5dd80b9192903560618bc280af177402b40938b26008c0a585930a8215142728d9918fe31dc2ee80c3016232045db8c7908220f92043c04d0bba339c0618bdc80af339c0588cec809b013405880b917cd013667e80c317d50116022804c80a7377477d847900e1013602b80e700a6035452784f709ce39c4569804d0206124c585405786b2014c0268b8109ce39c4569801b093a32bc0768ed1151a422c598405380ae03ac001830b009a3bd406b8361027a03ac76d848709ce39c40298a190e762ab4081812900e619ec19d8abb01da021c25b4053809a3bd406b836106ea1aec35085b11aba02ec165813d1db6121c08a801b093a03b42eb812d00a6290416a8a3480a70cf414381f309ee31bc04980531019015e76d848706c2139c7388adf067a013441b81151aba3bd405d813d01ae298427b80eb00060c2c474875f0d1a31bc32b80930bba1aec0b8816d0d42015a075cef51aba03e43a7404d8c82013453780d581ae3bd2026cba709ce39c457580eb009a))) (q (q (ReplayFast.packedGroup 5 0x86008809b025e1d9c4c9801f84fe03a200ec4f502e6018200cc0770de6062a009c00120fe0292008c01d0026007c014807f01b600640178127011e035400e80111de9007e00e807f01b6006401080f70806009c212401d80620064094804b00fd006601d804301260424062801301ba108c00f825d023e01d2008c07f00520064009808501b617346ae8025003a004201dc0dd01ca007c027801f002609742f480dd00e9007e06e801e802700f42cf8013009a00ec027c11f17a500ee01e859f009a17a401480dd02ba00ec03a404d81ba007c009c07f007a00a4009804b81b6012a021c0dd01c900f603f80db0086037401480e501a2004a018c0dd01e50086014811d0079005600a89a8801f02d4018800d00421df4038800f002d00c62388030805b00b4546404980fa2eda022c23b063a034a01bc0370635010e00684b6807f00340904029819e00360878029021a3624006803e8053043c006811900520e84079400d821e010c006808c80870434045403f803e03340794039808a1f62010c0210072017c3168cc8807b12dc03f4029805202e40568ca2806f0dac0c5402b8226107a014cbc1016e2ef200aca7514e220ac48d40138252049c0318036801b043c08c8015001a004c02180290c8600ac04c8321190a08140f2830919a900ae08781190056004a014c10f0232004c0448043002a03ec2cf4013821e037401480830232043c009803d045200fa01ec10f01c9004e00a810f01c2043c08c8029007a004c08781190052020c09380e50452044c21280b3000203ac2e0403d821203640724029801a0054087811900d601340878119002a0034027806b025200f43928049005214547dc892700dd013e03581290c1e013401e87250bd6106c14f892703ca037c67b404d8c1e01c407e86f100f20792024c03d074900ae044804300990036024810f01ba06e40948119001a167c0388069077e04242bb80290055003608781b90626019c024810f01ba06e408c8089013e024c0658109001a0a2a024c10f0372037408c80490112013600a80d6809304a4038841b007f00742f5402b851603f200ac10f023200fc00a80bf0162328c08780b1007e046400a802b021e0264086859e802b022407c82290bd600540a28b68807f043c00e402b81862ef2014c04d0bc200545ed80b91b5a33a2006c00d00520054094841b00e2002406e4029801200342ed80c5012615b40218086801b00a400680090056041400a80630452036c208402b805200342ed8009012615b467580b119c9003600680298012389a013c063082208a2006c5db0012003406280930ada015a006c5e1002a) (ReplayFast.packedGroup 4 0xc7401985071bc9002e11d812901ee04ac000809b0022127407683530026038c3dd80a500160104300804701e23d0c0834015800a04a408180f70256025c0008113027600a40018011093a006400a80ed04ce038c0c6804880270044089812b00021274076812901ee038c005809b0c56007c20980130a8203c200ac00102260044004851f0472376c00a801d0a820f8425e401d80520c6413540158052000c28380350041001604b8001013600a40018011093a006404e8005004200540ec803902de029c18e8c4d02e6280200ac0290006006400a801d00590016008811302760fa41f683e301220274000809b093a0014315862f001203b43008e0b004a100c0718074804b004424e80ed01220274014811309aa3164015824f176a38646cf4005822604ec0088005014a0022002c0110226025c09d83ed01220274000809b093a147c7d38633004a009c0028c58804f004424e80ed0a3e00a417b826700b208d46cf402580220274014849d01020112010ca0b153e05a4550401981360044014812f057629e40808f67013a00dc00c8c74803f025426a401d803a004405a812f00720cf40e8401d8022007404d812f06c2007c4f68807173d00762d88011013604bc0108025003a0c2c02d89f2804b004404d812f00420d7c00e880713ad)) (q (ReplayFast.packedGroup 3 0x1f62008cbe30009003e0868786801704345ab4007821a2da2002c0970002232400088cf007e001c0028001111500160008003000a3fec4684005821a0004002808a800f001c001800106c2201c43c40078002002c452800700a9002e005810d0002233446a85b100060c2c6ae813301760b2c458400b821a000446a88cd00061d9c13f830b06c203a41ba87d90d72349c353801b022e0ec4005801701ce04442e18ddf10e900260008008800f1db4003400b9fea3e2c3d04009822e003a002c3670215000605580010022045c1d88139019204fc71d81031be9000608980110052025c09d8001000a005411d800b0012) (ReplayFast.packedGroup 2 0x121001a000c04b800700020014004800a800b001c0918001800a000451d4007802200060038001001d004600389ce8003004c77981310001001e003800b8c920002003c01500160c2c1b08011000d00560988012800b0014098809b00023fec09b8002800b043407f80048027008c00240018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25024 : (runProg 6 (evenMask 217) (s25024,get4 s25024 0) p25024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h24 h27 h40 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s25024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4479 u27 27) u91 91) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z894,(R (R Z5196 u27 27) u91 91),Z894,Z894⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6939 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u126 Z2990 126)⟩,⟨⟨Z167,(R Z4761 u106 106),Z167,Z167⟩,⟨Z1114,(R (R Z5352 u27 27) u91 91),Z1114,Z1114⟩,⟨Z2239,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z2239,Z2239⟩,Z3454⟩,⟨⟨(R u103 Z335 103),Z4915,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u60 Z1426 60),(R (R Z5527 u27 27) u91 91),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2421 109),Z7739,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3764⟩,⟨⟨Z547,Z5042,Z547,Z547⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5719 u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u60 Z2645 60),Z4146⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4532,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,Z5225,Z933,Z933⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7188 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u60 Z3072 60)⟩,⟨⟨Z188,(R Z4790 u102 102),Z188,Z188⟩,⟨Z1148,Z5404,Z1148,Z1148⟩,⟨(R u60 Z2258 60),(R (R Z7454 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3528⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4940 u27 27) u91 91),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1470 29),(R (R (R Z5589 u27 27) u91 91) u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2512 113),Z3875⟩,⟨⟨Z589,Z5082,Z589,Z589⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5797 u102 102) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R Z2680 u124 124),(R (R Z4206 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4608 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,(R (R (R Z5251 u27 27) u91 91) u106 106),Z993,Z993⟩,⟨(R u40 (R Z2053 u39 39) 40),Z7259,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z261,Z4828,Z261,Z261⟩,⟨(R u93 Z1299 93),(R (R Z5443 u27 27) u91 91),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2299 45),(R (R Z7506 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3618⟩,⟨⟨Z466,Z4973,Z466,Z466⟩,⟨(R u29 Z1505 29),(R Z5620 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2549 113),(R Z4013 u102 102)⟩,⟨⟨(R Z616 u80 80),Z5116,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1818,(R (R Z6787 u16 16) u80 80),Z1818,Z1818⟩,(R Z2783 u102 102),Z4270⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4739 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1036 u88 88),(R Z5279 u102 102),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2210,(R (R Z7402 u16 16) u80 80),Z2210,Z2210⟩,Z3357⟩,⟨⟨(R Z297 u102 102),Z4864,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1343,(R Z5476 u102 102),Z1343,Z1343⟩,⟨(R u45 Z2336 45),(R (R Z7645 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3710⟩,⟨⟨(R Z507 u106 106),(R Z5005 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5668 u27 27) u91 91),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2588 49),Z4084⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5142,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1852,Z6833,Z1852,Z1852⟩,(R u40 Z2852 40),Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4490 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,Z5202,Z907,Z907⟩,⟨(R u40 Z1937 40),(R (R Z6971 u24 24) u88 88),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨Z175,Z4771,Z175,Z175⟩,⟨(R Z1121 u24 24),(R Z5364 u102 102),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2243,(R (R Z7435 u16 16) u80 80),Z2243,Z2243⟩,Z3460⟩,⟨⟨(R u103 Z342 103),Z4924,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u60 Z1431 60),(R Z5535 u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7756,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3799⟩,⟨⟨Z560,(R (R Z5061 u27 27) u91 91),Z560,Z560⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5733 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2660,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4564 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z959,Z5231,Z959,Z959⟩,⟨(R u103 Z2029 103),(R (R Z7192 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z192,Z4803,Z192,Z192⟩,⟨(R Z1170 u24 24),(R Z5422 u102 102),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u60 Z2262 60),(R (R Z7458 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3540⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4952,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5594 u27 27) u91 91),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2516 113),Z3883⟩,⟨⟨Z594,(R (R Z5090 u27 27) u91 91),Z594,Z594⟩,⟨Z1765,(R (R Z6716 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2719 113),Z4216⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4652 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1003,Z5258,Z1003,Z1003⟩,⟨(R u109 Z2122 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3319⟩,⟨⟨Z265,(R (R Z4838 u27 27) u91 91),Z265,Z265⟩,⟨Z1310,(R (R Z5448 u27 27) u91 91),Z1310,Z1310⟩,⟨(R u109 Z2313 109),Z7533,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3633⟩,⟨⟨Z476,Z4980,Z476,Z476⟩,⟨(R u93 Z1528 93),(R Z5634 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2554 113),Z4028⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5121,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u40 Z1823 40),(R (R Z6794 u24 24) u88 88),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u63 Z2796 63),Z4292⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4744 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1040 u88 88),(R Z5293 u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2219,(R (R Z7408 u16 16) u80 80),Z2219,Z2219⟩,Z3385⟩,⟨⟨Z308,(R Z4883 u106 106),Z308,Z308⟩,⟨Z1348,(R Z5490 u106 106),Z1348,Z1348⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7654 u24 24) u88 88),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3719⟩,⟨⟨(R Z511 u106 106),(R Z5012 u102 102),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1581 93),(R (R (R Z5676 u27 27) u91 91) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2602 113),(R Z4096 u106 106)⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5151,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1859,Z6846,Z1859,Z1859⟩,(R u128 Z2877 128),Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4494 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,Z5211,Z922,Z922⟩,⟨(R u103 Z2015 103),(R (R Z7078 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R (R Z3049 u91 91) u124 124)⟩,⟨⟨Z180,(R Z4775 u102 102),Z180,Z180⟩,⟨Z1140,(R Z5373 u102 102),Z1140,Z1140⟩,⟨(R u60 Z2248 60),(R (R Z7440 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3467⟩,⟨⟨(R u103 Z346 103),(R Z4928 u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1451,Z5547,Z1451,Z1451⟩,⟨(R u49 Z2490 49),Z7818,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3829⟩,⟨⟨(R Z564 u91 91),(R Z5066 u106 106),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5743,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2667,Z4170⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4594 u102 102) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z983 u91 91),(R Z5238 u102 102),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u40 Z2044 40),(R (R Z7227 u24 24) u88 88),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R u65 Z226 65),(R (R Z4814 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),(R (R Z5431 u27 27) u91 91),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2286,(R (R Z7474 u16 16) u80 80),Z2286,Z2286⟩,Z3589⟩,⟨⟨(R u65 Z434 65),Z4960,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),Z5602,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2521 113),Z3976⟩,⟨⟨Z601,Z5097,Z601,Z601⟩,⟨(R u103 Z1796 103),(R (R Z6752 u24 24) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2750,Z4230⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4659 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1017,Z5263,Z1017,Z1017⟩,⟨Z2157,Z7353,Z2157,Z2157⟩,Z3325⟩,⟨⟨Z281,(R (R Z4843 u27 27) u91 91),Z281,Z281⟩,⟨Z1328,(R Z5457 u106 106),Z1328,Z1328⟩,⟨(R u109 Z2319 109),(R (R Z7572 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3644⟩,⟨⟨Z486,(R (R Z4991 u27 27) u91 91),Z486,Z486⟩,⟨(R u93 Z1532 93),(R (R (R Z5656 u27 27) u91 91) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2558 113),Z4058⟩,⟨⟨Z715,(R (R Z5128 u27 27) u91 91),Z715,Z715⟩,⟨(R u40 Z1829 40),Z6807,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u103 Z2819 103),(R (R Z4321 u27 27) u91 91)⟩⟩,⟨⟨⟨Z139,Z4752,Z139,Z139⟩,⟨(R u29 Z1050 29),Z5316,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2224,(R (R Z7417 u16 16) u80 80),Z2224,Z2224⟩,Z3422⟩,⟨⟨(R Z325 u39 39),Z4906,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1355,(R Z5512 u102 102),Z1355,Z1355⟩,⟨(R u45 Z2386 45),(R (R Z7669 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3739⟩,⟨⟨Z517,Z5017,Z517,Z517⟩,⟨Z1606,(R (R Z5693 u27 27) u91 91),Z1606,Z1606⟩,(R u113 Z2612 113),Z4108⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5161 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1866 u104 104),Z6864,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u113 Z2928 113),Z4453⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4516,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,Z5216,Z927,Z927⟩,⟨(R u103 Z2021 103),Z7128,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u60 Z3062 60)⟩,⟨⟨Z184,Z4785,Z184,Z184⟩,⟨(R Z1144 u88 88),(R Z5386 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2253,(R (R Z7447 u16 16) u80 80),Z2253,Z2253⟩,Z3498⟩,⟨⟨(R u40 Z357 40),Z4933,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5567 u106 106),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u113 Z2508 113),Z3861⟩,⟨⟨Z569,Z5075,Z569,Z569⟩,⟨Z1735,(R Z5769 u106 106),Z1735,Z1735⟩,(R Z2676 u124 124),Z4190⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4600 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z988 u91 91),Z5243,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u40 Z2048 40),(R (R Z7234 u24 24) u88 88),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z244 u77 77),(R Z4819 u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1199 u88 88),(R Z5436 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2293 u124 124),Z7490,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3614⟩,⟨⟨(R u65 Z447 65),Z4968,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,(R Z5610 u106 106),Z1500,Z1500⟩,(R u49 Z2529 49),Z3996⟩,⟨⟨Z611,(R Z5106 u102 102),Z611,Z611⟩,⟨(R u103 Z1808 103),(R (R Z6782 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u126 Z2771 126),Z4239⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4734,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1024,Z5271,Z1024,Z1024⟩,⟨Z2161,(R (R Z7398 u16 16) u80 80),Z2161,Z2161⟩,Z3337⟩,⟨⟨Z290,(R Z4850 u102 102),Z290,Z290⟩,⟨Z1335,(R Z5466 u106 106),Z1335,Z1335⟩,⟨(R u45 Z2330 45),(R (R Z7637 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3690⟩,⟨⟨Z497,(R (R Z4997 u27 27) u91 91),Z497,Z497⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z5663 u27 27) u91 91) u102 102),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u49 Z2577 49),Z4066⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5133 u27 27) u91 91),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u40 Z1835 40),(R (R Z6822 u24 24) u88 88),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R Z2835 u127 127),Z4355⟩⟩,⟨⟨⟨Z163,(R (R Z4756 u27 27) u91 91),Z163,Z163⟩,⟨(R u93 Z1082 93),Z5329,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2235,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z2235,Z2235⟩,Z3434⟩,⟨⟨Z331,Z4910,Z331,Z331⟩,⟨Z1359,(R (R Z5521 u27 27) u91 91),Z1359,Z1359⟩,⟨(R u109 Z2409 109),Z7691,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3759⟩,⟨⟨Z539,(R Z5025 u102 102),Z539,Z539⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5710 u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2616 113),Z4138⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5178,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1870 u104 104),(R (R Z6889 u24 24) u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2946,(R (R Z4472 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4486 u27 27) u91 91) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z896,Z5197,Z896,Z896⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6941 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z172,Z4763,Z172,Z172⟩,⟨(R Z1116 u24 24),(R (R (R Z5354 u27 27) u91 91) u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2240,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z2240,Z2240⟩,Z3455⟩,⟨⟨(R u103 Z336 103),Z4916,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1427,(R (R Z5528 u27 27) u91 91),Z1427,Z1427⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7748,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3767⟩,⟨⟨Z551,Z5057,Z551,Z551⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5720 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u60 Z2646 60),Z4148⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4538,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,(R Z5226 u102 102),Z934,Z934⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7189 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z189,Z4800,Z189,Z189⟩,⟨Z1161,Z5408,Z1161,Z1161⟩,⟨(R u60 Z2259 60),(R (R Z7455 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3530⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4941,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u29 Z1473 29),(R (R (R Z5591 u27 27) u91 91) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2513 113),Z3880⟩,⟨⟨(R Z590 u16 16),Z5083,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1761 u102 102),(R (R Z5798 u102 102) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u49 Z2682 49),(R (R Z4208 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4649 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z997,(R (R Z5252 u27 27) u91 91),Z997,Z997⟩,⟨Z2083,Z7278,Z2083,Z2083⟩,(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨Z262,(R Z4829 u102 102),Z262,Z262⟩,⟨(R Z1304 u91 91),(R (R Z5444 u27 27) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2302 45),Z7516,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3619⟩,⟨⟨Z471,Z4974,Z471,Z471⟩,⟨(R u29 Z1506 29),(R Z5621 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2550 113),(R Z4014 u102 102)⟩,⟨⟨(R Z617 u80 80),Z5117,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u40 Z1819 40),(R (R Z6788 u16 16) u80 80),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2787,Z4276⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4740,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1037 u88 88),(R Z5280 u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2211,(R (R Z7404 u16 16) u80 80),Z2211,Z2211⟩,Z3359⟩,⟨⟨(R Z298 u102 102),(R (R Z4869 u102 102) u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1344,(R Z5477 u102 102),Z1344,Z1344⟩,⟨(R u45 Z2338 45),(R (R Z7646 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3713⟩,⟨⟨(R Z508 u106 106),Z5006,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1567 29),(R (R (R (R Z5673 u27 27) u91 91) u102 102) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2589 49),(R Z4086 u102 102)⟩,⟨⟨Z767,Z5143,Z767,Z767⟩,⟨Z1853,Z6841,Z1853,Z1853⟩,(R (R Z2862 u24 24) u64 64),(R Z4386 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4491 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z908,Z5204,Z908,Z908⟩,⟨(R u40 Z1940 40),(R (R Z6975 u24 24) u88 88),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z176,(R (R Z4772 u27 27) u91 91),Z176,Z176⟩,⟨Z1127,(R Z5366 u106 106),Z1127,Z1127⟩,⟨(R u60 Z2245 60),(R (R Z7437 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3462⟩,⟨⟨Z343,(R (R Z4925 u27 27) u91 91),Z343,Z343⟩,⟨(R u60 Z1432 60),Z5536,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u128 Z2467 128),Z7757,(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3800⟩,⟨⟨(R Z561 u91 91),Z5062,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5734 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2661,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4568,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z960 u27 27),(R (R Z5235 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u40 Z2041 40),(R (R Z7193 u16 16) u80 80),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨Z193,(R Z4804 u102 102),Z193,Z193⟩,⟨(R Z1172 u24 24),(R Z5424 u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2273,(R (R Z7468 u16 16) u80 80),Z2273,Z2273⟩,Z3564⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4953,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1484 93),Z5598,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2517 113),Z3884⟩,⟨⟨Z595,Z5092,Z595,Z595⟩,⟨(R Z1786 u39 39),(R (R Z6719 u24 24) u88 88),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u113 Z2720 113),(R Z4220 u102 102)⟩⟩,⟨⟨⟨Z87,(R Z4654 u106 106),Z87,Z87⟩,⟨Z1004,(R Z5259 u102 102),Z1004,Z1004⟩,⟨(R u109 Z2128 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3320⟩,⟨⟨Z267,(R (R Z4839 u27 27) u91 91),Z267,Z267⟩,⟨Z1315,(R (R Z5449 u27 27) u91 91),Z1315,Z1315⟩,⟨(R u109 Z2314 109),(R (R Z7567 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3635⟩,⟨⟨Z477,Z4981,Z477,Z477⟩,⟨(R u93 Z1529 93),Z5639,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2555 113),Z4036⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5122,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u40 Z1824 40),Z6795,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u63 Z2802 63),Z4298⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4745,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1041 u88 88),(R Z5294 u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2220,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z2220,Z2220⟩,Z3386⟩,⟨⟨Z314,(R Z4884 u106 106),Z314,Z314⟩,⟨Z1349,Z5495,Z1349,Z1349⟩,⟨Z2382,(R (R Z7655 u24 24) u88 88),Z2382,Z2382⟩,Z3722⟩,⟨⟨Z512,(R Z5014 u106 106),Z512,Z512⟩,⟨(R u93 Z1582 93),(R (R (R Z5687 u27 27) u91 91) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2603 113),Z4100⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5158 u102 102) u106 106),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1860,Z6851,Z1860,Z1860⟩,(R (R Z2889 u88 88) u104 104),(R (R Z4422 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4495 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z923,Z5212,Z923,Z923⟩,⟨(R u103 Z2016 103),(R (R Z7108 u24 24) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R (R (R Z3050 u91 91) u124 124) u127 127)⟩,⟨⟨Z181,(R Z4777 u106 106),Z181,Z181⟩,⟨Z1141,Z5377,Z1141,Z1141⟩,⟨Z2249,(R (R Z7441 u16 16) u80 80),Z2249,Z2249⟩,Z3488⟩,⟨⟨Z347,(R Z4930 u106 106),Z347,Z347⟩,⟨Z1453,(R (R Z5552 u102 102) u106 106),Z1453,Z1453⟩,(R u49 Z2505 49),Z3830⟩,⟨⟨Z565,Z5067,Z565,Z565⟩,⟨Z1723,(R (R Z5754 u102 102) u106 106),Z1723,Z1723⟩,Z2670,Z4171⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4595 u102 102) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z984 u91 91),(R Z5240 u106 106),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u40 Z2045 40),(R (R Z7228 u24 24) u88 88),(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨(R u65 Z227 65),Z4815,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1196 u88 88),Z5432,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7476 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3591⟩,⟨⟨(R u65 Z440 65),Z4961,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),Z5603,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2525 49),Z3980⟩,⟨⟨Z605,Z5098,Z605,Z605⟩,⟨(R u103 Z1797 103),(R (R Z6779 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u126 Z2762 126),Z4232⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4675,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1018,Z5264,Z1018,Z1018⟩,⟨Z2158,Z7356,Z2158,Z2158⟩,Z3328⟩,⟨⟨Z284,(R (R Z4844 u27 27) u91 91),Z284,Z284⟩,⟨Z1329,Z5458,Z1329,Z1329⟩,⟨(R u109 Z2322 109),Z7582,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3672⟩,⟨⟨Z488,(R (R Z4992 u27 27) u91 91),Z488,Z488⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5657 u27 27) u91 91),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,Z2574,Z4061⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R (R Z5129 u27 27) u91 91) u102 102),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u40 Z1830 40),Z6812,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u103 Z2823 103),(R (R Z4322 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,Z4753,Z141,Z141⟩,⟨(R u93 Z1070 93),(R Z5318 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2225,(R (R Z7420 u16 16) u80 80),Z2225,Z2225⟩,Z3427⟩,⟨⟨Z328,Z4907,Z328,Z328⟩,⟨Z1356,(R Z5514 u106 106),Z1356,Z1356⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z7673 u24 24) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3741⟩,⟨⟨Z519,(R (R Z5022 u102 102) u106 106),Z519,Z519⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5694 u27 27) u91 91),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2613 113),Z4124⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5172 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1867 u104 104),Z6869,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u113 Z2934 113),Z4455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4518 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z930,Z5218,Z930,Z930⟩,⟨(R u103 Z2022 103),Z7131,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u60 Z3066 60)⟩,⟨⟨Z185,(R (R Z4787 u27 27) u91 91),Z185,Z185⟩,⟨(R Z1145 u88 88),(R Z5397 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u60 Z2254 60),(R (R Z7448 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3501⟩,⟨⟨(R u40 Z360 40),Z4937,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5568 u106 106),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R u113 Z2509 113),Z3864⟩,⟨⟨Z573,(R (R Z5076 u27 27) u91 91),Z573,Z573⟩,⟨Z1736,(R Z5770 u106 106),Z1736,Z1736⟩,Z2677,Z4196⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4602 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R (R Z5247 u27 27) u91 91),Z989,Z989⟩,⟨(R u40 Z2049 40),Z7241,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z247,Z4822,Z247,Z247⟩,⟨Z1254,Z5437,Z1254,Z1254⟩,⟨(R (R Z2294 u106 106) u124 124),Z7495,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3615⟩,⟨⟨(R Z455 u77 77),Z4969,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1501 29),Z5613,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2530 49),(R (R Z4002 u27 27) u91 91)⟩,⟨⟨(R Z612 u80 80),(R Z5108 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u103 Z1809 103),(R (R Z6783 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2773,Z4240⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4736,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1029,Z5272,Z1029,Z1029⟩,⟨Z2162,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z2162,Z2162⟩,Z3339⟩,⟨⟨Z294,(R Z4852 u106 106),Z294,Z294⟩,⟨Z1336,Z5469,Z1336,Z1336⟩,⟨(R u45 Z2331 45),(R (R Z7638 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3691⟩,⟨⟨Z499,(R (R Z4998 u27 27) u91 91),Z499,Z499⟩,⟨Z1553,(R (R (R Z5665 u27 27) u91 91) u106 106),Z1553,Z1553⟩,(R u49 Z2578 49),(R (R Z4074 u27 27) u91 91)⟩,⟨⟨(R Z722 u77 77),(R (R Z5134 u27 27) u91 91),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u40 Z1836 40),(R (R Z6823 u24 24) u88 88),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2840,(R (R Z4373 u27 27) u91 91)⟩⟩,⟨⟨⟨Z164,Z4757,Z164,Z164⟩,⟨(R u93 Z1083 93),Z5341,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2236,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z2236,Z2236⟩,Z3437⟩,⟨⟨Z332,Z4911,Z332,Z332⟩,⟨Z1413,(R (R (R Z5523 u27 27) u91 91) u102 102),Z1413,Z1413⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7694,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3760⟩,⟨⟨Z542,(R Z5036 u106 106),Z542,Z542⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5711,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2617 113),(R (R Z4142 u27 27) u91 91)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5179,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1871,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1871,Z1871⟩,(R u60 Z2949 60),(R (R Z4474 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4487 u27 27) u91 91) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z905,Z5198,Z905,Z905⟩,⟨(R u40 Z1925 40),(R (R Z6947 u24 24) u88 88),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2999⟩,⟨⟨Z173,Z4764,Z173,Z173⟩,⟨(R Z1118 u24 24),(R (R Z5357 u27 27) u91 91),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2241,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z2241,Z2241⟩,Z3456⟩,⟨⟨Z340,Z4922,Z340,Z340⟩,⟨(R u60 Z1428 60),Z5532,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2435,Z7754,Z2435,Z2435⟩,Z3773⟩,⟨⟨Z556,Z5058,Z556,Z556⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5721 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u60 Z2648 60),Z4152⟩⟩,⟨⟨⟨Z35,(R Z4556 u102 102),Z35,Z35⟩,⟨Z936,Z5229,Z936,Z936⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z190,(R (R Z4801 u27 27) u91 91),Z190,Z190⟩,⟨Z1167,Z5418,Z1167,Z1167⟩,⟨Z2260,(R (R Z7456 u16 16) u80 80),Z2260,Z2260⟩,Z3531⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4942,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1474 29),(R (R Z5592 u27 27) u91 91),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2514 113),Z3881⟩,⟨⟨(R Z591 u16 16),Z5088,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1762 u106 106),(R Z5838 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2708 113),Z4209⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4650 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z998,(R (R Z5253 u27 27) u91 91),Z998,Z998⟩,⟨(R u45 Z2084 45),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z263,(R Z4831 u106 106),Z263,Z263⟩,⟨Z1307,(R (R (R Z5445 u27 27) u91 91) u102 102),Z1307,Z1307⟩,⟨(R u45 Z2306 45),Z7522,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3620⟩,⟨⟨Z472,Z4975,Z472,Z472⟩,⟨(R u29 Z1508 29),(R Z5632 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2551 113),(R Z4016 u102 102)⟩,⟨⟨Z671,(R Z5118 u102 102),Z671,Z671⟩,⟨Z1821,(R (R Z6790 u16 16) u80 80),Z1821,Z1821⟩,(R u63 Z2789 63),(R Z4280 u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4741,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1038 u88 88),(R Z5281 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2212,(R (R Z7405 u16 16) u80 80),Z2212,Z2212⟩,Z3382⟩,⟨⟨(R Z299 u102 102),(R Z4871 u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1345,(R Z5488 u106 106),Z1345,Z1345⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7647 u24 24) u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3715⟩,⟨⟨(R Z509 u106 106),Z5007,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z5674 u27 27) u91 91) u102 102),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2590 49),(R Z4088 u102 102)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5148 u102 102),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1854,Z6842,Z1854,Z1854⟩,(R u128 Z2868 128),(R Z4388 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4492 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z920,Z5209,Z920,Z920⟩,⟨Z1943,(R (R Z6976 u24 24) u88 88),Z1943,Z1943⟩,(R (R (R Z3047 u91 91) u124 124) u127 127)⟩,⟨⟨Z178,Z4773,Z178,Z178⟩,⟨Z1128,Z5367,Z1128,Z1128⟩,⟨Z2246,(R (R Z7438 u16 16) u80 80),Z2246,Z2246⟩,Z3463⟩,⟨⟨(R u103 Z344 103),Z4926,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u60 Z1433 60),Z5537,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u128 Z2473 128),Z7782,(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3823⟩,⟨⟨(R Z562 u91 91),Z5063,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5738,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2664,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z968,Z5236,Z968,Z968⟩,⟨(R u40 Z2042 40),(R (R Z7196 u16 16) u80 80),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨(R u1 Z195 1),(R Z4806 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1190,Z5425,Z1190,Z1190⟩,⟨Z2275,(R (R Z7471 u16 16) u80 80),Z2275,Z2275⟩,Z3566⟩,⟨⟨Z406,(R (R Z4954 u27 27) u91 91),Z406,Z406⟩,⟨(R u93 Z1485 93),(R Z5599 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2518 113),Z3885⟩,⟨⟨Z599,(R Z5093 u102 102),Z599,Z599⟩,⟨(R Z1788 u39 39),(R (R Z6736 u24 24) u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2731 u125 125),(R Z4227 u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4655 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1005,(R Z5261 u106 106),Z1005,Z1005⟩,⟨(R Z2133 u106 106),(R (R Z7332 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3321⟩,⟨⟨Z275,(R (R (R Z4840 u27 27) u91 91) u102 102),Z275,Z275⟩,⟨Z1321,(R (R Z5450 u27 27) u91 91),Z1321,Z1321⟩,⟨(R u109 Z2315 109),(R (R Z7568 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3641⟩,⟨⟨Z478,(R Z4982 u102 102),Z478,Z478⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5653 u27 27) u91 91),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u113 Z2556 113),Z4050⟩,⟨⟨(R Z696 u13 13),Z5123,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u40 Z1825 40),Z6800,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R Z2810 u39 39),Z4314⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4747,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1042,Z5298,Z1042,Z1042⟩,⟨Z2221,(R (R Z7412 u16 16) u80 80),Z2221,Z2221⟩,Z3390⟩,⟨⟨Z317,Z4904,Z317,Z317⟩,⟨Z1353,(R (R Z5509 u27 27) u91 91),Z1353,Z1353⟩,⟨(R u45 Z2383 45),(R (R Z7656 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3733⟩,⟨⟨Z513,Z5015,Z513,Z513⟩,⟨(R u93 Z1593 93),(R (R (R Z5688 u27 27) u91 91) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2604 113),Z4103⟩,⟨⟨(R Z776 u77 77),(R Z5159 u102 102),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1864,Z6854,Z1864,Z1864⟩,(R u113 Z2921 113),Z4449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4496 u27 27) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R Z5213 u102 102),Z924,Z924⟩,⟨(R u103 Z2019 103),(R (R Z7111 u24 24) u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u60 Z3054 60)⟩,⟨⟨Z182,Z4780,Z182,Z182⟩,⟨(R Z1142 u88 88),Z5378,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u60 Z2250 60),(R (R Z7444 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3489⟩,⟨⟨Z353,Z4931,Z353,Z353⟩,⟨Z1456,(R Z5555 u102 102),Z1456,Z1456⟩,(R u113 Z2506 113),Z3854⟩,⟨⟨Z567,Z5068,Z567,Z567⟩,⟨Z1729,(R Z5757 u102 102),Z1729,Z1729⟩,Z2673,Z4174⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4596 u102 102) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,Z5241,Z985,Z985⟩,⟨(R u40 Z2046 40),(R (R Z7232 u24 24) u88 88),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u65 Z232 65),Z4816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),Z5433,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7486 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3594⟩,⟨⟨(R u65 Z441 65),Z4966,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),Z5604,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2526 49),Z3984⟩,⟨⟨Z606,(R (R Z5103 u27 27) u91 91),Z606,Z606⟩,⟨(R u103 Z1798 103),(R (R Z6780 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2764,Z4235⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4680,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1019,(R Z5268 u102 102),Z1019,Z1019⟩,⟨Z2159,Z7364,Z2159,Z2159⟩,Z3333⟩,⟨⟨Z285,(R (R Z4845 u27 27) u91 91),Z285,Z285⟩,⟨Z1330,Z5459,Z1330,Z1330⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7633 u24 24) u88 88),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3675⟩,⟨⟨Z491,(R (R (R Z4993 u27 27) u91 91) u102 102),Z491,Z491⟩,⟨(R u93 Z1534 93),(R (R Z5658 u27 27) u91 91),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2575,Z4062⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R (R Z5131 u27 27) u91 91) u106 106),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u40 Z1831 40),(R (R Z6818 u24 24) u88 88),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u103 Z2829 103),Z4332⟩⟩,⟨⟨⟨Z158,Z4754,Z158,Z158⟩,⟨(R u93 Z1076 93),Z5321,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2230,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z2230,Z2230⟩,Z3432⟩,⟨⟨Z329,Z4908,Z329,Z329⟩,⟨Z1357,Z5515,Z1357,Z1357⟩,⟨(R u45 Z2395 45),(R (R Z7674 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3756⟩,⟨⟨Z521,(R Z5023 u102 102),Z521,Z521⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5698 u27 27) u91 91),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2614 113),Z4130⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1868,Z6872,Z1868,Z1868⟩,(R u113 Z2939 113),(R (R Z4470 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4520 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z931,(R (R Z5223 u27 27) u91 91),Z931,Z931⟩,⟨(R u103 Z2023 103),Z7139,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u60 Z3067 60)⟩,⟨⟨Z186,Z4788,Z186,Z186⟩,⟨Z1146,(R Z5398 u106 106),Z1146,Z1146⟩,⟨Z2255,(R (R Z7449 u16 16) u80 80),Z2255,Z2255⟩,Z3506⟩,⟨⟨(R u40 Z366 40),Z4938,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1465 u124 124),(R (R Z5587 u27 27) u91 91),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2510 113),Z3866⟩,⟨⟨(R Z587 u16 16),Z5078,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1754,Z5779,Z1754,Z1754⟩,(R Z2678 u124 124),Z4198⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4603 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z991,(R (R Z5248 u27 27) u91 91),Z991,Z991⟩,⟨(R u40 Z2050 40),Z7248,(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z255,(R (R Z4826 u27 27) u91 91),Z255,Z255⟩,⟨(R u93 Z1286 93),Z5438,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2297 45),(R (R Z7501 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3616⟩,⟨⟨Z459,(R Z4970 u102 102),Z459,Z459⟩,⟨(R u29 Z1502 29),(R (R Z5618 u102 102) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2531 49),Z4008⟩,⟨⟨(R Z613 u80 80),Z5109,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u103 Z1810 103),(R (R Z6784 u16 16) u80 80),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u126 Z2775 126),Z4258⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4737,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,Z5273,Z1031,Z1031⟩,⟨Z2189,(R (R Z7400 u16 16) u80 80),Z2189,Z2189⟩,Z3351⟩,⟨⟨(R Z295 u102 102),(R Z4859 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1337,(R (R Z5474 u102 102) u106 106),Z1337,Z1337⟩,⟨(R u45 Z2333 45),(R (R Z7639 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3707⟩,⟨⟨Z502,Z5002,Z502,Z502⟩,⟨(R u29 Z1555 29),(R (R Z5666 u27 27) u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2579 49),(R (R Z4075 u27 27) u91 91)⟩,⟨⟨Z724,(R Z5139 u102 102),Z724,Z724⟩,⟨(R u40 Z1837 40),(R (R Z6825 u24 24) u88 88),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u40 Z2843 40),(R (R Z4374 u27 27) u91 91)⟩⟩,⟨⟨⟨Z165,Z4758,Z165,Z165⟩,⟨Z1091,(R Z5345 u106 106),Z1091,Z1091⟩,⟨Z2237,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z2237,Z2237⟩,Z3451⟩,⟨⟨(R u103 Z333 103),(R Z4912 u102 102),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1424,(R (R (R Z5525 u27 27) u91 91) u106 106),Z1424,Z1424⟩,⟨(R u109 Z2412 109),Z7736,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3762⟩,⟨⟨Z543,(R Z5037 u106 106),Z543,Z543⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5712,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2626,(R (R Z4143 u27 27) u91 91)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5193,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1879 45),(R (R Z6935 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u60 Z2962 60),(R (R Z4475 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4488 u27 27) u91 91) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z906,(R Z5199 u102 102),Z906,Z906⟩,⟨(R u40 Z1936 40),(R (R Z6959 u24 24) u88 88),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨Z174,Z4769,Z174,Z174⟩,⟨(R Z1119 u24 24),(R (R Z5358 u27 27) u91 91),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2242,(R (R Z7434 u16 16) u80 80),Z2242,Z2242⟩,Z3458⟩,⟨⟨(R u103 Z341 103),Z4923,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u60 Z1429 60),(R Z5533 u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u40 Z2440 40),Z7755,(R u40 Z2440 40),(R u40 Z2440 40)⟩,Z3794⟩,⟨⟨(R Z559 u91 91),Z5060,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5732 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2651,(R Z4154 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4562 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z957 u27 27),Z5230,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z7191 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z191,Z4802,Z191,Z191⟩,⟨(R Z1169 u24 24),(R (R Z5419 u27 27) u91 91),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u60 Z2261 60),(R (R Z7457 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3536⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4947,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1477 29),(R (R Z5593 u27 27) u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2515 113),Z3882⟩,⟨⟨Z593,Z5089,Z593,Z593⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5839 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u113 Z2714 113),Z4212⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4651 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,(R (R Z5254 u27 27) u91 91),Z999,Z999⟩,⟨(R u109 Z2121 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z264,Z4833,Z264,Z264⟩,⟨Z1309,(R (R (R Z5447 u27 27) u91 91) u106 106),Z1309,Z1309⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7525,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3632⟩,⟨⟨Z475,(R (R Z4979 u27 27) u91 91),Z475,Z475⟩,⟨(R u93 Z1527 93),(R Z5633 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2552 113),(R Z4024 u106 106)⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z5120 u106 106),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1822,Z6793,Z1822,Z1822⟩,(R u63 Z2792 63),(R Z4286 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4742 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1039,(R Z5292 u106 106),Z1039,Z1039⟩,⟨Z2217,(R (R Z7406 u16 16) u80 80),Z2217,Z2217⟩,Z3384⟩,⟨⟨Z300,(R Z4872 u102 102),Z300,Z300⟩,⟨Z1347,(R Z5489 u106 106),Z1347,Z1347⟩,⟨(R u109 Z2359 109),(R (R Z7648 u24 24) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3716⟩,⟨⟨(R Z510 u106 106),Z5008,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z5675 u27 27) u91 91) u102 102),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2591 49),(R Z4095 u106 106)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5150 u106 106),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1858,Z6843,Z1858,Z1858⟩,(R u128 Z2871 128),Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4493 u27 27) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,(R (R Z5210 u27 27) u91 91),Z921,Z921⟩,⟨Z1949,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z1949,Z1949⟩,(R (R (R Z3048 u91 91) u124 124) u127 127)⟩,⟨⟨Z179,Z4774,Z179,Z179⟩,⟨Z1131,Z5368,Z1131,Z1131⟩,⟨Z2247,(R (R Z7439 u16 16) u80 80),Z2247,Z2247⟩,Z3465⟩,⟨⟨(R u103 Z345 103),Z4927,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1450,(R Z5544 u106 106),Z1450,Z1450⟩,⟨(R (R Z2483 u80 80) u104 104),Z7784,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3825⟩,⟨⟨(R Z563 u91 91),(R Z5064 u102 102),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5739,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2666,Z4166⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4576,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z972,Z5237,Z972,Z972⟩,⟨(R u40 Z2043 40),(R (R Z7197 u16 16) u80 80),(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u128 (R u126 Z3197 126) 128)⟩,⟨⟨(R u65 Z221 65),Z4809,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,Z5426,Z1193,Z1193⟩,⟨Z2277,(R (R Z7472 u16 16) u80 80),Z2277,Z2277⟩,Z3570⟩,⟨⟨(R u1 Z408 1),(R Z4957 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),(R Z5601 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2519 113),Z3886⟩,⟨⟨Z600,Z5096,Z600,Z600⟩,⟨Z1789,(R (R Z6749 u16 16) u80 80),Z1789,Z1789⟩,Z2734,(R Z4228 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4657 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1009,Z5262,Z1009,Z1009⟩,⟨Z2156,(R (R Z7339 u24 24) u88 88),Z2156,Z2156⟩,Z3323⟩,⟨⟨Z276,(R (R (R Z4842 u27 27) u91 91) u106 106),Z276,Z276⟩,⟨Z1327,(R Z5455 u102 102),Z1327,Z1327⟩,⟨(R u109 Z2318 109),(R (R Z7571 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3642⟩,⟨⟨Z483,Z4985,Z483,Z483⟩,⟨(R u93 Z1531 93),(R (R (R Z5654 u27 27) u91 91) u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2557 113),Z4056⟩,⟨⟨Z714,(R (R Z5127 u27 27) u91 91),Z714,Z714⟩,⟨Z1828,(R (R Z6806 u24 24) u88 88),Z1828,Z1828⟩,(R u103 Z2816 103),Z4318⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4751,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),Z5299,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2223,(R (R Z7416 u16 16) u80 80),Z2223,Z2223⟩,Z3412⟩,⟨⟨(R Z323 u39 39),Z4905,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1354,Z5510,Z1354,Z1354⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7667 u24 24) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3735⟩,⟨⟨Z516,Z5016,Z516,Z516⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5689 u27 27) u91 91) u106 106),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u113 Z2605 113),Z4107⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5160 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1865 u104 104),Z6863,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u113 Z2927 113),Z4451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4498 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R Z5215 u106 106),Z926,Z926⟩,⟨(R u103 Z2020 103),(R (R Z7115 u24 24) u88 88),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u60 Z3056 60)⟩,⟨⟨Z183,Z4784,Z183,Z183⟩,⟨(R Z1143 u88 88),(R Z5385 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u60 Z2252 60),(R (R Z7446 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3496⟩,⟨⟨Z354,Z4932,Z354,Z354⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5566 u106 106),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u113 Z2507 113),Z3860⟩,⟨⟨Z568,Z5069,Z568,Z568⟩,⟨Z1730,(R Z5768 u106 106),Z1730,Z1730⟩,(R Z2675 u124 124),Z4175⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4597 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z986 u91 91),Z5242,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u40 Z2047 40),(R (R Z7233 u24 24) u88 88),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z233 65),(R Z4817 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),(R Z5434 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7489 u24 24) u88 88),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3613⟩,⟨⟨(R u65 Z446 65),(R (R Z4967 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5608 u102 102),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 Z2528 49),Z3986⟩,⟨⟨Z607,Z5104,Z607,Z607⟩,⟨Z1800,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1800,Z1800⟩,(R u126 Z2769 126),Z4238⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4733,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1023,(R Z5270 u106 106),Z1023,Z1023⟩,⟨Z2160,Z7383,Z2160,Z2160⟩,Z3335⟩,⟨⟨Z287,Z4849,Z287,Z287⟩,⟨Z1333,(R Z5464 u102 102),Z1333,Z1333⟩,⟨Z2329,(R (R Z7636 u24 24) u88 88),Z2329,Z2329⟩,Z3689⟩,⟨⟨Z496,(R (R Z4996 u27 27) u91 91),Z496,Z496⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5659 u27 27) u91 91),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u49 Z2576 49),Z4065⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5132 u27 27) u91 91),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1834,(R (R Z6819 u24 24) u88 88),Z1834,Z1834⟩,(R u103 Z2832 103),(R Z4334 u102 102)⟩⟩,⟨⟨⟨Z159,Z4755,Z159,Z159⟩,⟨(R u93 Z1077 93),(R (R Z5328 u27 27) u91 91),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2233,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z2233,Z2233⟩,Z3433⟩,⟨⟨(R u103 Z330 103),(R (R Z4909 u27 27) u91 91),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1358,Z5516,Z1358,Z1358⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7676 u24 24) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3758⟩,⟨⟨(R Z536 u27 27),(R Z5024 u102 102),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5708 u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2615 113),Z4134⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5174 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1869 u104 104),(R (R Z6886 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R Z2942 u125 125),(R (R Z4471 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4529,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z5224,Z932,Z932⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7173 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u60 Z3068 60)⟩,⟨⟨Z187,Z4789,Z187,Z187⟩,⟨(R Z1147 u88 88),(R Z5399 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u60 Z2256 60),(R (R Z7450 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3527⟩,⟨⟨Z380,Z4939,Z380,Z380⟩,⟨(R u29 Z1468 29),(R (R Z5588 u27 27) u91 91),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2511 113),Z3868⟩,⟨⟨(R Z588 u16 16),(R Z5081 u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5796 u102 102) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R Z2679 u124 124),Z4200⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4606 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,(R (R (R Z5249 u27 27) u91 91) u102 102),Z992,Z992⟩,⟨(R u40 (R Z2051 u39 39) 40),Z7251,(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z256,Z4827,Z256,Z256⟩,⟨(R u93 Z1287 93),Z5439,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2298 45),(R (R Z7505 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3617⟩,⟨⟨Z465,(R Z4972 u106 106),Z465,Z465⟩,⟨(R u29 Z1503 29),(R Z5619 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2532 49),Z4012⟩,⟨⟨(R Z614 u80 80),(R (R Z5115 u27 27) u91 91),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1815,(R (R Z6786 u16 16) u80 80),Z1815,Z1815⟩,(R u126 Z2778 126),(R (R Z4266 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4738,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1035,(R (R Z5278 u102 102) u106 106),Z1035,Z1035⟩,⟨Z2199,(R (R Z7401 u16 16) u80 80),Z2199,Z2199⟩,Z3352⟩,⟨⟨(R Z296 u102 102),(R Z4861 u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1342,(R Z5475 u102 102),Z1342,Z1342⟩,⟨(R u45 Z2334 45),(R (R Z7640 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3708⟩,⟨⟨Z506,(R Z5003 u102 102),Z506,Z506⟩,⟨(R u29 Z1556 29),(R (R Z5667 u27 27) u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2587 49),Z4080⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5141 u106 106),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1846,Z6829,Z1846,Z1846⟩,(R u40 Z2846 40),Z4378⟩⟩,⟨⟨⟨Z166,(R Z4759 u102 102),Z166,Z166⟩,⟨Z1095,Z5347,Z1095,Z1095⟩,⟨Z2238,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z2238,Z2238⟩,Z3452⟩,⟨⟨Z334,(R Z4914 u106 106),Z334,Z334⟩,⟨Z1425,(R (R Z5526 u27 27) u91 91),Z1425,Z1425⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7738,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3763⟩,⟨⟨Z545,(R Z5038 u106 106),Z545,Z545⟩,⟨(R u128 Z1639 128),(R (R Z5718 u102 102) u106 106),(R u128 Z1639 128),(R u128 Z1639 128)⟩,Z2628,(R (R Z4144 u27 27) u91 91)⟩,⟨⟨Z883,Z5194,Z883,Z883⟩,⟨(R u45 Z1880 45),(R (R Z6936 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u126 Z2979 126),(R (R Z4476 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25024 ok25024)
