import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s20955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822194193255813709854) (lf 57349) (lf 57349)) (node (lf 101716168335497) (lf 1130534357884059662) (lf 101716168335497) (lf 101716168335497)) (node (lf 135804116066455) (lf 108862791794726) (lf 135804116066455) (lf 135804116066455)) (lf 3309863)) (node (node (lf 9740205143286557491204) (lf 92365419823144) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11289920812058490978322) (lf 90170355744804) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 7852597349) (lf 1098997067341004836) (lf 7852597349) (lf 7852597349)) (lf 3514795)) (node (node (lf 5704687637) (lf 864790089602433076) (lf 5704687637) (lf 5704687637)) (node (lf 9224227824150015983770) (lf 1130534361507938372) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1957999) (lf 1134996726899245086)) (node (node (lf 352291) (lf 1130484879457419272) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 9002758780282980319240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 208915598835820) (lf 14362894422))) (node (node (node (lf 7158066364012550996100) (lf 9297969747952281223198) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 1130512368053829652) (lf 15772000427) (lf 15772000427)) (node (lf 2056413) (lf 107764488110136) (lf 2056413) (lf 2056413)) (lf 3424565)) (node (node (lf 13624254603) (lf 117659287601196) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 891803996086911014) (lf 134702591025317) (lf 134702591025317)) (node (lf 15369543845) (lf 9003056034351061729318) (lf 15369543845) (lf 15369543845)) (lf 3162479)) (node (node (lf 118207768879251) (lf 12885688384) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091061) (lf 1130538759688732742) (lf 16980091061) (lf 16980091061)) (lf 2105581) (lf 810742501865848876)) (node (node (lf 99517145063557) (lf 1130531058946473992) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928551710733) (lf 108861046964236) (lf 59928551710733) (lf 59928551710733)) (lf 3187075) (lf 13087014984))) (node (node (node (lf 10000375941) (lf 86866653675550) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 882790749182656534) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510338079) (lf 134153707094086) (lf 6510338079) (lf 6510338079)) (lf 3211591)) (node (node (lf 43432789794823) (lf 7084360467899201519662) (lf 43432789794823) (lf 43432789794823)) (node (lf 3825639449) (lf 108862053597232) (lf 3825639449) (lf 3825639449)) (node (lf 16577847527) (lf 140753863868464) (lf 16577847527) (lf 16577847527)) (lf 3473789)) (node (node (lf 84122774184073) (lf 14227865684) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047702576) (lf 1071986464089030764) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7852433461) (lf 1135001675037114412)) (node (node (lf 96218610196615) (lf 1130493675819008012) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430134419) (lf 135249460641806) (lf 14430134419) (lf 14430134419)) (lf 3244301) (lf 756688306724732952))) (node (node (node (lf 4764917767) (lf 95668786282536) (lf 4764917767) (lf 4764917767)) (node (lf 855780147877691534) (lf 13154607172) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1925349) (lf 135256305746036) (lf 1925349) (lf 1925349)) (lf 3293523)) (node (node (lf 1204243) (lf 864786792409727022) (lf 1204243) (lf 1204243)) (node (lf 1414164371881738282) (lf 1130531062167699512) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15906726091) (lf 9076897071433748742214) (lf 15906726091) (lf 15906726091)) (lf 878300893584719896)) (node (node (lf 1269907) (lf 5235114056) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 9127198728) (lf 1630403) (lf 1630403)) (lf 7986896983) (lf 107214463926324)) (node (node (lf 57728185999399) (lf 1107970729880502284) (lf 57728185999399) (lf 57728185999399)) (node (lf 9003002018649834406084) (lf 1153055654958497812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3490077) (lf 10201333784)))) (node (node (node (node (lf 1204357) (lf 95668115193886) (lf 1204357) (lf 1204357)) (node (lf 128105521160357) (lf 1130485979774369812) (lf 128105521160357) (lf 128105521160357)) (node (lf 9076798002144061472918) (lf 134151559610406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375405)) (node (node (lf 9740205152083657170948) (lf 783720898397323308) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1482805) (lf 891802896575283236) (lf 1482805) (lf 1482805)) (node (lf 7315693637) (lf 9076897052742051069988) (lf 7315693637) (lf 7315693637)) (lf 3260771)) (node (node (lf 99516071190661) (lf 98961147363380) (lf 99516071190661) (lf 99516071190661)) (node (lf 532541) (lf 140754334285892) (lf 532541) (lf 532541)) (lf 7449731119) (lf 11275624488)) (node (node (lf 1400995) (lf 1130493675550572552) (lf 1400995) (lf 1400995)) (node (lf 126457193447558) (lf 1153022668803866632) (lf 126457193447558) (lf 126457193447558)) (lf 1711436585663037500) (lf 16912449571))) (node (node (node (lf 2483101701) (lf 10603839518) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 1062934734143586324) (lf 26941055131661) (lf 26941055131661)) (node (lf 1826971) (lf 129754720993336) (lf 1826971) (lf 1826971)) (lf 3350935)) (node (node (lf 3020005387) (lf 864785691555921964) (lf 3020005387) (lf 3020005387)) (node (lf 6936804533563976614036) (lf 1130531060959739942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7047274567) (lf 1044936275599491120) (lf 7047274567) (lf 7047274567)) (lf 3342703)) (node (node (lf 118208171532435) (lf 786504) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592287) (lf 138004548747372) (lf 4362592287) (lf 4362592287)) (lf 7986913395) (lf 13087637548)) (node (node (lf 6641602578041397330052) (lf 1130534357481406472) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1495254455082893324) (lf 135249326424076) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 3260675) (lf 13087014988))) (node (node (node (lf 13221666949) (lf 86867861667870) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763674252) (lf 1044920335768289302) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 778319) (lf 15839461484) (lf 778319) (lf 778319)) (lf 3457353)) (node (node (lf 11745222795) (lf 11677532206) (lf 11745222795) (lf 11745222795)) (node (lf 3825541145) (lf 129752774836272) (lf 3825541145) (lf 3825541145)) (node (lf 16577781927) (lf 1153049060304551992) (lf 16577781927) (lf 16577781927)) (lf 3383707)) (node (node (lf 119307280507017) (lf 16912449632) (lf 119307280507017) (lf 119307280507017)) (node (lf 141300197728441) (lf 140754334613612) (lf 141300197728441) (lf 141300197728441)) (lf 139104664576181) (lf 11677319203)) (node (node (lf 8486285992611741450374) (lf 1130504670935449612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734814781461) (lf 1044953870336065550) (lf 46734814781461) (lf 46734814781461)) (lf 3178773) (lf 774702704026288152))) (node (node (node (lf 11208302727) (lf 810740298346299432) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 2056408) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1925351) (lf 6789149506826970382372) (lf 1925351) (lf 1925351)) (lf 3539285)) (node (node (lf 5570224147) (lf 95663954690094) (lf 5570224147) (lf 5570224147)) (node (lf 1548443) (lf 1130537659237564472) (lf 1548443) (lf 1548443)) (node (lf 68726792478765) (lf 140753059381352) (lf 68726792478765) (lf 68726792478765)) (lf 89620398833688)) (node (node (lf 19059408908) (lf 116553870327884) (lf 19059408908) (lf 19059408908)) (node (lf 46734412161093) (lf 14496628744) (lf 46734412161093) (lf 46734412161093)) (lf 135805928259798) (lf 107214464090164)) (node (node (lf 57727649128485) (lf 738675560569667598) (lf 57727649128485) (lf 57727649128485)) (node (lf 9003002017000365523092) (lf 11006246948) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3473695) (lf 963853888912998424)))) (node (node (node (node (lf 1204359) (lf 783713203023888414) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468516) (lf 747682760227078164) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311374647448) (lf 13153894448) (lf 119311374647448) (lf 119311374647448)) (lf 3178801)) (node (node (lf 10268778629) (lf 810742496027377708) (lf 10268778629) (lf 10268778629)) (node (lf 64325255864357) (lf 1130533259848810532) (lf 64325255864357) (lf 64325255864357)) (node (lf 6778560549) (lf 1098969576328527910) (lf 6778560549) (lf 6778560549)) (lf 3211625)) (node (node (lf 954846693886673028) (lf 98962489589812) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8389107765) (lf 1130531063107223622) (lf 8389107765) (lf 8389107765)) (lf 16040960233) (lf 107213658619944)) (node (node (lf 88253503491431971867082756) (lf 137997836484616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 40136939708425) (lf 1153030365385375752) (lf 40136939708425) (lf 40136939708425)) (lf 9445872513899808129212) (lf 105558351282211))) (node (node (node (lf 4630618117) (lf 138549069316126) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 1130538756333289492) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663131) (lf 14497120324) (lf 1663131) (lf 1663131)) (lf 3506497)) (node (node (lf 5167751181) (lf 9298023798844391161900) (lf 5167751181) (lf 5167751181)) (node (lf 9002857884217955877012) (lf 1130534359494672422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7449927719) (lf 127557845188656) (lf 7449927719) (lf 7449927719)) (lf 3424633)) (node (node (lf 963853893275631750) (lf 14362001484) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516127) (lf 1062977065811017832) (lf 516127) (lf 516127)) (lf 16577896691) (lf 94563100622883)) (node (node (lf 8412526040113556504708) (lf 698136016963354636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12322920488879339946054) (lf 91268994875406) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 3482023) (lf 1135023665269669972))) (node (node (node (lf 1006706695) (lf 1134993975838097438) (lf 1006706695) (lf 1006706695)) (node (lf 26941189349415) (lf 1130537656955863062) (lf 26941189349415) (lf 26941189349415)) (node (lf 23623114846) (lf 130857453863016) (lf 23623114846) (lf 23623114846)) (lf 3359055)) (node (node (lf 96217938911371) (lf 117659421818926) (lf 96217938911371) (lf 96217938911371)) (node (lf 106115288604825) (lf 138005084799024) (lf 106115288604825) (lf 106115288604825)) (node (lf 7047028777) (lf 140751985475652) (lf 7047028777) (lf 7047028777)) (lf 3506559)) (node (node (lf 119309428007061) (lf 954868679756578880) (lf 119309428007061) (lf 119309428007061)) (node (lf 140750441922744) (lf 1130538762775740532) (lf 140750441922744) (lf 140750441922744)) (lf 1135041812513980628) (lf 95668451147822)) (node (node (lf 26940786663461) (lf 138003205947404) (lf 26940786663461) (lf 26940786663461)) (node (lf 1531287650685304852) (lf 91269397528596) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3277079) (lf 9297942723055982067736))) (node (node (node (lf 13355835527) (lf 11275075624) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622121) (lf 16846258284) (lf 35737416622121) (lf 35737416622121)) (node (lf 1990891) (lf 9002758795676143108132) (lf 1990891) (lf 1990891)) (lf 3473755)) (node (node (lf 1677893651) (lf 9298122879135705120814) (lf 1677893651) (lf 1677893651)) (node (lf 1564827) (lf 1130512371275055172) (lf 1564827) (lf 1564827)) (node (lf 13429720636300764741676) (lf 140753998905462) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 756694358199435294)) (node (node (lf 1288081174635470862) (lf 116554675683404) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 97926681115943859833552900) (lf 17180983304) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7986913337) (lf 13087801408)) (node (node (lf 31339370061833) (lf 137998239137806) (lf 31339370061833) (lf 31339370061833)) (node (lf 65426781003799) (lf 127554355527716) (lf 65426781003799) (lf 65426781003799)) (lf 3195173) (lf 7895963155152276619294)))) (node (node (node (node (lf 1335435) (lf 810734799177547806) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 1130504671472320532) (lf 3154485291) (lf 3154485291)) (node (lf 680011) (lf 15972810800) (lf 680011) (lf 680011)) (lf 3326257)) (node (node (lf 756688309476966532) (lf 11543314476) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 93091568025198314593222676) (lf 137999849750566) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15906676933) (lf 1044953871946678310) (lf 15906676933) (lf 15906676933)) (lf 3195245)) (node (node (lf 17044108140551) (lf 12885524544) (lf 17044108140551) (lf 17044108140551)) (node (lf 12953559221) (lf 1130534361642156102) (lf 12953559221) (lf 12953559221)) (lf 1958121) (lf 1135014319756378152)) (node (node (lf 88255274414894044026257412) (lf 891797947497889800) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302231115) (lf 1153052355618258952) (lf 5302231115) (lf 5302231115)) (lf 210014103650366) (lf 13086851144))) (node (node (node (lf 9463472261) (lf 7822284265248361283614) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 738675561106538518) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1826911) (lf 135253084520516) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 94567463469188) (lf 963864884029259820) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737953542169) (lf 101165472088112) (lf 35737953542169) (lf 35737953542169)) (node (lf 16040927463) (lf 1099005860212703280) (lf 16040927463) (lf 16040927463)) (lf 3375485)) (node (node (lf 31337759301641) (lf 14362001486) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565935485086) (lf 1130537662458789992) (lf 105565935485086) (lf 105565935485086)) (lf 8389566579) (lf 107213927071788)) (node (node (lf 10847144907794660253730) (lf 1130485979237498892) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5839151123) (lf 108861181181966) (lf 5839151123) (lf 5839151123)) (lf 3211529) (lf 86871619387416))) (node (node (node (lf 1543626759) (lf 94569274638376) (lf 1543626759) (lf 1543626759)) (node (lf 61026184060943) (lf 16845684774) (lf 61026184060943) (lf 61026184060943)) (node (lf 2883681) (lf 135255768875116) (lf 2883681) (lf 2883681)) (lf 3162451)) (node (node (lf 1171597) (lf 864786791067549742) (lf 1171597) (lf 1171597)) (node (lf 101716906541208) (lf 1130511270958104632) (lf 101716906541208) (lf 101716906541208)) (node (lf 128108541542568) (lf 1044953874094161990) (lf 128108541542568) (lf 128108541542568)) (lf 774708756306296856)) (node (node (lf 7969822186296669536392) (lf 963875879145553984) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 581699) (lf 6124994647185017716744) (lf 581699) (lf 581699)) (lf 1135041811574325428) (lf 13087703092)) (node (node (lf 31339370061863) (lf 1130533258238197772) (lf 31339370061863) (lf 31339370061863)) (node (lf 134704738771141) (lf 130851816718356) (lf 134704738771141) (lf 134704738771141)) (lf 3375389) (lf 105563317338136))) (node (node (node (lf 1122313) (lf 92365419773992) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430828) (lf 16846340214) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1990819) (lf 1098968476816900132) (lf 1990819) (lf 1990819)) (lf 3408225)) (node (node (lf 5704458261) (lf 116560312827956) (lf 5704458261) (lf 5704458261)) (node (lf 2056371) (lf 1130531062973005892) (lf 2056371) (lf 2056371)) (lf 15906676909) (lf 13087522846)) (node (node (lf 999903581552459918) (lf 698134917183275016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276495052932) (lf 7231871349203642138632) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2072827) (lf 639011)) (node (node (lf 89464347826474012186542088) (lf 1044920335231418382) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 135804653084887) (lf 17181212708) (lf 135804653084887) (lf 135804653084887)) (lf 3162407) (lf 94568603549726))))) (node (node (node (node (node (lf 90117) (lf 7895981169550786134046) (lf 90117) (lf 90117)) (node (lf 128105521160359) (lf 1130538755930636302) (lf 128105521160359) (lf 128105521160359)) (node (lf 8191327264458147414166) (lf 127554489745446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326247)) (node (node (lf 9740205152082650513412) (lf 6641611587432091074604) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12148170899) (lf 137999715532836) (lf 12148170899) (lf 12148170899)) (node (lf 7047258181) (lf 140751985213476) (lf 7047258181) (lf 7047258181)) (lf 3539297)) (node (node (lf 83418980840614172431630340) (lf 864790089736650804) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548349) (lf 1130537660042870852) (lf 1548349) (lf 1548349)) (lf 7449960527) (lf 774711505823563816)) (node (node (lf 417827) (lf 10402988040) (lf 417827) (lf 417827)) (node (lf 127008023044231) (lf 1153012773199069192) (lf 127008023044231) (lf 127008023044231)) (lf 1711436585663037500) (lf 786467))) (node (node (node (lf 1089541) (lf 105563719991326) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 138003206012948) (lf 11745452171) (lf 11745452171)) (node (lf 1810587) (lf 108863999754296) (lf 1810587) (lf 1810587)) (lf 3359035)) (node (node (lf 13624270987) (lf 11543511084) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025301) (lf 1130512369261789222) (lf 134702591025301) (lf 134702591025301)) (node (lf 1892455) (lf 1153049059096592422) (lf 1892455) (lf 1892455)) (lf 3211631)) (node (node (lf 87421443301511) (lf 138551351017536) (lf 87421443301511) (lf 87421443301511)) (node (lf 16980091053) (lf 140754334302278) (lf 16980091053) (lf 16980091053)) (lf 2105577) (lf 810742495423397932)) (node (node (lf 125906229469349) (lf 1062934733338279944) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928551661581) (lf 14496661516) (lf 59928551661581) (lf 59928551661581)) (lf 3195139) (lf 138551552344136))) (node (node (node (lf 11074117765) (lf 86866653708318) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 1130511268676403222) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376054863) (lf 135253218738246) (lf 6376054863) (lf 6376054863)) (lf 3227975)) (node (node (lf 43433863667727) (lf 810743596881182766) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737953443865) (lf 16846094384) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040911047) (lf 1153029269094957112) (lf 16040911047) (lf 16040911047)) (lf 3506557)) (node (node (lf 101715094462613) (lf 138552693194836) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441187619047669808) (lf 1130534364192292972) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 68727329169461) (lf 1135014320024813612)) (node (node (lf 127005338443943) (lf 747682759690207244) (lf 127005338443943) (lf 127005338443943)) (node (lf 16309182611) (lf 1153012773601722382) (lf 16309182611) (lf 16309182611)) (lf 3293453) (lf 6420241640352802766872))) (node (node (node (lf 4765048839) (lf 783718698971414568) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 16845930564) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1990885) (lf 17181868148) (lf 1990885) (lf 1990885)) (lf 3342675)) (node (node (lf 1543675923) (lf 95662612480046) (lf 1543675923) (lf 1543675923)) (node (lf 1564861) (lf 1130533261190987832) (lf 1564861) (lf 1564861)) (node (lf 9224444023324234301610) (lf 1153055658313941062) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 10939990040)) (node (node (lf 1269899) (lf 138546787221576) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 101164197019656) (lf 1663171) (lf 1663171)) (lf 135805928259798) (lf 954862087988478004)) (node (node (lf 57727112241161) (lf 140747891376140) (lf 57727112241161) (lf 57727112241161)) (node (lf 8117540287063797563540) (lf 135249997512726) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3522845) (lf 138548666662936)))) (node (node (node (node (lf 1335429) (lf 7084333437505344225310) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 10403086356) (lf 128104447385737) (lf 128104447385737)) (node (lf 9076798001593970114710) (lf 135251071254566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391789)) (node (node (lf 10268778631) (lf 9297942734051098345516) (lf 10268778631) (lf 10268778631)) (node (lf 31339638579221) (lf 1130512369127571492) (lf 31339638579221) (lf 31339638579221)) (node (lf 7315693605) (lf 1153055656032239652) (lf 7315693605) (lf 7315693605)) (lf 3309923)) (node (node (lf 117108257235077) (lf 98961281581108) (lf 117108257235077) (lf 117108257235077)) (node (lf 8389140541) (lf 118760544624710) (lf 8389140541) (lf 8389140541)) (lf 13503516619794991923246) (lf 13087604776)) (node (node (lf 1466531) (lf 747682759421771784) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 972885280778911752) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 141304224719085) (lf 16912769148))) (node (node (node (lf 4630585349) (lf 116558836432926) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416811) (lf 1130533258775068692) (lf 59926672416811) (lf 59926672416811)) (node (lf 2056403) (lf 135252279214136) (lf 2056403) (lf 2056403)) (lf 3375425)) (node (node (lf 5167489035) (lf 864785691690139692) (lf 5167489035) (lf 5167489035)) (node (lf 9002857885867424759972) (lf 1062940781927301158) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7047274535) (lf 140749836845104) (lf 7047274535) (lf 7047274535)) (lf 3482023)) (node (node (lf 118208171532423) (lf 16912449608) (lf 118208171532423) (lf 118208171532423)) (node (lf 532543) (lf 138004682965102) (lf 532543) (lf 532543)) (lf 7852679251) (lf 864785690750451747)) (node (node (lf 8412526040113757855906) (lf 1130537656016338952) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12249124496039062568972) (lf 17181016076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3293443) (lf 138546787221539))) (node (node (node (lf 13221798021) (lf 1134993975838081054) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 1130531059885998102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989279) (lf 16510550134) (lf 6375989279) (lf 6375989279)) (lf 3391821)) (node (node (lf 10671480967) (lf 11677564974) (lf 10671480967) (lf 10671480967)) (node (lf 106115288703145) (lf 138004547862576) (lf 106115288703145) (lf 106115288703145)) (node (lf 15503777959) (lf 972886384317087812) (lf 15503777959) (lf 15503777959)) (lf 3408255)) (node (node (lf 119309428007063) (lf 105558217130048) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115624304824) (lf 1130537662861443182) (lf 106115624304824) (lf 106115624304824)) (lf 139104664461525) (lf 11678277678)) (node (node (lf 1035920284480454790) (lf 882790748511567884) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 64327135158293) (lf 1108004265119367182) (lf 64327135158293) (lf 64327135158293)) (lf 3195157) (lf 95667712540696))) (node (node (node (lf 13355786375) (lf 11274879016) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 15570526312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1990887) (lf 972868789983297572) (lf 1990887) (lf 1990887)) (lf 3359063)) (node (node (lf 10134659219) (lf 1135002771931103278) (lf 10134659219) (lf 10134659219)) (node (lf 2056381) (lf 1130538758749208632) (lf 2056381) (lf 2056381)) (node (lf 68726792429645) (lf 140753327816812) (lf 68726792429645) (lf 68726792429645)) (lf 107212584878104)) (node (node (lf 156134677839884) (lf 117653516173388) (lf 156134677839884) (lf 156134677839884)) (node (lf 42336097181701) (lf 127552476479496) (lf 42336097181701) (lf 42336097181701)) (lf 16577773782) (lf 1135006073083625524)) (node (node (lf 31338833158153) (lf 747682759824424974) (lf 31338833158153) (lf 31338833158153)) (node (lf 9003002018649834291348) (lf 101166076067876) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3490079) (lf 1134990677303214104)))) (node (node (node (node (lf 1335431) (lf 9297942726354516951070) (lf 1335431) (lf 1335431)) (node (lf 1044928033423917192) (lf 1130494775867523092) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14564376728) (lf 13288128560) (lf 14564376728) (lf 14564376728)) (lf 3211569)) (node (node (lf 11342520453) (lf 810742496161595436) (lf 11342520453) (lf 11342520453)) (node (lf 64325255864341) (lf 1071946881670430756) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443580645) (lf 140748628820006) (lf 16443580645) (lf 16443580645)) (lf 3309929)) (node (node (lf 7822230218758660702340) (lf 954862083492184116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499757) (lf 1062958374113345606) (lf 499757) (lf 499757)) (lf 17248936173) (lf 92365419511843)) (node (node (lf 88255274414894044227608610) (lf 1130504670667014152) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259986953) (lf 1044953869933412360) (lf 57729259986953) (lf 57729259986953)) (lf 9335178535360133824700) (lf 963877535526600768))) (node (node (node (lf 2483200005) (lf 864777994706092062) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 140754333892628) (lf 59926672416781) (lf 59926672416781)) (node (lf 9224371956932425629850) (lf 127556503011396) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522881)) (node (node (lf 9887797121270128132100) (lf 94563100852268) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424645268) (lf 1130537658029604902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986798663) (lf 134154915053616) (lf 7986798663) (lf 7986798663)) (lf 3449251)) (node (node (lf 1253401) (lf 786508) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 1130533264412213352) (lf 12953575599) (lf 12953575599)) (lf 16577880275) (lf 94568939356204)) (node (node (lf 1368103) (lf 698139315498287116) (lf 1368103) (lf 1368103)) (node (lf 12322848423038629232654) (lf 9529851918) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 3514795) (lf 1135023667417153620))) (node (node (node (lf 1543577607) (lf 954849988864278558) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060971) (lf 11007123492) (lf 61026184060971) (lf 61026184060971)) (node (lf 23623114846) (lf 135255500439656) (lf 23623114846) (lf 23623114846)) (lf 3408207)) (node (node (lf 96217938911367) (lf 11677728814) (lf 96217938911367) (lf 96217938911367)) (node (lf 864792845361676440) (lf 138005219033136) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 13282128667113555558440) (lf 1153049061109858372) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539327)) (node (node (lf 119309428007049) (lf 963875879145537600) (lf 119309428007049) (lf 119309428007049)) (node (lf 140750441906360) (lf 140754334679156) (lf 140750441906360) (lf 140750441906360)) (lf 1135041812513980596) (lf 1135002774548742190)) (node (node (lf 31338833174565) (lf 1044920335097200652) (lf 31338833174565) (lf 31338833174565)) (node (lf 1531287650685190164) (lf 9932505108) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3408153) (lf 98966247473176))) (node (node (node (lf 11208417415) (lf 138549740404776) (lf 11208417415) (lf 11208417415)) (node (lf 35737416605737) (lf 15973179502) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925315) (lf 1153012775078117412) (lf 1925315) (lf 1925315)) (lf 3539291)) (node (node (lf 3556941843) (lf 105565196386356) (lf 3556941843) (lf 3556941843)) (node (lf 2056383) (lf 118760410406980) (lf 2056383) (lf 2056383)) (node (lf 16980484331) (lf 9076897093423981297774) (lf 16980484331) (lf 16980484331)) (lf 774708756708950046)) (node (node (lf 855771350710796430) (lf 117654187327566) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125358554259650) (lf 972867688592605192) (lf 125358554259650) (lf 125358554259650)) (lf 7986815033) (lf 589859)) (node (node (lf 57728186064937) (lf 882790748645785614) (lf 57728186064937) (lf 57728186064937)) (node (lf 65427317907527) (lf 129753378816036) (lf 65427317907527) (lf 65427317907527)) (lf 3227941) (lf 756691605259616286)))) (node (node (node (node (lf 1597579) (lf 810734799445983262) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 882790749048438804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 190221820510282) (lf 16375513136) (lf 190221820510282) (lf 190221820510282)) (lf 3195187)) (node (node (lf 1006739467) (lf 11543347244) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 1130504672680280102) (lf 101716973740197) (lf 101716973740197)) (node (lf 15906676901) (lf 1071975469710950438) (lf 15906676901) (lf 15906676901)) (lf 3244397)) (node (node (lf 47830836387863) (lf 12885540928) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559213) (lf 1098987171132375110) (lf 12953559213) (lf 12953559213)) (lf 2105583) (lf 783720896249823267)) (node (node (lf 99517413531813) (lf 1130512367248523272) (lf 99517413531813) (lf 99517413531813)) (node (lf 7181295691) (lf 1153055654153191432) (lf 7181295691) (lf 7181295691)) (lf 17249050817) (lf 13086867528))) (node (node (node (lf 10000343173) (lf 7896071241543333707806) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651596) (lf 85222217875478) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510338135) (lf 17181474884) (lf 6510338135) (lf 6510338135)) (lf 3227973)) (node (node (lf 1171471) (lf 963864884029276204) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 138001057775664) (lf 4362543157) (lf 4362543157)) (node (lf 16577798375) (lf 140753058463792) (lf 16577798375) (lf 16577798375)) (lf 3391869)) (node (node (lf 31337759285257) (lf 786510) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 1108013062084804712) (lf 1581121) (lf 1581121)) (lf 8389566565) (lf 954857689941966892)) (node (node (lf 88859811084653856798556166) (lf 10403020812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438002440724053245970) (lf 127552879132686) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3227913) (lf 7895918115857467949080))) (node (node (node (lf 2617368583) (lf 774711499716657192) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 1269808) (lf 61026049777679) (lf 61026049777679)) (node (lf 843811) (lf 17181802604) (lf 843811) (lf 843811)) (lf 3195219)) (node (node (lf 1171593) (lf 864786791201767470) (lf 1171593) (lf 1171593)) (node (lf 105565532782744) (lf 1130512370469748792) (lf 105565532782744) (lf 105565532782744)) (node (lf 7449976939) (lf 140751985492038) (lf 7449976939) (lf 7449976939)) (lf 878296495538143256)) (node (node (lf 972878684850667656) (lf 105559559356480) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 614467) (lf 7305586267904576503816) (lf 614467) (lf 614467)) (lf 2023543) (lf 878307492533633076)) (node (node (lf 26940786663433) (lf 1071941932861472780) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307415701) (lf 134150351650836) (lf 119311307415701) (lf 119311307415701)) (lf 3391773) (lf 10201169944))) (node (node (node (lf 22541666164743) (lf 1134999473396187176) (lf 22541666164743) (lf 22541666164743)) (node (lf 1369129474381430824) (lf 2097307) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 8929278100447367282850) (lf 140748494602276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440993)) (node (node (lf 46732801155093) (lf 117659824472116) (lf 46732801155093) (lf 46732801155093)) (node (lf 1400987) (lf 1062957274601717828) (lf 1400987) (lf 1400987)) (lf 16980484269) (lf 864780749256523806)) (node (node (lf 8191210140077751713934) (lf 1130480481410842632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 7305658325498614562824) (lf 1630279) (lf 1630279)) (lf 2056435) (lf 1335374)) (node (node (lf 101716168335525) (lf 1130531059349127182) (lf 101716168335525) (lf 101716168335525)) (node (lf 135804250415303) (lf 11140464678) (lf 135804250415303) (lf 135804250415303)) (lf 3211559) (lf 7084324430306089467934))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9297933719155262193694) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 140747891392526) (lf 128104447402121) (lf 128104447402121)) (node (lf 9076798002144061571222) (lf 129753513033766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3457321)) (node (node (lf 79791760605869319544422404) (lf 7084333445201925619756) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16308936883) (lf 828752501791981604) (lf 16308936883) (lf 16308936883)) (node (lf 7047258149) (lf 9003056033251550101540) (lf 7047258149) (lf 7047258149)) (lf 3162467)) (node (node (lf 99516071190675) (lf 7896071253637961613364) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362575925) (lf 1130538759554515012) (lf 4362575925) (lf 4362575925)) (lf 7449927759) (lf 878296496611885096)) (node (node (lf 1351843) (lf 16845438984) (lf 1351843) (lf 1351843)) (node (lf 126458200121538) (lf 1098953083654111240) (lf 126458200121538) (lf 126458200121538)) (lf 208915598835772) (lf 786499))) (node (node (node (lf 872488965) (lf 10603790366) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 1044920335634071572) (lf 15772016811) (lf 15772016811)) (node (lf 1827027) (lf 14497022008) (lf 1827027) (lf 1827027)) (lf 3391803)) (node (node (lf 7453250302387237781643) (lf 138550008840236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460773) (lf 138003206160422) (lf 134702859460773) (lf 134702859460773)) (node (lf 7449944167) (lf 1153052357631524902) (lf 7449944167) (lf 7449944167)) (lf 3244399)) (node (node (lf 118208171548823) (lf 622664) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 127557845606504) (lf 1564735) (lf 1564735)) (lf 140753462198504) (lf 878300894926897196)) (node (node (lf 99517413499013) (lf 1130533257969762312) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495254455082893380) (lf 127552744914956) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 3219847) (lf 116561319460940))) (node (node (node (lf 13221601413) (lf 954849988058906654) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674276) (lf 891797948437413910) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 778327) (lf 17181491270) (lf 778327) (lf 778327)) (lf 3293511)) (node (node (lf 9961593105863866925062) (lf 9297969756748374245422) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362543145) (lf 127553751547952) (lf 4362543145) (lf 4362543145)) (node (lf 16040911015) (lf 1153030368606601272) (lf 16040911015) (lf 16040911015)) (lf 3539325)) (node (node (lf 119307280507029) (lf 14362083414) (lf 119307280507029) (lf 119307280507029)) (node (lf 1441187618913452080) (lf 1099008061853302892) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 112434676543674628493180980) (lf 810743593928343587)) (node (node (lf 783718705347707014) (lf 85221546786828) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1744981) (lf 140747018207246) (lf 1744981) (lf 1744981)) (lf 3211535) (lf 94568200896536))) (node (node (node (lf 9597689991) (lf 783718700582027304) (lf 9597689991) (lf 9597689991)) (node (lf 1071952929991475342) (lf 13288824902) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1876163) (lf 17181884534) (lf 1876163) (lf 1876163)) (lf 3391829)) (node (node (lf 5570207763) (lf 963865983540854830) (lf 5570207763) (lf 5570207763)) (node (lf 1548467) (lf 1071957876786708536) (lf 1548467) (lf 1548467)) (node (lf 1941613) (lf 1062977069904658536) (lf 1941613) (lf 1941613)) (lf 878307490654584856)) (node (node (lf 19059081228) (lf 117653516173384) (lf 19059081228) (lf 19059081228)) (node (lf 1728707) (lf 107761266884616) (lf 1728707) (lf 1728707)) (lf 16577872102) (lf 954870335466537012)) (node (node (lf 31339370061861) (lf 1130485979371716622) (lf 31339370061861) (lf 31339370061861)) (node (lf 9003002018649834406036) (lf 7305658333195195957270) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3359007) (lf 864774697781821464)))) (node (node (node (node (lf 1597573) (lf 783713201413275678) (lf 1597573) (lf 1597573)) (node (lf 128105521160329) (lf 16845537300) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311441764505) (lf 17181229094) (lf 119311441764505) (lf 119311441764505)) (lf 3457325)) (node (node (lf 11342520455) (lf 98967589650476) (lf 11342520455) (lf 11342520455)) (node (lf 64324987412501) (lf 1044925283906158628) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852564549) (lf 828753594659766310) (lf 7852564549) (lf 7852564549)) (lf 3342691)) (node (node (lf 117110136316053) (lf 1135006070465953844) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074925) (lf 138003206422598) (lf 4094074925) (lf 4094074925)) (lf 16040911023) (lf 107213658587176)) (node (node (lf 1351717) (lf 1130494775062216712) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 1153029265873731592) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9445872513900345131196) (lf 16913031292))) (node (node (node (lf 1409392645) (lf 117658348077086) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 1130534358286712852) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728667) (lf 17181376568) (lf 1728667) (lf 1728667)) (lf 3408193)) (node (node (lf 3020005381) (lf 7822284272944942678060) (lf 3020005381) (lf 3020005381)) (node (lf 9002857885867424759956) (lf 1130533259983028262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7986864231) (lf 140750642249776) (lf 7986864231) (lf 7986864231)) (lf 3277173)) (node (node (lf 711652314142883974) (lf 639052) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228243487) (lf 138005085618292) (lf 4228243487) (lf 4228243487)) (lf 7852679219) (lf 878307491996762156)) (node (node (lf 8412490009117514285188) (lf 1130538755527983112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 61028197556239) (lf 9002749775282748817420) (lf 61028197556239) (lf 61028197556239)) (lf 3326211) (lf 138551552344140))) (node (node (node (lf 7231862348606289805445) (lf 963857187447881758) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877763625100) (lf 1130533258909286422) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 778271) (lf 2097368) (lf 778271) (lf 778271)) (lf 3457357)) (node (node (lf 11745222791) (lf 11677581358) (lf 11745222791) (lf 11745222791)) (node (lf 106115288703129) (lf 130852286480432) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076870068535266164902) (lf 1153030369411907652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3441023)) (node (node (lf 101715094446217) (lf 105558351347776) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151800) (lf 1130538762373087342) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104664461493) (lf 107214061240366)) (node (node (lf 1035923583015338118) (lf 891797947766325260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327135043605) (lf 1153052356020912142) (lf 64327135043605) (lf 64327135043605)) (lf 3277077) (lf 783709903281045528))) (node (node (node (lf 10134610055) (lf 11274911784) (lf 10134610055) (lf 10134610055)) (node (lf 26941189365801) (lf 16846225512) (lf 26941189365801) (lf 26941189365801)) (node (lf 1892547) (lf 8560036937906308562980) (lf 1892547) (lf 1892547)) (lf 3359067)) (node (node (lf 7748434236364146507923) (lf 963865983540903982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 140754334187576) (lf 1564851) (lf 1564851)) (node (lf 68726792233005) (lf 1108016364713328750) (lf 68726792233005) (lf 68726792233005)) (lf 107212585041944)) (node (node (lf 1288081172555022350) (lf 6443089996) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 97926681079912863791333380) (lf 134149546344456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 135805928259798) (lf 1135014320561684532)) (node (node (lf 57728185999397) (lf 1130494775464869902) (lf 57728185999397) (lf 57728185999397)) (node (lf 1761367) (lf 107763145932836) (lf 1761367) (lf 1761367)) (lf 3522847) (lf 92369580261406)))) (node (node (node (node (lf 1597575) (lf 98966650126366) (lf 1597575) (lf 1597575)) (node (lf 1044936279962468488) (lf 85222083657748) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14564360344) (lf 15570108464) (lf 14564360344) (lf 14564360344)) (lf 3244337)) (node (node (lf 92919001325701) (lf 7896017206044386557996) (lf 92919001325701) (lf 92919001325701)) (node (lf 64324987297813) (lf 1107975678689460260) (lf 64324987297813) (lf 64324987297813)) (node (lf 15638241477) (lf 8560118003799113007142) (lf 15638241477) (lf 15638241477)) (lf 3342697)) (node (node (lf 1237015) (lf 1135006070466150452) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 1130533262130511942) (lf 8389107757) (lf 8389107757)) (lf 1958125) (lf 107213658783784)) (node (node (lf 88255274378863047984037892) (lf 882790748243132424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259970569) (lf 140751984984072) (lf 57729259970569) (lf 57729259970569)) (lf 210014640652382) (lf 1135012667535654947))) (node (node (node (lf 4630683653) (lf 864777994974527518) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 10403102742) (lf 59926403915789) (lf 59926403915789)) (node (lf 16980353237) (lf 130855037943876) (lf 16980353237) (lf 16980353237)) (lf 3547567)) (node (node (lf 11610988683) (lf 94563235102764) (lf 11610988683) (lf 11610988683)) (node (lf 1515577) (lf 1130538757541249062) (lf 1515577) (lf 1515577)) (node (lf 7986798631) (lf 135254426697776) (lf 7986798631) (lf 7986798631)) (lf 3187075)) (node (node (lf 13745439023113) (lf 16912449612) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 1071984265065775208) (lf 12953575583) (lf 12953575583)) (lf 9224480056519836713138) (lf 107213927055404)) (node (node (lf 56627600613383) (lf 1130484879725854732) (lf 56627600613383) (lf 56627600613383)) (node (lf 12322920488879339945998) (lf 101164599672846) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3547567) (lf 138549404860512))) (node (node (node (lf 2617319431) (lf 9298122870339612098590) (lf 2617319431) (lf 2617319431)) (node (lf 26941189316623) (lf 16845668388) (lf 26941189316623) (lf 26941189316623)) (node (lf 23623114846) (lf 17181769832) (lf 23623114846) (lf 23623114846)) (lf 3457359)) (node (node (lf 783713206178758790) (lf 138550143057966) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105565532881064) (lf 17181925424) (lf 105565532881064) (lf 105565532881064)) (node (lf 15638257833) (lf 1153052359644790852) (lf 15638257833) (lf 15638257833)) (lf 13086818339)) (node (node (lf 828746454143238280) (lf 105559559340096) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1597507) (lf 140754334695542) (lf 1597507) (lf 1597507)) (lf 1135041812513849524) (lf 1135014320159031342)) (node (node (lf 22542605918217) (lf 1130531059214909452) (lf 22542605918217) (lf 22542605918217)) (node (lf 134704738771155) (lf 107762072190996) (lf 134704738771155) (lf 134704738771155)) (lf 3424537) (lf 810731501045317656))) (node (node (node (lf 13355901063) (lf 864783493874843688) (lf 13355901063) (lf 13355901063)) (node (lf 11215908654132681343016) (lf 16846274670) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1925283) (lf 828752495148138532) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 5704425491) (lf 12080218164) (lf 5704425491) (lf 5704425491)) (node (lf 1466539) (lf 138003206406212) (lf 1466539) (lf 1466539)) (lf 139104127639725) (lf 878296495940796446)) (node (node (lf 999886538786652302) (lf 1135024762163740750) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 116561454579844) (lf 9002749773083725561864) (lf 116561454579844) (lf 116561454579844)) (lf 7852597305) (lf 1597512)) (node (node (lf 57727649128457) (lf 891797947900542990) (lf 57727649128457) (lf 57727649128457)) (node (lf 65426780905495) (lf 134151425392676) (lf 65426780905495) (lf 65426780905495)) (lf 3260709) (lf 6420241643651337650206)))) (node (node (node (node (lf 1335443) (lf 810734799580200990) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 1130511268542185492) (lf 11745468587) (lf 11745468587)) (node (lf 1827037) (lf 16509747248) (lf 1827037) (lf 1827037)) (lf 3326259)) (node (node (lf 5033271307) (lf 11543363628) (lf 5033271307) (lf 5033271307)) (node (lf 134702322573477) (lf 882796796832153638) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443547845) (lf 1098997067475222566) (lf 16443547845) (lf 16443547845)) (lf 3309933)) (node (node (lf 10256777027746147745798) (lf 116561118134336) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980123837) (lf 1130537660177088582) (lf 16980123837) (lf 16980123837)) (lf 17248919785) (lf 783720904101576748)) (node (node (lf 95119098552453) (lf 138003205914632) (lf 95119098552453) (lf 95119098552453)) (node (lf 128656485138570) (lf 91268860657676) (lf 128656485138570) (lf 128656485138570)) (lf 17249042624) (lf 116561319460936))) (node (node (node (lf 11074084997) (lf 864777996316704798) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 137998776008726) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510338127) (lf 14497136710) (lf 6510338127) (lf 6510338127)) (lf 3293509)) (node (node (lf 43432789794827) (lf 9298122878036193493036) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638497305) (lf 107762541953072) (lf 31339638497305) (lf 31339638497305)) (node (lf 15638257863) (lf 140753461166128) (lf 15638257863) (lf 15638257863)) (lf 3416479)) (node (node (lf 1261038683667218452) (lf 16912449614) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 11806208975238779568176) (lf 1130538761970434152) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 8389566549) (lf 94568939520044)) (node (node (lf 10847144904496058220550) (lf 16845471756) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14430150867) (lf 129751902421006) (lf 14430150867) (lf 14430150867)) (lf 3293449) (lf 756688305114120216))) (node (node (node (lf 4764852231) (lf 774711499985092648) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122169870) (lf 2056240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 106994141370981130044981282) (lf 135255903092846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227987)) (node (node (lf 1155209) (lf 7822284274044454305838) (lf 1155209) (lf 1155209)) (node (lf 516157) (lf 138003206307896) (lf 516157) (lf 516157)) (node (lf 7449960491) (lf 1153049061244076102) (lf 7449960491) (lf 7449960491)) (lf 783709901133471768)) (node (node (lf 972878684850651272) (lf 9298113881832055013440) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 680003) (lf 90169080578056) (lf 680003) (lf 680003)) (lf 974963) (lf 107214463893556)) (node (node (lf 57727649128487) (lf 1098963530625744908) (lf 57727649128487) (lf 57727649128487)) (node (lf 134704738771093) (lf 135249863294996) (lf 134704738771093) (lf 134704738771093)) (lf 3440925) (lf 10201186328))) (node (node (node (lf 40134926082057) (lf 954855485617045544) (lf 40134926082057) (lf 40134926082057)) (node (lf 1369129474381414440) (lf 2097403) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1876069) (lf 8560118002699601379364) (lf 1876069) (lf 1876069)) (lf 3473761)) (node (node (lf 3556941829) (lf 12080382004) (lf 3556941829) (lf 3556941829)) (node (lf 2056363) (lf 1130533261996294212) (lf 2056363) (lf 2056363)) (lf 139104127590573) (lf 878307491057238046)) (node (node (lf 303139) (lf 1130481580922486792) (lf 303139) (lf 303139)) (node (lf 47834058006599) (lf 972868788104249352) (lf 47834058006599) (lf 47834058006599)) (lf 2056427) (lf 1597518)) (node (node (lf 92919941079177) (lf 1062934733740933134) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311441649815) (lf 101166210285606) (lf 119311441649815) (lf 119311441649815)) (lf 3227943) (lf 774706002426953758))))) (node (node (node (node (node (lf 1106053) (lf 6641611579735509680158) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 698140415546802196) (lf 101716168319113) (lf 101716168319113)) (node (lf 9076770979996205891734) (lf 130853024677926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244331)) (node (node (lf 9740205152083657170950) (lf 783720898263105580) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1089970077883973778) (lf 882795697320525860) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 7852630117) (lf 1153049058962374692) (lf 7852630117) (lf 7852630117)) (lf 3195235)) (node (node (lf 117108257235091) (lf 864790090944610356) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362575917) (lf 140750642962500) (lf 4362575917) (lf 4362575917)) (lf 7449927727) (lf 810740302842593320)) (node (node (lf 1368227) (lf 738675560167014408) (lf 1368227) (lf 1368227)) (node (lf 117661100425350) (lf 140746615554056) (lf 117661100425350) (lf 117661100425350)) (lf 208915598770236) (lf 1597536))) (node (node (node (lf 1409359877) (lf 10603823134) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1130531059751780372) (lf 1417261) (lf 1417261)) (node (lf 2056415) (lf 127555697705016) (lf 2056415) (lf 2056415)) (lf 3522875)) (node (node (lf 1155085) (lf 864785691287486508) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 1044926383417786406) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986815079) (lf 9076897053841562697766) (lf 7986815079) (lf 7986815079)) (lf 3285391)) (node (node (lf 118207768879239) (lf 639048) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362592303) (lf 138004280311912) (lf 4362592303) (lf 4362592303)) (lf 1990771) (lf 11544059948)) (node (node (lf 125906229502117) (lf 1071941932593037320) (lf 125906229502117) (lf 125906229502117)) (node (lf 1495237412451287052) (lf 129751768203276) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3227907) (lf 10939531340))) (node (node (node (lf 11074183301) (lf 963857187447865374) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 1130512368188047382) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376054815) (lf 15571026024) (lf 6376054815) (lf 6376054815)) (lf 3342663)) (node (node (lf 10671480971) (lf 105564793733166) (lf 10671480971) (lf 10671480971)) (node (lf 4362543129) (lf 138004279394352) (lf 4362543129) (lf 4362543129)) (node (lf 16577781959) (lf 1044953873154637880) (lf 16577781959) (lf 16577781959)) (lf 3359103)) (node (node (lf 101715094462601) (lf 138552827412566) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197744825) (lf 1130537662727225452) (lf 141300197744825) (lf 141300197744825)) (lf 139104664576213) (lf 810743601377476654)) (node (node (lf 1035923583082487970) (lf 828747552983023628) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 64327135158341) (lf 1153022669206519822) (lf 64327135158341) (lf 64327135158341)) (lf 3244303) (lf 774702703892070424))) (node (node (node (lf 10134560903) (lf 810740296735686696) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 16845946950) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1876131) (lf 747687701318516772) (lf 1876131) (lf 1876131)) (lf 3424597)) (node (node (lf 3422740499) (lf 1135002771931070510) (lf 3422740499) (lf 3422740499)) (node (lf 1548459) (lf 1130534360702631992) (lf 1548459) (lf 1548459)) (node (lf 68726792478797) (lf 1071984269159415912) (lf 68726792478797) (lf 68726792478797)) (lf 107212584845336)) (node (node (lf 19059408916) (lf 138546787237960) (lf 19059408916) (lf 19059408916)) (node (lf 1613893) (lf 108860778528776) (lf 1613893) (lf 1613893)) (lf 16577872086) (lf 98966986031156)) (node (node (lf 26940786647049) (lf 10403037198) (lf 26940786647049) (lf 26940786647049)) (node (lf 9002984002601856041108) (lf 91270471270436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3408159) (lf 83568118824984)))) (node (node (node (node (lf 1138823) (lf 783713201681711134) (lf 1138823) (lf 1138823)) (node (lf 828755251310133384) (lf 738675560972320788) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14564376788) (lf 12348489776) (lf 14564376788) (lf 14564376788)) (lf 3359023)) (node (node (lf 92919001325703) (lf 7084360466799689891884) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339638464533) (lf 1062939682415673380) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852564517) (lf 1044926379994775590) (lf 7852564517) (lf 7852564517)) (lf 3178857)) (node (node (lf 810731505810817156) (lf 98962489573428) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 499765) (lf 1044943975603830854) (lf 499765) (lf 499765)) (lf 131407344877742) (lf 92369916100648)) (node (node (lf 29140078370853) (lf 85221278351368) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 972886380290555912) (lf 57729259987013) (lf 57729259987013)) (lf 9445872513900345000124) (lf 107215269199936))) (node (node (node (lf 2483134469) (lf 10603986974) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 1130537656821645332) (lf 26941055082509) (lf 26941055082509)) (node (lf 2056395) (lf 108864805060676) (lf 2056395) (lf 2056395)) (lf 3440961)) (node (node (lf 5167489029) (lf 7896071249239915102252) (lf 5167489029) (lf 5167489029)) (node (lf 9002839869819446395028) (lf 1071947981182058534) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7449927751) (lf 140750776483888) (lf 7449927751) (lf 7449927751)) (lf 3252619)) (node (node (lf 7895918115861830975622) (lf 14227767372) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516143) (lf 138005219836022) (lf 516143) (lf 516143)) (lf 7986896979) (lf 107213927022636)) (node (node (lf 8412526037914533249156) (lf 140754333794312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 61028197523471) (lf 1098955282677366796) (lf 61028197523471) (lf 61028197523471)) (lf 3449251) (lf 138551552344142))) (node (node (node (lf 1105927) (lf 86867861684254) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1130534358420930582) (lf 1433647) (lf 1433647)) (node (lf 14967038111) (lf 129757942218856) (lf 14967038111) (lf 14967038111)) (lf 3490125)) (node (node (lf 11745353871) (lf 116559910174766) (lf 11745353871) (lf 11745353871)) (node (lf 101716973658265) (lf 138004682096688) (lf 101716973658265) (lf 101716973658265)) (node (lf 1908841) (lf 1044953873959944260) (lf 1908841) (lf 1908841)) (lf 3473791)) (node (node (lf 119307280490633) (lf 105558351380544) (lf 119307280490633) (lf 119307280490633)) (node (lf 140750441922748) (lf 140754334629998) (lf 140750441922748) (lf 140750441922748)) (lf 139104664330421) (lf 107214061273134)) (node (node (lf 1384489) (lf 118757658820620) (lf 1384489) (lf 1384489)) (node (lf 1531287650685304900) (lf 90169885884436) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3211543) (lf 7895990173451506008088))) (node (node (node (lf 11208351879) (lf 11274928168) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622125) (lf 15838961772) (lf 35737416622125) (lf 35737416622125)) (node (lf 1892515) (lf 8781397866791225835556) (lf 1892515) (lf 1892515)) (lf 3391835)) (node (node (lf 1220629) (lf 1135002771931119662) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 891820488761327684) (lf 1564843) (lf 1564843)) (node (lf 13429788191944845590572) (lf 140753462034542) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 1134996726496591896)) (node (node (lf 1288081174635470870) (lf 138546787237964) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 97926681115941660810297348) (lf 135249057988616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986913385) (lf 12886237248)) (node (node (lf 57727112224777) (lf 85221681004558) (lf 57727112224777) (lf 57727112224777)) (node (lf 65426781003847) (lf 108862657576996) (lf 65426781003847) (lf 65426781003847)) (lf 3178789) (lf 756691604051656734)))) (node (node (node (node (lf 1204363) (lf 7084360459103108497438) (lf 1204363) (lf 1204363)) (node (lf 1044936279962452104) (lf 137998641790996) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 778323) (lf 15838576688) (lf 778323) (lf 778323)) (lf 3309873)) (node (node (lf 11342651529) (lf 105564659515436) (lf 11342651529) (lf 11342651529)) (node (lf 93091568025198314593337364) (lf 91269867372582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15638241445) (lf 1153022670817132582) (lf 15638241445) (lf 15638241445)) (lf 3178861)) (node (node (lf 17044108140563) (lf 12885491776) (lf 17044108140563) (lf 17044108140563)) (node (lf 1024061) (lf 1071965573368102982) (lf 1024061) (lf 1024061)) (lf 17248936169) (lf 1134999476013858856)) (node (node (lf 88255274414891845003001860) (lf 1130511267736879112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1477237857281687620) (lf 1153049057083326472) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 210014640521278) (lf 1135012670153392192))) (node (node (node (lf 4630814725) (lf 864777995108745246) (lf 4630814725) (lf 4630814725)) (node (lf 90671650296583557193433100) (lf 16845553686) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16913244372) (lf 134153572876356) (lf 16913244372) (lf 16913244372)) (lf 3178821)) (node (node (lf 11610988677) (lf 954857684640301100) (lf 11610988677) (lf 11610988677)) (node (lf 35737953542185) (lf 140754334040102) (lf 35737953542185) (lf 35737953542185)) (node (lf 6912794663) (lf 17181638704) (lf 6912794663) (lf 6912794663)) (lf 3219847)) (node (node (lf 31337759301653) (lf 14227767374) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819226783) (lf 1130534363923857512) (lf 12819226783) (lf 12819226783)) (lf 2007157) (lf 94568939372588)) (node (node (lf 10846892702916925472774) (lf 698140415009931276) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5839167571) (lf 107761669537806) (lf 5839167571) (lf 5839167571)) (lf 3178761) (lf 6420178589958019465240))) (node (node (node (lf 4764803079) (lf 6420241649148895789096) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060967) (lf 11141341222) (lf 61026184060967) (lf 61026184060967)) (node (lf 23623114846) (lf 134156257230956) (lf 23623114846) (lf 23623114846)) (lf 3539279)) (node (node (lf 9597722761) (lf 864786790799114286) (lf 9597722761) (lf 9597722761)) (node (lf 105565532881048) (lf 882806692436803640) (lf 105565532881048) (lf 105565532881048)) (node (lf 15638241449) (lf 1153055658179723332) (lf 15638241449) (lf 15638241449)) (lf 13087014947)) (node (node (lf 972878684850667668) (lf 954868679756595264) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 565315) (lf 81372987424776) (lf 565315) (lf 565315)) (lf 1103514964915290292) (lf 12080930868)) (node (node (lf 57727112241189) (lf 1062934733606715404) (lf 57727112241189) (lf 57727112241189)) (node (lf 134705007239381) (lf 129752305074196) (lf 134705007239381) (lf 134705007239381)) (lf 3522841) (lf 810731502253277208))) (node (node (node (lf 13356032135) (lf 954855485617012776) (lf 13356032135) (lf 13356032135)) (node (lf 1369121227842879528) (lf 16846323828) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1990851) (lf 1044925280483147812) (lf 1990851) (lf 1990851)) (lf 3375457)) (node (node (lf 3556974613) (lf 12080234548) (lf 3556974613) (lf 3556974613)) (node (lf 1466523) (lf 1044942876092203076) (lf 1466523) (lf 1466523)) (lf 16980484325) (lf 10940039198)) (node (node (lf 999903581552459926) (lf 1135023662652194900) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125357547602052) (lf 1153011673687425032) (lf 125357547602052) (lf 125357547602052)) (lf 206716105818168) (lf 622627)) (node (node (lf 57728185999369) (lf 138003205963790) (lf 57728185999369) (lf 57728185999369)) (node (lf 12618104422856248573974) (lf 135250937036836) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3309861) (lf 6641602572536254922782)))) (node (node (node (node (lf 1597587) (lf 810734800788160542) (lf 1597587) (lf 1597587)) (node (lf 11611234443) (lf 891797948303196180) (lf 11611234443) (lf 11611234443)) (node (lf 1810643) (lf 2097200) (lf 1810643) (lf 1810643)) (lf 3391797)) (node (node (lf 9597722763) (lf 116559775957036) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 1130511269750145062) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443547813) (lf 140751985229862) (lf 16443547813) (lf 16443547813)) (lf 3342701)) (node (node (lf 87421443301523) (lf 117660629778496) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058221) (lf 1107994370387132486) (lf 12685058221) (lf 12685058221)) (lf 1941737) (lf 878297596391964716)) (node (node (lf 125905692598437) (lf 1044920334828765192) (lf 125905692598437) (lf 125905692598437)) (node (lf 42336231399437) (lf 107761535320076) (lf 42336231399437) (lf 42336231399437)) (lf 3162371) (lf 117660831105096))) (node (node (node (lf 13221568645) (lf 9298023791147809767454) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 1130504671606538262) (lf 130304812884133) (lf 130304812884133)) (node (lf 794719) (lf 127556637229126) (lf 794719) (lf 794719)) (lf 3162439)) (node (node (lf 25840603750407) (lf 98967723868206) (lf 25840603750407) (lf 25840603750407)) (node (lf 3825639465) (lf 138001863180336) (lf 3825639465) (lf 3825639465)) (node (lf 15638257831) (lf 1108019656671526960) (lf 15638257831) (lf 15638257831)) (lf 3441021)) (node (node (lf 1261038683667202056) (lf 117661971955796) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1441187619047702584) (lf 140754334580840) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 8389566517) (lf 107213927219244)) (node (node (lf 10847144907794593103878) (lf 738675560435449868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916691) (lf 130851414065166) (lf 14295916691) (lf 14295916691)) (lf 3326217) (lf 756688305516773400))) (node (node (node (lf 2617434119) (lf 9297933724652820332584) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 16845832248) (lf 131403384938639) (lf 131403384938639)) (node (lf 1892581) (lf 17181818990) (lf 1892581) (lf 1892581)) (lf 3277139)) (node (node (lf 9530605704) (lf 7896071250339426730030) (lf 9530605704) (lf 9530605704)) (node (lf 516147) (lf 1044936279022436408) (lf 516147) (lf 516147)) (node (lf 16040960235) (lf 1153052359779008582) (lf 16040960235) (lf 16040960235)) (lf 810737553325326360)) (node (node (lf 1302683) (lf 1135012667535917120) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 91268592222216) (lf 1614019) (lf 1614019)) (lf 974935) (lf 98966985867316)) (node (node (lf 31338833174537) (lf 1130537656284774412) (lf 31338833174537) (lf 31338833174537)) (node (lf 134704470204565) (lf 17181081620) (lf 134704470204565) (lf 134704470204565)) (lf 3473693) (lf 117657945423896))) (node (node (node (lf 9740061028098481635332) (lf 963862685006020648) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 747687708499165220) (lf 1466419) (lf 1466419)) (node (lf 7315726437) (lf 1044953871812460580) (lf 7315726437) (lf 7315726437)) (lf 3490145)) (node (node (lf 5704425477) (lf 138550545711156) (lf 5704425477) (lf 5704425477)) (node (lf 2056347) (lf 1071964473856475204) (lf 2056347) (lf 2056347)) (lf 1135037413930598572) (lf 107212987547678)) (node (node (lf 319523) (lf 698139315229851656) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 8560036922513145774088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2072701) (lf 14228676692)) (node (node (lf 128104447402149) (lf 1071941932995690510) (lf 128104447402149) (lf 128104447402149)) (node (lf 135804250415255) (lf 107763280150566) (lf 135804250415255) (lf 135804250415255)) (lf 3260711) (lf 774706002561171486))))))
set_option maxRecDepth 524288 in
private def p20955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1e0c58286835306140d4417582be05d20bdc15f02f505ce0af81728b2715e42c94e0f862e16121bbc35f06ed0dce1af83729af301cc6bc4d5180ee35426b6c35f1ad93836010846d0391093608f8020848f091c173824c9b2f07746cb4e0b80d638262618d609b830d841fd8dc09c0f12646f04e0580d208046ad46038c52180a701c1f309a537f60f08dfc9b2f05fc12b8d969b2b36542694d7d887e35f2700c1870992071a6adc1871ab5199635e86649bff0a24081436f86ae0dba0dec17f037937f60bf84ab037937460bf8de504b637420e6c073039910260bf84088a63120c25284d2810f14c424e80869bf713242b146958b7e1a542694df98d2a16fa6f4c14d1bd137de6ce807e9beb180c22e86290d191a1e285845d0d461adc3434db980be36e26f9c4bd07130d8403583889be3136c28546998d6e1a62352c6af0d4937be11984890746377a6f6c5f904ed09ee0bf827a9bd7053c6f4c03b01311aa628586030c521aa26ecc49507b63762311c6c90c460b826eac17f03b637526f3c4db09dd379625783af06fd35ce29885649a93061c6a443eb830e35ca1f3c3e7083e0faa1bcc35f06f1184606285c70c8509ee0dd827b0bf318442fc4de3897e08140444de186be01141bb4ddf89b613c26e6c46d08de00826bac3591b8e375c6e6864487bf0d8425d8d7485471adc343845c8397061c0e54089892a1362043c3df0546155a000c087000202226eec35700560dba6ecc35f1bb1376e1128300896b05fc25a81bc9bb301241bc4dd782fe12dc0de4d79897e35e26cfc17f0272367c0434dd584aa06ea6e9c24f01a937463228dcd0375373e1f685668c7f18fc09c86b50b6e02126e6c6750c0111c6238850e9b973634347440984ae06ea203c407084a10226aec0771ab937261de84048d6312741ec86b09b8f12cc1fa83809b8b1a4c04285bd8cea16f20a4c1491b87019c04c4dc1898e01ac1c54dbf892613626c4c17d1b1136ee0bf8dba8b8f1abc2e34dbd8012001c0964dbb8956017c0de438586c20e126dcc17f01c604dc0de811d0bfe174635385d0856701c41c442af85660b941574d4980ee35226dbc125089e10125b6cc6317f20a545ef4b5796ae2db414a8b5c9b6b061402181a88ab30ca42208d808aab156423185548c1b1aac3064db3894206c26d8c531093a154a34ac6290d2906560be802f046a06522b5c5790b39159e2b3846b0ad507360c384c9039936be1998d569b5b0b9c177834e8c4f0b8431a86269b57062410f80209b27015c6c94da99a020b440874da786660d2a6d2c4b706ff0d641bf4da386b2018c1c046ad8d4e1ab26d0c187098a11ea6cfc1bd1b3b1a142db4d9b8402131403481c89b33020c2f8c5f10d6e16e230ac6af0c29365e26981bb1b2b1a1434746118d6a18426c9c35906fe020c31f86b50b6d36462b78a769b1f087413046678d66199a358c35f007e0de2299c47b0af614cc219433d864e0cf22d7c5af0d610db61ab836c9b1b1ad431f4bf19b1a363c60181d117e1363e0f481dd17cd36365f48c1503ae2fea6c5c17d0329160e18885829b130a3c2428033032d361e2a7858e8a970cb406181708a8f152c2a3847a9b0b157c2ca4d83862a13b42c34d8188ae0d046bfc67f0d0218c20bbc15f02ed0d4e0c2803d093e0a8410381ae86a30d4c17183508b4b01241ba45a3800a16942d1438d80ea0e326bec4570b3235ee36386768bab1acc2ea438d86c21004263838c9af3061c10181ca9aef12140ca4d6786c2359a6bac3fb071535ce25f81ca870f0d841c34d7186be061402580209adf087412145cb8d6e172a350c6b50d4127fe50089ff086535b6250804b06ed18f633a863c9ad71adc2f845698a6215a21c3c3fd070d35a625e8d609acf0ff41c54d6581d6011c15381129a870fec2b440a582c602922f2cd430bc9358e1b083869ac30d841c44d5f8996098a6aec3611ab91b3e0ce80208b6b17b422b85b50d0517a628082668b6316c42f446558d9e19526aec4cb0711356e26481ca9ab3061c0e6410b820e042c0104d57843a099a6aacd4508ad354e1b084cb071935460c384cb0399353e31d85c18d5e17026a6c31d069d194636486508b9b1a9c2e6469b8d5e1a6a6a5c5310aa116462bc85908c731adc31c4d498996072a335c6c90cd5351e2ed86788b6316c432a460b8d7a182a6a2c6bb0cf1350e36486b89a83188435985dc9a7f0cac19788d69a7b188435986be9a7708741314d3988be159269bc3450d8534d60b48587014e13946934d3389821592698c6cb1a5f1aec6914d2d86360d2a691c30f1a4534ae168834a99ff0b3467f4d298312062c1804d259a4a0cfa693c21d0491349667c85989a4714fc2c24d219a2a0cfa68fc62d0bb71af42ed4d1d83360c7c121461f8d7a187a68dc3b707a1346614d8d17843a0c7c1804d158d7618b2689c10d02b934462f786858d6a17e2319c5b50c6516862d0868508b91b3e35586ce9a1f11342cc460f8d92183a0bcc15f02f134361de83e48d771af435d4d0b82e218ac684c6c90bc9341e0b88d058da217ae34085ea8d8f1b243634d03814e0922680c2cb19ff0c641a54cfd863e091267dc34119f31b1c364862a8bc318c42d9c169068b16cc2f04343887a115a16ec34505ba0d0a67bc30902cd33d6220832902dd138e27182fb0865) (ReplayFast.packedGroup 6 0x272c1b089cd00c60e3c344471d82c2058c38f871d00413bc623f816102c6061c010835f13963bdc7788ef9846226fa77bc18702c2058c77b81cf03ea25e401e802108ca06b277bc16302c235c44e584a5030e3bcc010836108ca27340d6838f03fa134c4bc86930056015c77ac5bd01053bce0b181611ae2272c01e804712f226cc1ca86bd09a60f3434989dd0b7a127c000813b138e07ec7764ef186c22734777c38f0e5d19b621a83210cd93bb615081aa9dd702c40b44159821a0b3c0ac4ee99a42161a773c189030e0982095c12902560082772c43f0cb53b8e11182668a9b15242a6847a9dc335ec22a4edf88d6117c2ab4edd889e04940ba4edb889e04940bb4ed99a8e115a76bc5b502e134f669e829884d30704107426584d20bbc1324ed59aaa360a75dc4471d753b4e1db865c84bb030c284825c9da30ccc6954ecf863a16421a6c319059a0d32766c06f0389343e1988d0e857f0c340c782bf05313a9e0778ea69d970ccc67f45e9817617a2764c49b0355160e29f85829d8f0b341a843a987320ea2758c4451d613b162af8ec38656165a760c6c51d213afe0cd828305513af622386c71d770cc47584eb9816e02d40104eb78336083a35fcd150b0d0e961cc83a486230c4435f4eb580de099a74ac18d1d290efe1df80ec9d67037412446698bc619a2758c55f0b2d1afe14b86210d7e1612757c31709ca161a756c19b05553aae18d8e8c9d530ef42014ea78a6e0ab2752c39907693a8e18b85869d4301bc0104e9f89f616422d8c5b107693a76197833110193a6e22483990ca9166628485989d3303dc0b346558b3219541da4e9786ce35b41d38e95814e091a749c53d0b093a4629e8e0e9d1f15dc2d786cc9d1b0ccc1a74e8b8666099a1eac3d508650fde1be83f69d130c340588e87820205aa742c2d106a13a0e06782669d0312fc0e34e7f812e037a73ec4c7071118a631486c29cf7127c0d54e798622348c07b86c3068a059a2e9c5db0ba52f9602381a896f7125c0d54b5b80ea358a5accbe516b6018c0308b5896b72f945bd805f16b52f96029805500ae2f9273bc4911c6139d624b803d035939ce028807e9ce312dc0dd4e6f9b3238c2736c48509a539ae0388e089aef0f346bb4e6989423782733c5b71ccb1a140de4e63808606b20c8c28f0321398622781789cbf001c0d74e5d80e6072a72dc047093e0a9c0d74375808a0dd272cc4851c61392e2508e4a9caf12a41c980291cab12147244e5380560212728c0251c9f01440414e4d83f635226a9c3fd1aa5392e02583789c931a5404145a587b61692723c4951bc1197e1b7836d076e0ea4326865e87d707fc1f5440989621022722c29f035d390e03b8d689c8301d46b44e3f89220db22ffc4bd056517362e685fe9c7b020c71dcd9d037538e624b84d89c6f12fc26c4e3589960722719c069013138c6017822f1b1538be02f81bc9c5b0ff46364e2b893e06ba714c41d0809389e22f8d609c4b0c7c6934d0d821a3432711c12101d938860ee825510c5387e105806907d5387624b81ac9c3735ac34884d29c33018c25b84089c2f12840d74e1586360d2c709c2ef0491380e25081ac9bfb00f40d44de58956078c0dd4dd5898a35622b4c4c90ad1374622a865b0cf1184602e8de504b218426e3c22508f5367e19a834e9a9f122404d8031046602cc6a7836c9b2f0f840894d8780be37f26c2c333069935de246836e9aeb09540dd4c7d9aea031263ac03f092a0dda634c33502e51abe3578c7d18d2077463a4d758b8e169a63bc09b0b4531b60358d6295172a24545843298cf0afc40a46c98b56180235ec6b5090600d4348863906dd1ade02d8255095606ea35ac48309a51ace24c83768d5f1abc63b81d918d91abe0f081f318cd1aae26281c88d4f1734002468d89921592345c1df1b3d1a262558d968d0311fc701467f895e3742271c57d09c519d602a8dd48ce7018c6ba467186b2371a337c17d1aed19b62bc8d868c6b11146c2419382fa064a0ccc17d033106460be8190832f05f40cb437186ae0dc20dfc17f037d06de0bf81b687030d641c041bb82fe06ea0dcc17f037117b631a85ec8bc718d42f145d78c6a175a327c6810cfd18a6340864e8b5318a42d445ad8c5216b230cc6290c3116fe31485be8c3719d430d45ab8cea16aa322c6750c89170e33a85c28c9b1aac32646498d561922302c6ab0c09188635986208cb71af432d42e18d7a0b82325c6bd0c951976364865c8c0f1a9c303421b8d5e086a312c6b70c490a0635b82808c3b1ad430e459f8d6a167a22ec68d08b9198e345845c8cc31a2422e441b8ce6106a32fc67108351976336841a8cb719bc20d43bb8cc60eea32cc65d0775189632d83ba8c3b19641dd461b8cc20eea303c65f07750b8631282e08503186c14045a98c3a0a0210dc607043500162d480048b4f169c002459f8b3e00122d5c5ab000916b62d680049bcb01746f24dd780c6375a159c361056536ce0c28db29b37061c6cd4195891606526d2c0631b49152e225854a9b1307b46c445a586be1692708c3331a590e1e03a83869acf01d46b340ed82c203b229ac57b0a6907260c381c8838f061c0e3439d86c60e720d8c185036106be0c281ae835706140d541ad830a06b20e2c18703890dd61af83748b1f15e42c7458d8af216321c5c3610715)) (q (ReplayFast.packedGroup 6 0xed45398737084610a4218842d09c6008c4df89790916079c6c585ef0d0a1a941ef89c300aa10221efc4db137e122c01181e71b1635ac34885ef02fa002c006873913a612fc101850713960d5c1ef85a10a4e135c23d43df895a12bc4f089cd07be273a283c9c7137e05f4005800d05d20bdc024849513660aa423d828f0a4e1c8c44185070b411ce625284d3072635444e646a585d20bec124816302be1ce442b469b93760e7c01f82e905f609241da8a730e6e1a943a681950be61a6c30a8def0e9e036c4f9474f84b209da3a6c03f150e1cce1d1809310b91a9601f86a50e662a1a352c1cf007e07a40e886a507462bdc2f68a9c8caf03c42d543b5876a29ca2f6c4bf03910ed60b181611ae20e7c023803d00460ba417d824909b617b432b89cb12f226cc24483b51386072425184bf13a607d477943b583b60ed232bc2330cae1cce1d186a5910e142445a46578466265432b8a9d0392132c25f8aef15ee0e4c0fa885a8caf095c0ed88568bdb011c01e816302c235c401181cf034217b41198657132a286c3528a9d0e3b095c258805504ee17e40dd46a5839e058c0b08d7103f607fc56b8af70276129435286811bf20002352c3931aa22bba32bc233074612246f7888711221a7412b863d06da0dc40808a1112fe07fc1ca8a248bdb073c26d8047007a058c0b08d710046272c4bc89b309120ed44e181ff13a6129477943b582c6057c12b84b100aa06ec2fe86010d4a16f428589cf01aa26c41d78e73139a04d41c389b6873f0ba417d824902c20bc40b1839f0cae06140c68d71076a17b401083610e3a1ccc1198efd13b6272c4e689c31df6098c12b89d3041625e41c8874c8e670d8417d82f113ae2d0457d8b130e66098c555825701621d3a399c4af0062073c0fe81ff13462cc41c880571e091c7653782e905f609240b181610cae061401085ed031a0e7c1788efd04c627f232bc39f05d20bec124816105e2058c32b87370e661c741338263030e00844c58a051de2274c29189e2940b0d7c1d18a6093171cdc4eb8a8f1dde2cc406d8eff03ce268a38ec73702c2058c38e898b13fa2d0454782571556061c010846d1dde072459881cf1dfd27f638e816302be03540b081630e5a061c010835f13f9262e38e816302be276c39cc25901aa26c239bc7371df2275a39bc22f04662a3a396c72d04b20954557472d886210a4211842d13d61bd612b89fe8de7058c0af80d48caf0ba417d82491592195c4e2439f85d20bec124839f159227142f68657950208d40b081630e660e8c55e835f0042119c1bb45ed938a2b2417482fb049205840b181851ae20ed40108abd06c20e8c5608799071e0e44562820b131d0ed60b081630bd90e7e1cf82e905f60924583816102c60ed41188233137e06140108465035a073c1198361139a058c0b08231137e35c44e589c305f60bc437982611362195c12a84ed0e9d1bce03184b701b625e401583910ca5195e4e182fb05d20bc421182611362095428d85910ea9194e0b1815f01aa093c71e43b5873e0ba417d8249160e05840b186530de60ed406d81cf0e3e17b60d6818508ca00821dac2e905f60924583839f0ca61bcc39980bb0a020584178816302be036c39b81850042119439c86f50e0a06c422583991a020ed43968657065217b40b8473782c2058c4c580210e6e1c124c5c7030e6f1464109473586520cfa399c16102c61ccc39a80208de70bec0b082f102c6057c130871d13fa008439b86f313161cca4fec15f0e721cd437a898b818627cc1d189b08e3f1c7c0e881e713151c7e53f81db130d194e17482fb04922c1c38f865303d2074428c8aa68e3f058c0b08d7114a5194e0b1816106be0084381815f0de61cdc6b882f10a32084c06d8ee70e3a146c0618a04873f0ba417d8249160e05840b189d715560e7c010818508de2a3c0e88d611626194c2fd8d6b1cb23c02329c16302be12dc0318652873f0ba417d8249160e2aac4eb850102c6057c1af836115f62c4c01884b700c60e7c547822f092207446c5871f0bdd0e7e55583611626018c25b835f15f600c4232816302be06b40d881cf073e2cc410589a30722020c2db871f8d0a194e6ba81bb1ba627f21cfc1cf15560d845898063096e0d7c57d803105f60bc41c7848314522d1431e864506de0db41bf8381073e0edc221865b0ca60ed405d825504c202c438f4b458c021adc06d89fc94530d7c57d836116260e3c26781cf1556018c01889a3042a0a7c150808314522d142dc86391aed2c1e0b08163030e00841af836108ca2c1c4eb8afb162600c47818a8f035a073c0fe81ff13462cc41ca805709523c162418e489e0708bc7778f018a322cc277fc35f15f61244117803106c22c4c382820513460e4477f4eef86c22c4c1af8eef15f52c1e1af83611dfa08c42458735160e272c4e680370a32274c254838f1c3707a470d866e960f0e8c5834eff80ae39ba583c35f0a362c1a77ec46506c20d7c77e82330e6a0e8c5438aef035a07f40ff899515ee0e4c3974efd82c2272c4e689bf091206b40e781fb03fa07fc4e3897913a600ac1ca80570952134c34886930c7216f41b78085078a04cc09d811113653bc617482fb0492275c4e289db1de23bee4ed89d708fe0ba417d8249138a058417881631386098c12b871d046226fc0c28d710042) (q (ReplayFast.packedGroup 6 0x20628f82f7110e073c1cf89cb012a01bc0398ac113de02041d7851515990e7e1cf8ac503de2a021cfc1f503ce2a3217bc8911305031626f851f039e0bdc2168887098a1a7c72e808103ea079c58789f914922a341ac80570936272c04a89d3002a001c012809b1b4206bc14f82a1144a14d40718e01049e03142e285c70b46190c22d89991ada2bda040c51f039e22dc51d8ac1158a12540f784a915020dfc24d89cb0c8e02544e285bf000e0094040839f026a285234fc69f03ee07d455c469f8d3e2b124e5c0431395263e17d82f11c023ad46ad471f8e3e2a5c54081d5131d275e587839115ed272e24d8241035926fe06b80949377096c4d8c3af1199269e0038039012923b61fa88ec9123037404a80690a3e22424d1c0bb01bd267e0ed8255027239cc6ce81b693330e441bf499582c2058c0c380770041262e24880371b32362a4c3c1d5010525fe12f8d6092f311340b848b988fe078c26948b7958a0e4c56048b5872a2bca459c0771c69224652d8a6b03ba295a443c887152e07d4553488783b6078c562485d8a2629ea3fec6170a4d1f1e12b8ded08111a9e35381028e9b07344cf473995e62c941c78b0a812b025439bc52114f51cce24c803f06ed0ed61da8a608e6312a435a419194fe09544f4407f80fe0642391c0831b3a1022379c0551bee102234fc1f115bd1a76012802b13951a5668884088c7b38240e68395072618f20e6c999071e2652024c02503ea10c42148423085a2a2c5778b17161608bc72c84990d6601241b985f30bee287c1ec86150b7a2c6c13b80b30ade093c12b8a45163e0734550465385f60bc40b1815f01aa357c159463d9c122bba30cc40d071504be0978a408c232bbc54385f180ae395a2e1c0630d1116ee1d786108a4f07a472c450780ae0e02271c4df1b4104be0b0815f07fa04ba24ac05700aa2b046a48a96873f073c0fb81ef15723914540425f82c2058c6e64195892a38da03fc5f100fd025652d809514dd02ce029813500fd027604d80b2812b0ba417d8249073e02740ca898304be00fc530803b04660e8c04a83a31c1222cc50f838f0a32289204ace09116602541daca65071e29aa04ac03f007a00ec1da84b9012a36fa1dac2e908460bdc21682b107d2224408088b6812b00ec01e82e905ee025410687c7055203dc448425f804625e401f803d13961cdc4df825f0a32274a12fc48903d219bc6b586911c1227341c784a909a506564dd809d073e008c271850700ae0ed429389f90de6093c12f8aa703b612dc0dd86530bf60e446b58af7032a012c546452780ae11fc0fa8393095239221dac05706b2008c04d8527076a2bdc0258049151a28940be81e7032a17bc2fb859f0b7a03c403f43b587220ed2293c47f03ea0e4c25486951ca1141e0118e0904662c3c0fa85070bf6184c13b824f0de627d435b8dd51541141e23f843102c210a4211842d02c618e46b58195151635c457783a3072a0db2271c51901390ed61d18d4e813b0e7c005800d05d20bec124843108520bc421182f7085a138c1da82630a0e073c2dd81e703ea07c42e1809d15262cd42938ae48b870bdc21689bf13a6271c293c497097e356c391409d884610c41cf8429085a138c17d82f1076a098c28381cf0b76079c0fa81f10b86099c011800b001a0ba4124852714d602741d185ff15dd027604e8a8715ae3934577409d8466057c3fe84891bde1a7404e869e8a4f149c57b84891bde0e8c1c885a18d3a18f41b64527895e0d6411984db097e18645428ad7092e12246f783a308f61a5c39885270b41186625f82f7085a35e46ad8619092e1c8e23d8eed0a691866214837b085a102c5438a39152a0e8c1fa88b88b87002c00682f7085a012c30c8a8c8b77141c0e782fb05e20ed41318423085210c421684e3073e002c00682f70b76170c1b3873303d2267c30cc4bf092a356c23d8dbf0a69170e2dd897904660ba417d8249073e0bc41da826714e6008c0af8995091237bc1d1869d0d3e1ff404ec5c30c7a18641b880bb049e02cc13c88b5013a0ca4184844b02e2179c2ed865b0792059a2ddc2fb05e20ed406d82668a0f0bec1da824f073e0ba41248507004616ec39c8979007e00f44e58737137e12243914739846609dc30986991ad637bc0ca87338e66012c01f89868e67265401e8a868b77276c4d38233007e1ccc57f450785f60bc41da826304ce093c1cf80230b761cdc283848b0e47362c30bc5f30c2a09da2ddc2fb05e20ed41318267073e0ba4124804702c605846b8824f0046057c391874d0b761ce411982770c26185c34c85bd1bde01fc50d8133026a216e6de8a408e73272c1c887388b77058c0b08d71010616e42dd86390c2a09dc11989cb136612246bb89dd1dee274c0ff84bf1b7d1d364ed8aff04660e8c44d472382c605846b880570e721c8c34d8b168e731a6c4e64723846609dc30986991bde2bbc34dc4cb0565141e01184310852108c2168737137e2a4c28382770c26185c34c85bd1bde2a1c0248a0f07be01fc02b869a87bf05840af8133026a04b451c43b5876a0f7c52946a588823b5a34dc2b31515141e25184cb097e2a24546805708fe0e4c72443df8d360ed41ef81cf0e3e079c0f481c9097e267a1efc3df076a29cc39b81950be618543a7816302be03544f343df8d360ba417d8249073e) (ReplayFast.packedGroup 6 0x29c2728e24849b048c12643bf823e0efa4f7c1610506345a069c31713de059a068c0d301a127ce0c682a893df34dc707460d8c1a177a4f5c2c70fc127a6162887093cf347c1a042af855e1a741f349e3858a0b1c3e049e181de059a4e7c12b02ed1cfe17a82e705f6273a068c0d1004114d60828020850b0a1429a473d8e7a1cfc23d49dd850600824edcd0902e1274e4e582b0938b098c4e28266939f34a46e38300939b0ca441749c7864e234a4e2c06f0395270e0cd8212937f0a14180424b84960ac214dc31f0535069e0d38246936f01141bc49b380d207124cfc21d063e000c68c824293330694123429b848a0a6c18049958c660cfa125c2f50495263e18f81a713170874122497f83ce39ba379c1db0de5259602a899e917312ac45c48ed86163ba2062c48f0189073602b89988167009c059412f825e0732472c30f1d3122de18f8eac8be307bc2f848b580b635d230dc35d0c3519661ae86588c3b0d7430e460786ba181a312c35d0c490eee1ae83ba8b53060c2d4428183060a0210dc181043522461898eea8c7b113431e4887862e05a242ec0631ce1216e24f8eec8e5b00d46bb456987fe15a2391c0751aa51ade0ee86b68ce3018433846a7875e12bc12c8df08d3b012c701468b841639d233fc04b1b6510161988d090d8e101233ac3351db51016226863d02de156c08a84048ce70cfc68f8eea8cbf0c3c22a8d471d31190e6b68e07048518f619885968c230c5c2ed86bb02ce3a9c70745c781f2171618b81668b770c84086854f0559137e21f8454892b19dc22a445b88761152218c9d1139e10ca216c2ef05c60912214c09b005a1a9a20dc59b1a990fee22a8d7b0b2d0f7e1cc841a85cb0bd4172819b04890d9e1318267013e3a82178c30b1d2509060cd8216837723942848964832f01546f2403f807e02620b1c06701d60504098404982c2058c024419187f6159a097c393072a2bba062c295032d02366ca81ba81030b44107402380ca26fa001c081000601ac4d3897e8007000c4c180c5004629bc17d82f10e66037404a806900ca0984097808d14b504be03289e6811b01a41da8a57011a3882062c02314d502060018982804b00dc2488d8a8007000c011ca6f0a3a29ea001c079010229bc17d82f1004a000c70385c514d60e4c1ca88b515de03140038023008218f450d8aff0ca6099c09786f31aa22a72097c133026a04ba062c361010229bc0b1899501722a7406c8227048212ac4f98a870cea00a4688866e809306140218020800729ac012807914de000c1b080c5004600ac0148027132a381c02440c594de14540128003018a0d840408191132a0114020804308b5064601280c5010229bc7038a9d01b201540418abd0e5a10a2062c003004a0204537816306ce03141ef8007009e01c428a80b9044e0904041898b1502064421443df94de1454062848306ce000c1b0802500f2020417d82f104c60f7c54b8acd00aa10b402182130ca6137c431442d810205840b1802101720614113898b15010f7e06c872d07be014404184298b6e16f434286931bca12521efc9eb0852015434440c58102000c1b08995004a0104021848307be031417d82f1085a099c6a8442d817614c4214c4310852108c21680d913fd0f7e003815f0d221a4c31c8d6b0b7a0dbc041800100a604cc1ef8dbd140d0f7e1cf83de88b7057c5438a1b090a2bfc25284d30d2616f400080b30266216a1cfc0fb032d021e24184ab09a501265438a1b0936272c12081b1053e0852001c0c5004a02040b0815f0092061c0438003073e2c5c252845b0a621a4c2de80830002013c0298133025a291222dc08114de05840b18aef06be01140108643009e39521cfc08114de058c02b84a91b26020c2dc85b70b7a18e46b58d8d0d260e041cf845b0b8e19bc11380b888b7110c053804500862bfc54984831c7e0e6432f439f810229bc1d785310be20e7c02280430c210e7e06c845a8007061c0408a6f02c2058c0118003005600a42e386430b76116c037802106be0e7c3084643886210a4211842d02c60e7c54545c782c60e7c549445b82c60e7c4f44087804a0204537816301b2171c011845a80930094040804900aa021c5608acd0cfe03644f7445b80522a041cfc2410171021e024802514e60154040816308121f1c30082270b7a020c01180b8809300940408a6f02c62a842f88a7f0482010c05c4025810229bc04a8007009e116c1cf806f018a012404389c3004a020c2de86930d661252043c081012a0e7c03780c514de116c024864300da013c25587230d3a009401389c5139a26dc33989db1366170c3458481138e021c4ee4723812a013c04084ab1cce020a321c095009e2b144e98aa7166a00943914049812a001c024885d0c862c3a42ec39310b919ce4e989b7138627841c9867290bb0e546b68aee8d3f120c1b64049812a001c45b8643161e27341ca85150091190e1c983910d662bda2e3c8b7158227bc5628acd094a0ebc6c945c5958a0e5455e44df84b627ba24acaa7155e14c454e445b812a01c41cfc07901bd0bde6aa8586818b2174537408194de073c28f82f7110e0e7c4e5809500ee073c28f82f7073e272c04a888700de01cc17d842905e210b404081f5161e29244fc845b018a263c1338b3508162cec12c88ec88b72c3c1d785151669)))) (q (q (ReplayFast.packedGroup 6 0x2682731c48309022c0a72fc4b703a222d468880249cb308c46c5408d89560232553c0f9154e278a327c32b1cb118c632786309b8b00ac244836e833300cc247819895ff0a8457f4cdb805607dc2548dc50d692e5666d8b95072233422fcc06304ae10242fc8274930f00a44c34da380aa076c0414beb896e368a2d0c3a3006216846f74b6397d62ff40ea8b629cbb00dc0cc49e793ce33da0e4c0690391273e19a89ce84970c7c0cd824a9a8b11446a28e0e9cb30c2c26f83fb0cf21a0c35d8633142215c419f4d7f867e35fc22c44bd897a0e1272bc4591afe2f9a72ac06f0bd92b5e19783fa9163071c0e2845f1cbd194e7358652888b0c2445843bf887e1112083c107077d16661978598818b00cc062436795ae0d9a728c3150b09393618981689c930c9418048b1862622c2706c1871c1938fe44888968bc30c2419585e0850704141414d379a6e360a71ec5db110e029c18f824905ea1842681c611110e0bd46814e37899611ea5c9cccb17152e3e1848d8097172e2c5c78b928717117c1c54e358642164a711c43f065636026fcc1851bf138860f18a9894930cac6be4a4594922912458c3171161385e1d1879897f72d8460a81e317f519ce18986729c1313ec5774a49949207c40fa8ae09c07184433c427b84ae09ea700c36508ee11b42b2840a99b3029c13f4ccb9996333c1c88cd89bf306241224df788fe13ba5c7c38f171d332e1c98395199512c624d84fe85070f04141427b896209ea6f8c2cb0b39108e18f84229bdb0c842a6859287f710fc1fd4de586121cd26edc32d18d537560c28dd482db11042da816c88eb22443fd43d788ce11d427f42838506388a1eac3d707a914d602085349bab061c107437389320dca4dbc499136d00ee01d85350131342e41182c50fd931ae22085b502dd2df61948d0a96e737545b981d703de2df25b9cb7303c631aa6eacc7f1726075464c49dd9a522774180440f87fa103a603c25904aa301a327c64f08ad326e12c825519353486235845f0aa10bc6178830b1a41374e22083291dad368632784589a3f224468f8aaa9aef10d42a3858e9abf0c5c2ed86bb110e161c0538d5e961715045854977893e154a48acd7712ee24526bbc53f1b412c3e58788709a2f345c6bb89069b9b051c0bb4dc9861e3a1a6e3c1c5136601cc0aa4d159a2a0cf24e7c44f139d2cd618d8333166936f60f18c929b67113c6e44da18a7a244a6ccc18f17f136565fc8d939cf63b242c641138022044a6bdc25b192535de19d8d769af30c2c2c34533898e14ca238c46b08e135de68b82c70fad35d6191830098330c3c60c4d71833e091a520c4d714812c2e1878b0b163d25de2a089769abf13941234d5b91fa0aec4904d538a2a091a692c32b1a4917a668486c70bd11116222844912e535461828be68da70c5c3694b2585722a3447246d38d961b4c59289949a9f06140c38210961704045854d2b866a34aa6a6c3351a6b0c6c1a74be786562f9a697c62b1a331b1c75846c986b21b2268bc2bb05821f92683c4bd08f5323e19a841a8d93018c364885c954f2a9c2ee4c199a5e18b45f3c2bb067d2c9618b8b248b5b03cc07e85ac9677090c24d8b3a968b140431a4043843a349c12280431683125c0d74b3b807a06ba59ac21d16361b2c2f385e89663178c3628d22964b176c35d81670526383a58fc30f0202059a58dc3170bb61aec69a45e9866217a258bc45f0aa52c4e0258e168927124c2a94b0f91fa0adc4904b0b9a820a5a2c4c3170b12221a583c249048a2bfe0218e2a95f727345474af78666106a1a6c3330b360d32579c44d066205ba577c3210a9e10d42c94979866225e2564cac9007a0aa24f5c9eb12412b9618c8da695bf140405d826495af06240c38262959b343c198844d1a0d2b26154841903592b160e18264958315f46ed4abd957201cc13049bf8af626fa55cc26704c22abe26281ca88670f042194aab860e0d02553c5d502791ea63d387a90041183620c8e6305511066154849f05590f3e20c83ce8477183411d412d80da04b2550c44f02f52a7607c83d2947303e451c4a97866a33fa0f6c1ed191d16262f18588952b10741f14a93885610841f141e183c22d8c5fe81e3184d2a3e18485e18bc20cfa546cd1f067d174e2e9813e8cab112432a4a8b8612278e07c816688470bd414e82448593278c43a82c90fc90a6e2bc831f0536091421182a10b252a265c38c9303aa31ea01cc31f034a00e2543c00d003e0442542c2c90fc1003e00781c49503166c27d85248b4f086c2d34a7f972e07a45bb4a7b8abe2512537cb83170e07745cb49f5862e27d2532c51b069d27f618b89fc8b131b142c44a618a42091a52bc17700da05e22f2cbfb1766096c60c45818bca1602524ca45132607cc4d04a4593222aec0fb8ac69483135423d4a3b8b3a313251cc31702ce178c76041eb947207ac0ef8be694732d7c0e98b5c83c328e40f081df16d528e660181f716bd28a61978eb08263019c09840398072090a512c0690395263e27c898e943f001c0e24a1b9c0235440e28073080d285617a82b094230c2c2c249f38b3a30b24f0c5db04ff0c240b4423784fe27844f98236941f066c123459988921662503c59d183d28160a5817693ff062c4ee45e99a1e17a44bc49fd8b0e27e669b888693eb1aec2ed88870b0e) (q (ReplayFast.packedGroup 6 0x128459c8af90ae200ac59e8b2717d60fb41ff85070c7e292a042c19103fe07ec1bf8ae100ae15ec1e38af9010a2ce42b8868d16790216015819103fe07ec57081cf0afa15ec2bc89770aa2066c15383c5144e04ec04285b90c72371427f8b32878f06440ff81fb15c215ec2bc8681099215b459e437f83220dfc34084c9078e15d42b98b2f145e2d421e3c19106fe1a0426481fb13ca2baa1bfc3930952015c0c881fb039e0dfc56c86b500563bd4349437f86fe06441e385bf165a175c09c8a510ae62d441ff8bea8baf0e4c02b8cda8b7f015c0c881cf0af615e424f85bf054e175c24085b90c7215441e28d968baf04ec09c8a23141215a42b98a308b7f15ec2bc8976878f0dfc58183c7026604ec09c8af5143a290c1ee8d64878f0e4c25481cf0b7e0f1c28345bf8c8e16fc00043c787da06445f58ea686ff06440fd837f0aea2b621bfc1cf032207ec569839300ae00ac6cb869f0e5a0f1c398868f0d2616f424083930952015c6c6837f0a0e110c1f68beb0aea2bac1ef86710bae04f25f5c57b1bf52b4e1c984a90af618dc6c685070ade15d41f68dfb15d519165528d07156613542b78ab489ab15ec57844cd8ade2aca0c8c19114b106f61c7872c83231334347868501d613540de899115a6073c68389ab0ade26b44ce857b032234cc4cd8e191351133607584d5037a15e42668997135e37c46c344cd81d606f456984ab099a26ac4ce857b0ade26b4322838f13362bc62638d428c8b073c35a44cd9a0e13520dec4d51a0e2b4c0de86850d1e2bc41c981cf099a12ac73184d2899b2b4c0de86010d0a1a3c57883930c8a2fac1f688b91b0e1a041bd8ad309aa08246a585670ade133428a8c5895e306f4342868f15a6073c5788d6d09562bd41ca86b49b2f120c1ca8ddc95e335b426a8d07037a18042de85fb0c7201545698e63039e2bc41ca8ddd09020f14099841495e32bc4581856f03222c126c3c67f0d67012c17e82eb0d65341e2bd85791a0d352e250857d0af20a840cd84ff168d341e1508976837b073c56984ab00aa06f25aac57d05fa0bcc2618e6b04c2143a569c4d5041229b2359ce690d6609223c0c68109862cdc11380550f8e2b1a26ac4d501d6085226ac4d5030a125c52387810afa15ec340847b15a62d3e2918b2295a72b4c1c8877495b715ec2b24ad38a462c223c0c78101d62684551c523135d291e2be857b06c2341a51ec57d085e0bfc2138421160a2bc41b08532945f12842bd8579096928862ba89aa942715cc4d649e58af215bc54c8ae907b234823c0c0eb099e08521b6c3a306d915b62b88b39164e12d61ec855089030e54729447d87260e54578438d8abe23420dbc3f508f9058e5848391135d05062af878081d7073c0fe820701d605040db838d1cfa058c213842b0806159a0b1c03d05d60be46e084810942392c35883db055a06c46e0848107b61ac475082fd05d6159c1f684b51ce213940b144b58aea2acc5178db914a112067508481071e290c54f8ad90af615e42ba85650ace2c0c22f83ed0aa236e41ee8a1c89033a842bd857915b62a8c523856707da36e451085750aca2c7422f83dd0aa111f612b88d0871b05041038a5f0ae629e20dccaed0ae62d520dbc1b9070e081c0dc838d036e05020dcc0eb028206e45318401871e299a0dcc03d09420dda0dbcb4f15b9068e586838f15e9058e6f082488283082c53640eb841603ac0b181411621058e075820b039e352c34281fd1bae2aa20a0c0eb0416073c6a5868503fa2aa45638141149615ec06d89fb00b622d425a84a302c62cf20a0c57d00be38bc20484a3036e120459b40eb9a961a1410381fd039e28f407581410d6e12ac6dd89e51bae06e452382571cd6293a075c1cf041607f41038d4b147a11f434886390346128c25580eb1d41068e0e78d4b0d0a2b4c0de814082c710042b6414183fa2962075c1fd06c200f42be857b084210ac0c2868108f62a7c24f81a315661cb45098163028203ac1fe8d9695a72b4c1c681fd1b0d2b4e0fe820715a62a6c73780630ae62c826c3ca6700c6296254dcadb00c62a6a569c1fd039e352c3428ad303722962569c1fd040e352c51e857d049e2b4c55a8257169a130c2874ad3840e38b454cc57315b928f63428a991576361c51e857315a62b0c1ff85669a97081c10585790c6e3a645638abb0aea2b4424f857315a62b0c3588abf1a96120c1e2836f07ba00d450b4e99841607f40e782070d1e11f453646818afa15ec0c2835f094211ea240c24f0a1d11f62be842f05fe109c210818508fa0d8404384a10a661202043c6811536021c56c468186c215f4217857b05fe109c21081850d0214cc23d84c31d323a9e2b98b049d3314c42b98b4c9d0f2d0c2988afc8d03126c24f8681095615d455946818d0215d45a3447d830a11f47438ea11d321ad456c4ea1895212ac5514e998d021ad457e851316113a1e2be857b030a0d7c250847b09821202737c573156912062408add15d61ac42b78ae8890315d42408b4f8ae62cba240c6b10ae62d4223ec47d15b62c64298857515e22c743588b0c88fb12a423e8ae70d022d0c2908b4e88fb12a429884d308fa11fc2408e6f1ceb2bf42908b089cdf15f42bd835f08f613347378063081218043228e739b9e2faa738c73315c539be55986b11549399e5888af90722) (ReplayFast.packedGroup 6 0x2146a441cd85fa0bac1798263039a14841248aad01ba095c0cb89a4839b00ec04282f8837315f42bc84b08347144c53e41498a7a21ea089c03106d9019e03480db157226ca030c06700c2044c0a4811307fd05262ba8aec80cf068c5364061834629b4030848308fe39d2030c1b90d221a3c31c806714ee052401d8085030a127c03081cd160a3634342857d0af61c3423d84c909822a7c5808da50a1221720e6c0851cb6127c01d857b0af215441e2836f1b2e00d4018898101ba26d20dcc0670952044c01d81b909a601860428e5b093e12a40898149007615ec2bc81cd15d62b6450c80350aa20f141b786371b1a0d5c2b48beb147e0fb4030838086af12a41bd803b1536373c1c041cd83e629720dcc03b15d2134c0f98ad0822705240d1803b1a0e044c59c8b510952398c0de8ab303721a3c26981dd15a106e60de8ab300c612a42bd8d8d07020fb42b184c11696170c5684113829229e408981a3007602140dc81cd06b2289a0e6c1cd15f106e60dc8a59037b15ec34641b99a0e398c01d80850372146c1ab83ef0b862b6c580845f037a07fc51643ef810a2afc0de8a1706b307fc22f8ada86af12a431c869109a6077452e41b99a0e00ec0dc8e730c8218e41ab41cd8e5a18dc6c68adb099239cc55441b9810a0a7c0a882d8822705240d18b27165e12a46838b2d15ea2c9c01d81cd0226288c0dc899c839b15ec0e6868d154906e601d8085084215e42158e5b053e0f8459681b9054721ec43b854310cd044e57a803b010a1084215803d06a638141f08b2d154a07345118de9053e053408941cd879a1af40ee8ac2829305240d18a6d1a0e36420dcc1f5158505260d1814915322c9a033cb2d093e019a0dbc5a113a905260a481a307fe2cfa0a4c1b9034605242b981b7090600ec290851b15c62aec5228ae70b4203744e44149890612cc1ac803b010a1ad4348868f0c7236343388573147e05244c9802b0a0e073434f83f307de0e6432e867708a6158457685210a362b8c573871309b60a8a0dcc1a304d62be20a4c03d029106de2ad81b71a0e06e21abcb53161206f451941ff808e39120dbcb3f0ade2d4a033c0850af615e472d8066834706dc0ff8085092e146401d857d05fa15ec17981850a46068c386847b15aa12fc13182f9837e2ada0d1c523034612fc55b81db15a907fe28c8a74837f095c43141b78a3e2a8c0b1c68b014b0bf41758eb280cf2a4c2a8403b8076019c6b681630149068e0428e38814b02945a7806682c7148c0b1406780ce29b2070c47d13360e3c4cb4067814a00ec5338393130900ee052808505fa0bac06e8a6700760e3c531869d0e66092201dc0a500760194034806701ba0bf400a82eb01c2292c345851f0491038652c8a6705e60bf4130857d0af6109c215818501c227ec4f8849708f612ec25c840b140606dc50040e194ce0bcc17e82610afa15ec0c28a6d092e11ec25c89bb14e900ee01e80a5010a0bf4175803b06be11940d681af01ba092407081a30a3e2c9a070c09908da0bac17c85bf0a4236fc59f840106be298a01dc2fd085e00ec06e863e8077021401e8099014a15f417e842f0af60bac21382f308420be42158185004203841ab80dd01b6117401d80ed028e2b2420c8ab9049211ec6e3873303462c345938ac308622bd44fb8add154a12e464d8031013607640bf86c8814b06fc0ff8085007a01ac04c836105fa10bc0c280dd01b60294010845d050631b222ec08505fa0bac0d481af093609221abc1491bd603b20dfc1bf054e0d5c57c82a7030a12840758aa9010a1a7456381db0f010d5e0df835707b30214359869c86af15ec57a826b15e22c12135c5730ade2b646838b0284b715bc5a541ff837e35b44cb41bf86c215f417e842f0af60bfc21382f3084206141ab83d909060e5422e80eb0a6611ec25184c303fe013c038806b070609ac4be898d135a26a412d817f11a223340df85030ac237d20ffc3d9072a061422e80eb0c0615ec2be836108f6130c04289a9131a0bf41798263132207740ff4603830a15ec2be836108f6130c075808505fa10bc17c842b007a06b41138603029237ac07680211d7218fe06d80a48c072cac06d89f715862a940ee85d780b61f1a2dfcdeb02a60ab222ec3d9072a01de24f849b08be120c1ab82b31c4e013c03b806b131a26744d289ab12fa12ac5aa89a909b6096c22e84d5135911760bf852908ba180c0df43db86c2021417e842f05d6061406e8099014a0924010828303510f661538a6c86ff0bf421782f90856036c06e80a5004200ec0768149164d0a9e0c28497148d07fe12b88608323146c5914085810a06440fd81ff030a03ac24f82a680a7014c09c8480854f29b453b857514bd02160428a6681d715f42bd83611c6d021604280eb07b2265c1bf819103fe268425481fb1326073c2bd857907b615d44d589770aa20a9c1e286bd130115b628488de87b706440ff80eb010a26840fd8993093e28821ecc19103fe03ac04289a103f6264c34084c914250dfe0c881ff01d602144d081fb05d60be41c78997133a0f64725408586f606440fd81ff01d60bac17c837f010a399c7258b2707b30f641ed82ad1b0d0ffe17582f3069615aa1e3c51b167d02160c881ff06fe15ec04284a30966159459e4085832207fc0fd837f15c2015c0e78085093e))) (q (ReplayFast.packedGroup 6 0x3392079c35f06c203cc6658523172903ce0798523029d05f63d985410ed9053e1b0835f171505261be856c81e70d841af8b94813b30c461e839116d101de00f87ae80bb0cdc0bc401f80f60d841af835700ee30bc619839316ca30c404e801f08b219e42ed86bb0b8a383c751853700ba054c2ba8c2080bb139401680ef014e0d7c1b08c2f06aa0054006809901b630445db823300ba026c0db81490b5603cc07886e104961b6a0a4c17f02fa053a00fc09d00ee0d7c1b08c2f00f60d5c6198c3107262d941aa8015001a1b5c06d8c11176e017404d814901321bb40db801f17aa00b432b401f801a005403d835f00ee0d84617835718660e4c5b28c31003e30440a480990ed202740538a8707ba0be20dbc6010bee1adc293814f97fe07f45f6414986be054c04b8c2103e61c5200fc07706be0d84617807b06ae30cc618839316ca15fc144801f17aa03dc0a486ed02a6308200fc01f001a053c08741498512119423b835f0526154c61b409d80ee0d7c1b08c2f00f60d5c619839316ca03745cf407780f60d5c03b8391071e2dac06e807b06ae01dc1c78ba518aa305404e8233036d027603d8077071e0d5c1c88b6b01b62eec62a8ba506b200c400f8015001a006c04e85c10c76052433c84590f51052635d81491c1e12341b84359874606de2908c4e80ef01ec1ab8361002a003461f839509062d9c61e80771846054c04c80dd01b6073c103820118262e845dc8bef18021adc6888e3080ef01ec1b08357187e30f4533835f076a15fc232836308ee01dc2a883d50ae6310c1fc81b680ef01ec1b0835700ee30fa1abc36106ae148c622435786ae0e442918b7108ca11b460f84d90a3e073c106820b040a146462d8c2d17f2303462f8489006e018c34a805086af0d7c2918c3a85ff018c12b86a908110be6239846d08ca007c00a800d08ee006c3d482f90d860d142e2889101de1cf418f819b142a347217cc47308da119423b8ea31b061394507873c854f34dc44842a38302060c170429f8d8e1662135c53d1a89096e2ed816283ff368436141e381de17120dbc46d08ee158a0dac319069d0646195833e80f701ec1af8c31032219e42ed86bb110e385c751419188b21e820b1c67908b105262ed86bb0b8a0f3470741138a6e03bc069407b80f60fb43cc81130daa0d841aa801f002a003400d87a108aa19e42ed86bb0b8a221c4488e0f1d4603bc01680a7074202ac397853709ca196c1db83b9082604cc29f875d0206092c71e8e250b9238340a9814b16b2167a03dc79902261b541aa801f002a00341af801b0f3e1e8422a86790bb61aec2e288871122383c75180ef005a029c1d080ab0e5e14dc27283a309d6139c32d83cb0a560394303879d0cc2001420686e711ca1d741258e250e1a383404c807b036a2de2089c7a1087a1e6a075c51f048d02961de8a951d5102362448112810b30fc0f48c1280ef15d46204061806e0dba028c23103ca362a000c3d9000100ee0a980988003018401d800109ca014403b808516222be44d0848914ba03740db808c810b0a9c0b1899a80ef01440308077162201845a7407780a202941538ac700ee2cdc01d808505fa0bcc17c8aa904c606fa052c2a7158e076c17c8aa880ef014415383c680a3014403b8b010a362c2203bc05100ee03ac04689a90a3626ba046ce0b14e901de028807700c2064458c407780a2000423f803b010a01dc683808d169615e46a48ab103c622e4348863902923712046c57d0986143c12782f9011a07d4710408d8076191402a808c80ef01440dc803b010a2b9c0fb886a80a3297400084e5010a03ac028803d00d6036c05283db071606b2028c0eb094a000423f803b00a2265c0fa84d30d1e1a1403b8d5d153d01de12b819680a303ac000847f007602142d0805104b625ec57f89ab00ee18e43488531010e15bc0de89ac80ef00ec042872d130201dc0ff425b807611fc2d084e5010a07d429886910c7237141e2825b15fe29dc01d872d141a00ec0428579053e0a8a12dc03b010a0bf4175824910b6277c39689b5053e2f92028c001007611fc2d080eb099e291429886930b7a01444bd89c900a626e41c389d080a300ec2678a450a621a3c35080eb094a000426d808505fa0bcc028826b04b6142a135c24f04ae22cc4c64051810a00ec298802b0a0203ac34985bd00a1096e28085091aba098c431405185fa0bcc06c8da30106099c02888b313d903ae0308a668003018400080eb162907362b78b1c81d714845914001807602142be857b030a0d84153800115f22ccc4e5849b13aa03ac23d8ac700622aa425184c3166e095c0e689a1007a01ac1bf81ae839b076c02a8e3b1b4500061b0857d0af6061400084c308f6126c28d8b48837335745aa40018002357452e808783ba2962000c1cd010e00040dc8b42800300ec29886910d2618e42de81b9000200ac01889a501ba2762000c1b9090600ec042836f000206b40d4845f093e2d1c3968a2b16520a7c6b38ae300ee014c5264001807600f402389a5145603e400041cd80c2061457e849b04d628f2043c361007615f421782ff084e10840c281cd06ae3a1c298849b01d614cc0438b4d1a0e096a1abc03b0a622b3a0e6c1cd1596148456a41cd8d1e1a140c281cd1686126c0758ab11b76293c1c38b2a839b1a3c34281cd05f3) (q (ReplayFast.packedGroup 6 0x95c2908245075e215a0e6c06714ba06e406d80dd000229644de8a55079a01ea0deca7d14ba019c0438a670a3614842b5833b039a29d452c81bd0bf107364c689a9075e17e20dec0dd06fd038654f84010999019e03389851aba019c0de80e1037a07341f68a7914ce29a41fa8a370296104a0e6ca5d00ce08040de800114aa29e453384a71cda372c28340e1872603845868b2108020732100c00103d207d44c4406784020bf417980668833000454144018af615e424e84b487c3080401d41bf94b206fc53a43cd885e109c210842b04aa1bd21e4c4a91cd90ebe0008989046226921bfc001075e0dfc54843af846208bc4ec4397891200dc1188e1a86ff08cc4e0424b8a4629f204fc00d0492091404f86ce82830bd417382a880f707a411787fc80ef003424d84e2809300340248094804b2fec0128b6b03b6300a012c1f503ba2d7a006c3e1079a00343c38401004a374c195824b0832115434186330cfa192433c85db0cee35f43ba877f0efa33dc0be83ad075e15cc32e83c9072d00960a08077081a0434012837f00f51006200875888631664682854a88031e1c00683e9860a395a0a0c14107c31e1c00683dd86560fea1e6c6f904971e1c03b8401001a0cac12543718a423192006c00d0ee10dae182836a85f334243638cf505f23b0a1b5c2b9067d0d9619785091af90d8619b8e8286bf374c2ac82591af90d5e227805c80ef00343c380770f1e1b9c17fc2c70363137c0c8c6830c6605f203bc3570f0e00342ce845d08b21a0c319852115de01dc006817d0ac21b920bec309032101de03b800d058e0b043ad4077801a1b9415d86e0803f02ec1b5401b978a35ec65e4015866634ea006c01f03620c6c299846d001a0ccc10e8ed113890036236847703620c6c00f856505fe119400a800d06be0d946ac801b066a19d4695834b19fe05040d783dd00ee10741b0817d07d20f821b0c1b1044e0cec299836119c233cc6538c89197e07442fc407788da11946e68a05004a1c3426c8b7280370bfc1b880150036035403b8533177e142423f4371802a11b46ac80bb0a6611fc1b5cc070bc90bfe00f81b10b360db476383dc803f0bfc00f878c85ff06c427d859b1d9e10d422e877483631e1c1b88787087e06c422986790bb60bfc36d872f0cbe1c941ea845c85ff0c4c44881670dd603bc1b580f7079a10c20f6c31313c5074e35781d303ca07a40e88c9483a715bc0e981ec849705041fd41b188ca003412580971d0a0b44291821705fe3b2c0d842ff84960b4404b846d002a356410a424b88ca1e1c2368477087e136412584730b36115c33c86bb092e0094206855105fd125e39787991b061e8a17fc46508da136400681ad0f0e0bfc25884a1001a11940d684d102fa125c64244738cea14cc239846d08ca0d8400a800d08ee006c1a885250aca13fc57b80b901aa037c0a98147080d092e3c3843f001a11940d6846d09b2156c258846d002a092a2adc46d08ee158c18e859b15ee367c0a0857c85ff0c642ad82fe8afb00542368d59003603542998361188631745e089bb181515be64681d7195115b61958569858e2a3a299c5330f0d156e1768cfe8a6714cc2808a490ee114ce2ad83190a65156e280855b0a3635f4192841b1a6a0dc22adc5010ad2156c2b6843f1afa115c19886770dfa1b1c31a84010f2515b62808a488ad31404524856189821d6a2adca490dc914ce28d847308da3a34287450b98f6321c0ee8c728983096c47244bb971a12ec5c8435581762b3202ec0cf00b905f61aa817c89770e3c5cb43e982a20fa2258c7050e223b5438c407b80f61e8a097c12f13ae1d32257ced911211296189823302d1128e00082fd05d60912250c75d1a461e8a24bc7590e16063c394448d9db22c7a1abc35f06ae30ea23fc01f0ea911f64f180f90ba5117620a802488631d844488724883310f422086fe88173554691440186c2113c0928e0087f3150468d43f386463a7a1f7c30902ce176c1f1c62d03210f7e58f866907a104fe03e813e86230aec29f830b1a460c4436282df13290f7623284770aa6155c1edc4350b3613ec76743d989f6262a1eac59b0cd90ee619583b8879b0d7c1b2854f086a0fa21e3c39116d50ee61828d2f17cd0ed62af8d310c790e2e63c8c7103b62dd21c3c56518390dfe1af836506f710d41f142e585ca22da1aac53d06a90dc600f87ad06e21d0a1abc361188a0d5c1c78c5486e3096c448436d864613ec2c6436b8f4a03e43754363865e35f21aac53f0ec90bfe158815105550be608a855b080d07ae0f58b628527178c1ef424b83962fc20dbc3351cc105fe1778242829f0ccc6c740f389163962028c22f0b1100960a7817f01e601441058c83036e0be4031824b029e05fc0288293039e0d7c6688ceb004a17bc34284090a3233ba17cc14f01e605fc0288205193d092e65b814f8a460142012c2310049014614981b702fe073c079835f06aa0be46678bc919ca1224125851b19ce32c425784db075e096435382ff029e1a8c64c836b1ad608040fe8cc700a231fa1acc3371db50d5606d80f2829f339426d81cf05fe142c64c86a303fa1a640a78dde85ff12bc17f42f9836e0e3c1af8c308527147c290824b99d206dc1c7835f19a106de1b08c3c82ff0d8461e846d08ca13641af8c47071e30c20a7cc7f0462) (ReplayFast.packedGroup 6 0x139405380031c922a3a0f2c309030a07ac3808d5f07c5074e3938187030a074c0f583d90656079415a84b50e2e1bc414882ab0da60f5a0f2c309030a0cfc3168d5f0f6a0e2c38041d3861207ac37b8187030a0d5411a82e3056a07640f28df903a614746394235846a1cd21aac1870312098c130850106a911be4bc82591a1d007e00f846e891f017c2048dbb18a109ee0c3827b091e324c0eb8cba891f07440f48ca28913137c009447f89f637e21ecc32307b111ee19984de88df2ec45df825717650e1e28a826486070b1c37142b18312062c5398a7506010aae6af85e685231c1c3818113863e062c0c282ab02260aa211ac62b1a121b1c1eb422d83a207a465040c58316061407782b106420c0c23d82cf056a0a240e78be918360b74062862b0c5a17d42ed86bb0d5a11fc60d818517d2123c237847901f21c9c1168ea30a8a14a41c3422d891e08d411688870a8a0a44296862288ff061436c86ef110e1224751447b983e148c6a74291864e0a440f5874a87bf0c241ef43d792f22b7c687438b88820d26318833e85230ca437b4233888211520f5c18703120cdc14841d58dd223943af401380260cd437b801306661d2c218877a8103063c1368c7a80a3140400d825904ae2f0a009c06700160624009818b0032014418e830101720252028c46708f2014404081eb0e4e0e2c18c83d70aa606140ea8349094e08cc27687a709821d7a1ebc08103d60e2c18c83490e4e01442378467030e11e40c2815305a2154c23d849d07ae0f9c0448bf088f7119c23c8553030a075606e81d487171c9c028818903160c040c28a530462296a1a4c00b003a053408741eb8e4e0d2c0f58185030e074c175c1cf08de119c26c4233830a11ec3b541eb810201442338479030a0c0c18c81eb04661c1c2a9849d1a460bac0ea4233830a08cc3b3843f091211546a38886846712d4005801d021e061423d86e283d71dac38b87b5087e197c04b86ee83ab075411a823318f107565d68231175d020602881eb07160d4418c80810692075223dc0f708f50756233818708f206142a981d50e0633041188c8a8693061c0c284b1093a2a241188b7703b631ca040c4670016007423c8185010236a42a983490962307c1188bf8869306146608c8b06922f8223dcbd304622f3a1c5c1eb069d0d2611884a083d701440c4818b03d60c040f5834b030a061c38f84670016007423c8a5314b608c43818d01010236a4258855309422f6a0f5c349071606140c381ea87af11fc29f847a87170d246ea87170e0613b438742eb814e16cc36141d58716135464881d517090a46067826080a3000c0288d2884f7061c0c2850a841f32140ee8c7080a30c640288187031206145f8820f0e4209ec5f98be90a2209b4131874684f71c840c2818717e2002c0c4801d04f60744117826d180a2e743a3851105d509ee0c2818717e2305c28e8c1e841f06140c38bf108ce062423c8553041e14fc258818f17e62fa4288826d04c61d4a107c187030a302460d81d117e9014618c846708f20614107827b0e0e1c5c38185530a7e014213dc31904f6061c0c48479030a353c1a884e10926147406b8c1718522fcc6028c5704c22ef414882550e8d09ee18c800b003a0d246d4827b0ed61c844fe818507ae125a028cc1b00a22fd213dc46708f2154c0c28b6c841f0c6419d8467030e002c00e8479030a138c3908703041e084c0408da90aa609ec36c44e38632119c0c3800b003a11e40c284e3041e084c0408da90aa613fc19d89fd0dde09ec3b544ff830a147c24b427b830e06145ab80f717a62f445eb80550a2209ec5ec44e386321c1c38b84e30bc61b142c144e391221c3a040c187030a0202270c3510a3a11e40c28ba718522fcc24b84930e420a4462b44df8312062c18d8df90e6e0c0226ac1e703a22e02266c26f0b3233e419e44b5812e3752258c7210a7e1d02253c6df0a7e1bba250c72101ee1b6224ec7070a7e1c5a24dcb7d05b9125e2448bf3045e305a244c23504662fa223fc76b0a821ec223dc53d0ec50a7e2a78d0c84cf099c14f826088ef07f45124473864e09bc68f4427884e176208dc11b18d511b619b80cf02e51176276845c88cb09bc19e43ab86d20eaa22ec30b0d7e0d02229c43f08150bde18582f680ef08741308d2700ee090a217cd0919e910ae1958429860a2c92213cd090a950f7e54689e2847f04041ef423d847a08fc180439f83b61022030c0330c7235ac1cf8060884301c46b1440181ce0a042e7811c87ff1714214888686f301144db8379093a164a050c4e101420e72006c00d139d0fd60068dec879b00344ff43af801a27721bfc00d1aed0d9e0068534849b003412640d1801a0342179c00d0e7d0bae0068366853f0034271412b801a04aa085c00d0215092e006854c840b003475c4201801a36aa0e6c00d0a8d06fe006847a80430034010406794fa019c1ff41b9853e1ae2070ce7d0805021e0068dd5148101e625f82051449019e033824b14d9019e1258a7d0002297403381b900f2084c070851b010e0bf41798263037d03861c9839514d2146c2908a6705fa0bcc131808709aa07340708ab4839b073412b8a74839b000417e82eb048a215c52a823114e106f602a8986837306f453e824b14ba019c0dc81cd05fa0bcc131808700020bac4c682131352))))) (q (q (q (ReplayFast.packedGroup 6 0x318401a863906e231640468ba900ae134c34985bd1b2e0f1401582a11dbe012a02bc03b18a6073c0fb81ef18562bfc5fb404f8076314c0178b6f004e30e401a86391b2e0f142ba872d189630ac5ee81510829012e1598e4f178100ce01d8c53095600ca01ecc1d0076314c2548027187200bc5b780350c72365c1e281f518961ad425480570d1e1a4c6c685bd0a0e12041f68133082100d660e86910c8216e40138c39005e2dbc015803b18a607d42988e4f18ba2f047358c4300ae12a4625838109020fb40998412805f009c61c803b18a6012c6058069005e013c01a86910a622abc62e4035804e30e4625804b181601a40278deb17ba00d4017803b18a6120c34c86391ad60dbc39683c518c200f4615815306a61ef40308bf6807b01a40138c390076314c2418d8917ee319401e849f035a072c11384c51a4231742bf858b1bce3162027c04b1816013c6218c1d0076314c2548027187207f45fb839706e23162017c03b18a600bc5fb81e9183900be0258c0b00d200ec629803d183a00bc625405583d200bc01e8bf6809f00cc025c03b18a6012c0ee8c1c8097009c61c803b18a6120c0258c59183a013c62185c30521013e60e8055009e2f0202ac027187200ec629848300b61a2402a404f983a00ec62980271872120c7358c5d0d12017c0e9404b804e30e401d8c530956120c26986910c7202345d4868f01ae307201dc52318c9009e01385a51895009e0138c1c80673574605402f839e07cc01d402780c600bc5e0802718a6036c01986911ad6149c06c8ba880672dbc62981e9009600cc621404b80521a6c605403387260f22017cd6d17ee00a4605802718a62f74019804b049e096462e804f18b200bc0328b6e805f009c6298d9b005e30aa032c02718a635b45fb81e917ba00cc07985f70b7a00a460580b30be22f8c62187231895013e6b68bf70052302c0138c5317ba00cc025825918ba1314127849906ee001c6ac404b80f62ea40f48e0718b203cc1188616804f2f740278bc1183a01946218df316de009c7218c0b0052076c5fb804b1ad2392c03a83c517c604d40718965016630ac2dc82090b9637fc5a04065983a2f747238ba900ca302c6b6807f17ed019601480639ada2fda027cbdd00c601b4032806f17c62dbc605819717ee307401380e3026a013c00381db1c960f1409d8c2b041202245a084b90512317408185cd0811018e5ee819517ee0fac6058c1d00c6082c1048b6f185604ee013813b0de60f42031c19517ee012c6258c1d07d6302c6b48c4300c63874113831118ba1f1c0ec81db04e90c4625c808884eb2dbc01dc03b185506565ee81971816307472385ff1752310c03fc22f0066378c5b781e700ae06541018c2b00fe04ee09d8c4b1bb22f720cbc029183900be62586b10aea3182014c02916de00bc6218197187237cc629848503a2382c3998c5d18b2095c11884db07162f0435b85fb0bfa1a646b5861509de03cc0c9827500660c421c5c02901b62dba0cbc02916de065c06d8bc083a72f8c7168c4a832f00a45b78197037b03745d4419780b600a45b7802f1886074473b85ef0d0a102402ace0b18b900a602a8c53037a30e4014802f1886065c0e94055837a30e4248805509560e541cb868918b20a4628a8c5c837b01540178c4303a206f4629829108121adc62e8e6b17810a4601485fb1ad6149c0798ba91c0e31620e9c5ff1781065e12a81d103a603cc62c81970a3e314a0cbc1d109560e540cb86850521074e02a85ef0d0a102435b8c5d0a32314a0dec02f188617fc5e081d11c8e2ea411785d707a100be0e88063071606f40178b6f072230e47238ba9045e14643e38c5c837b0e7c1c5806307c62ea40e9848b037a31642888c5c87c700a41c581d107c616dc72780d917810f8e031868508120f4628c8c5c8717314c1c58393073f00bc5b7438b896e018c0e88e650523121434784d281af1a1406b86b7178100be25b81d101ba036c5d48bc1045e00bc45a8e5f0bf630e46b58c750cde314a0dec1bd1b3a0a421aac10107a10bf601e8e3285e70c241a4423d800208f214fc40d053d0ac621f8ec4855704041fc405383ee014a148c055073d0a3e2488e5c83330a540cc41b985de06e20f5c0710ca5074e017897e83730bf417941a388b23af433b418b864611fa0c4c1b91a45044e3938113063637e427d818880a301445e682551949062618d8df909ca06240c28243014e27f43c5411383461c9c0c48185022637e41238cfd0646029c3ab818b03d61e5a0c5c757014e062c19382bb151d062e0f587528227068c393876f02260b8c1928189030a090c05384e509f62a3c4fe82b50ea609c438b84b50555044e27280030312062c0c2825102261d4c3a88d5f02c5044e0c5818909ca000c12881850612061c193827103a6044c38b831f0eae2c9437780970a3e084a128c5791ae9044e193830909ca061c0c28ea311da1ae436182b5068a044c2e2875705160a3c311825104a631cc2898c6e83cb0ad44ca41d389ca000c694818714b229f412b85130561068e39381d3034607920f5cb31110d068e3938187002a11ec0d184a283cb07ac37d82910f2e061c0c28d5f0d96179c1eb41d38e4e074c0f242ab858e1bba148c18507b108d605385e083cb061c1848303046a06240c5818503ca15e41918df90486) (ReplayFast.packedGroup 6 0x232c1e9833f82161f9a059c353067e0f8c1fc843d08ae19e434185db0c6602cc1fac8910f850f8e08582ff07c50f461378aaa867f0d4c1fa832b07f213ec1e88253861210fc5248e2308ae094c13886770cf21a0c31187bf0bb618cc67b827f067e029c1458a0f0fa90fe617f87cc8323064422b43f586a610f422b86830c66042c05987ca83230b1c0c843e388e61f221e9c32707a30b1c22c8683061226521e4c255192d075630d81d4878f0d9448d404f809e05da1d9c30708c903ce18580f2876300f468e43a789d607521cfc59912dd07c6222816883b7148412240fb8d7603ea007cecd001d076665b8c9f03a2320a031c0631956325c0ed8b8880c7018c0f881d882db02ec08a816c841707bc63d40fb9d5e082a007c00f01f507d66b686430489079e0fa81db194501460fa81e7190d006e028801a84130c6c27d8a81041209121cbc43d1d49090e1038dad04850e2e28d801483f7087418d8daf029e144c0fd8244852b00240ce829486f70ef41bd438185ea03b4100437f866a19d416c834a86e3118c69c40fb943e03ea1b7c4c71ae50a464098d23100d038607082908017080400541d983b22e0a1b3c0c30d490a7e21a829e851f30ec6b5828e8497092c22b435d887a0e641d9423f963e176c33c84550a82105c11f435b8bb618b46a841ff83fe3a421a9c91b06ca231a1a2ce4b048d02e6092844f017236da019c21d00650d0616b82eb1859080e1018c0c86230c441a0838f078d0d0661f839516cd0c466178c3307262d9217ec1610865078629181e085d70bf417543038882210a17ec2c705761f4a175c7d9058223ca16ec2c504e20b7214ac28708d6072a148c41f1c5109ee20a8c4c84d30cac1b5412786560cbc4634053866e014a03dc07b0975023e167819b011e09a2090c127024109d627d8d2684b7066c1ec4251883613ec2cd836d05de0914742835105422c1a090c1210031093677085988497278433c4231823a1744002402189fa13d4010422f861e05a2108c369074d065e220819683a7074c0ea420b8bb6340a102c315087e043a0fec4491a4907de0cd8cfc820f03b400c406d820e01b2015c107005500a6083802883bf041c1ff41dd820e16b2002c1070009075e083859e83ab041c33141d3820e16aa0e6c1070b4506fe684854b12d506f646f854b12b106b6282859509660ec20b1c31b02c5067e1658240832f10f44264195820e0c5433b86790d8e1aec687863d1ca2161c29484ad090e13a4343418b868621320c3c5e90929058e58d8162830b19dc119417b9d9a07140398c6882a318a41d4413b8a123a6a095c43f0732152c06185090b61044e1178bf882230cac183859904de33ea087cd551d25042e2848a48805f06a473d802e81a7342457980d312f103f62ec86b9094a3a8a069c1070a7e016473c8d2301a61b0c07180fd068a04744438c770b9d041e3c2835d06b610fc6e8405b863a016a07dc44f009e05ea079cd8304de345206bc10701a201540b940d18196031c00c40c581f615041e940b98806131c15940b3858e05f204fc30b142215c439a408d889e3aa2044c19f09ae085a029c05302f501fe577854f13a501ee03d8cd30722337203dc3950726333203acd090d8e11ba036c1810452169a032c25b0b8d018e5c381df192501860fe82fc8017002c04f400d8016003202fc00b07e9016e005837e80af002c1b3405580160932029c00b01a1013e005812a8097002c08540478016092a01ec00b040900ee00581cc8043002c0df40198042002e00c85230015007663c8c9103ae32e2005c1850016061c5f8401980160bac13d4013887a102a005c709030e061400580130636089c6fc811314ba307c24483470a3a0842005c76f0e1200ec00c803d0612011c1a0862d0bb6062c005801d0096043c5e984a11a3e0752025c04706120d0431685db183e062c025858b018a279a025c18b001600740c28aef02222f4c13f86e301f2125c39d404782260c0c33981b10f4d00f63b7803b003216740c28c1f17f2044c117823113fa15a4377401980761c243b7803d03161c9c00c8047030a148424b4047896a0ad454740198316002c0c28019183e2fe4089822f01722eaa01ec1850b3a1e2c60f8bf9022608bc11889fc807700ec19580130edd00ee384832b0ede062c113832508ce002c00e84790912340418d834b1b52154c0898a1715a2106414a8756806b157c0134033866e0942017c69d008e0f9a015c0e300b2167a014c059013631f2013cc1d005200ec6298027187200ac1ca8b6f071e310c0358055189500a601d8c53004e30e4015839516de0e3c6218e0b18ba307401485fb0d3231942908c591bde06f2014c03b18a6009c61c802b072a2dbc1c78c4300522fdc60e8e0b189600bc1fe8be3091e302c2658476805f00ec6298027187200ac1ca8b6f071e31b462140298056009c61c803b18a60e545b780dd1752307401d8c53004e30e4015839516de0e3c6218e0b18ba120c7188029045e17cc605861509961d3c1598bc0805700bc5b78027187200ec6298483006a18e46cb83c5007a310c019804f18c20dc462c808d1752015c26986930b7a00ac61580531896103c5f1402b807a310c0198027187200ec629837118b200ac5fb8397183900ae01e8c430066009c61c803b18a6120c0178b6f009e)) (q (ReplayFast.packedGroup 6 0x115433c85db1122200c07888bc830b0ccc21f821d08aa19dc2f4882c82370cc408d4165801e159c21f84550cee1b1c01a88d10b3224e207ec55f15ad003e007816481a718ac07e8aaa80cb10f4181400f801e027c17f891880b7348c06986b8801f0594032800f013e0d5c1998195063a36140c2843f08ae19dc33c8d090d8e176c413889b0bd20f5c112805b03da24ba0cac357030a093c1f684590cee19e468486c70bb61aec413889b12f2343c49a8777032a39440f6853b075a06b20c2c333043a116433b85e9104d0196007835700ca059604f87da80cb027c21f859b07da115c33b86791a121b1c35d8165104e25e468789350eee0eb40328e0f0a7606b20b2c09f125903e60d08216813f027c227805d001d027e04f80f90f71027e00780f902ca027c0c28187888212ba0c2c7c504ea029c22084570cf227843ec409f82ca03e4198844108ae1a0c31986790d760fec3ec809f0fc5059600780f9088212bc0c387c482c71434562405b8b360f5402d81c305b104e60eb85b6826f0324066801881f303e409b8185026e03e422084550cf2176c71f82c703a504de0b1800f01f204dc09c859d02ca06647048d0b0435059607c8137087e115c33c86830bb618cc40a826904a504e661683410332342a09bc00f01f2058c09c8275014e11040ea8e090436115c33b86791a12176c579813702c9086e20a8c2483ab003c13a80b709f60f642bf8441044e093c1758c29181e07540e782770c261a6424a82271a121b1c1eb8d0f03820fac26d8df7184d07562208e2b074e107c20e843508ae19dc20a84048273003c2ce8c2d0682066411986771a121b1c57983d7026e04e46268bdf16e201a46f54163801e03e416d82d7056a06640ea81628413214415387fe83ab0ad40e941998332096c2ce41d38882115433c86830bb618cc0be8e3e8333307c14481cf049e089c10e819b063e09dc0fb8bf90c860a3c3094185887e058c76c82c708e9058e21f84550cf2176c0d88474800727bc14d84e509fa000c4cf89bf007a033413340f9801e058c07c843f027e115c33c85db11221fe209fc43f0666087422a86790bb6239440a8ae5106213ec14d40f9801e058c0c38441066606142f482e708aa19e433d85db0baa2394448888d114a166c1ea8d85113e0ad416580f910b204fc44c418788820ccc10e818681e339e451c8317054e110411986770cf2176c35d888702ce383c75180ab074203c429c84e71ba219641dd821b0b520cc43114163801e058c007833b049e0fb415383171472227421e839908ae37446a286790a56176c35d888702ce3a8c07883a30c4a187430985ef04f206646088d6d17d105462cd831d06da13ec1ed8249048a2bfc24f82a106a60822094cd8309da02c40a840b3912202c411d403185de106a007c00f1196003c1978d7d0a1224b2007c00f016600c40ea81290632367c0e9880882530fd409441d5801e02cc01883e303a9069e27c81a683ab116433c86bb0cee1b1c2cc8829127a367c6a683190749003e059803107fa10240948809066a06dc680800f081e2182094c4590cf21aec1488335089e06dc0bb812901a2116433c827b03aa357c18d819d06fd102605980310811103e29180db004910261fe84590cee1b1c2cc840910520cd422781b714ae34040e2852301b60094437440988b219dc3638599127a116433b86c70b3219e435d83ff066a113c0db8a5702ee04a41d280d1007a0c6c1bf8403833a29821ffc4590cee1b1c2cc882887fb0f8c0e9c8d508b219dc6848af312f201641988d7d07f612b433c86bb0bb61f2c08b874903a50fd622c86771a122bcc4bc8059066235f41fd84ad0cf21aec2ed87cb07fa045c0e9827a87c70cb435280bf08b219dc684854b1bb619e435d85db15ae35f425687dd127a045c3bc81d2874b360c691889284f71f4426088c483ab116433c85db11220fd42608882806302cc018859b191e313420a83db08b219e42ed86770d8e16640ea88910ffd075603a8c1e806302cc64784590cf2192c2ed86770d8e166c18e83ed087e09ec1e2843507aa0f6c2c883e307ea13941cc83a9074a00c41fe81d5066218f43528c6b1ba214bc04d80c1022e00120eac4c1100d06b622c86770ca21b1c21f81ad0662343c31e8c6b1ba2140c297811703a90ff62608744850b011c14240058c0e00121fcc32f0f6d0f8e4488888852b001c14a413b865e04ea1aac54106a901fe190807e87c30c7c75f43d380d20f8213ac32304e90be621f82f8874f0c8c27d859286bf0c241af4367864e0ca4407434986160d221a9c4710aad074e2ae88871d4602bc05584e709d6074a062c36901890cfe44888aa83230c9c0c842f79246360c44b425391ca205a072c32d06cd02ce059835301ca094c32788ea84a70c9c19f836507f225ba072c0b301ca0d4a0c8c26f08b903961f680e507c60ff41ff843d08ae19e435d85db0cee19443638399112233dc545888b0e3603c452483dd1dca06b46bc85030a5e186c1d340e587da094c072819106560fe44774191887a0642072c6dd0f9a1f4421e839914920f7422b85030a0a19dc33c865d0bb61aec2978cf71af2284407284eb07960752129c3d3064e042c12987eb087e139417b43ff91120a9c47743fd8f860a9c3e843f986160b1c6bf43d1864e0f42059c3530166) (q (ReplayFast.packedGroup 6 0x77c20e8e34809f000c647804e80ab02dc4cc404f809e015409982c9006e02347048056809f00dc046819b000613ec0fb8a0f085a087c05b804f0449015e49089c701d9000e0468037064615e402b80cb043a2b9419980028197015c0188036818b12fc06c826480af015409989eb00ae00dc062827480af015409980cb0592023401b8e0900ad03b61ef89408197015409989eb006e023427d8a0f018b029c57d892080af031402b80ed014e178406540ed811a00dc70484fb00aa04cc1238e4b082a312461883a31745032e15588e0818b20f4429832b07bd015e4aa836700ad02360468af7011a23f44698055191e20bc0f088e4811b248401b808d00aa04cc13a8d170469023649088fd00aa271c046828f06d5023621488c280af0f7c4b84055806e0c8c3f08251124200dc04680550fc2021c4f4823504e9015649080370fc2023404384fb064607ec4f48309018a015405a80b700ae020c1d38a7b077e3b0c36685af0a6e15da02ac24704920694177821f00aa05dc0b98425019609a41c040c5806e021c4f4829a810f13ec0fb8097059e021c172408d806e023413a80a71ab61784490408d811a029c6ad8127151e2482046c03709f60c8c12482ef0fc208940fd8edb107a2124046881e8063166c1a8803102a1020e76e828301a1015e02a841f083a05dc0ba82ed0196034402b80ec806f00dc451403b8b363b1a01bc03701060f544a0803701060f542cd8ec70fc207b42ec8313191e0c84417803b11a6361415a82cb08fa21c403e89288077342401d40839242020c09989eb06560312041c0830fc208ac4b6811104b623a2041c083124103de0aa80e7812e2b22059c0e70662113475d8597023a157414085ce8107020c14c4037914600dc07b8435027204f42cd831d1d1a3b3c742890f118613940598868827b04e44838037026608ac487413981ee00dc09c859b063a3a34742859b086a3b3c2728c8f061a20bc46988710432063c13682390c12183c12e893a8273020c01b411981923b8a08bc40d06f503de01b80f70b363a1408b88fc816709b410c83130165045e499894110e23a242a08101052103de07b88fc810704cc04140f7924200dc099822b12e20d6c58f4083924208ac4994037914600dc041403b8a9624ea01bc8fd061a24cc647882f0fc20c742cd824101ee22442ec85dd1a12188401b84351d9e163c279853700760a5c15f82df10e224ec226854b02e204e446940379122177433386210bb2342412088fd061a1e0c4a08aa716160a841aa8119022e0b7c20b803702e202f449d4083914623f449082c70fc20ae407b8083019e0cdc1dc8d51128a18bc55085d5022a04f2041c30d01050b1e490829993d62734062c6731265020e46984cd127500de07b8541153a031414c847d006e020a160c8e1107a0aae218895a84bb0cbc12e42a18a82040458f82919a820afa120c2c111f907b60f6889112e108c607a82308437111c225897283f7234c218893a810f09041108549010d02e605c8edc811b1f84115832309f602341f9843505220fcc21a88d312822c7c0f0c427127502361448d5b0fc208ac19184fb04360a4421a83a70512356c19184fb105e023416a81fb05ea0bbc10f80d7000e02440e281e110e1023629b82a1016e02d402a808d14f60efc7478ec285230a246ad882f05223b7476d82ef01b20922148c30514f60efc76186cb0bb6187c1488940811b1034046836f1b650a86124840305ea0bbc10f80d684371e0c10d88d2853720443f98271067a18ac3638599109d0a4608085411b923a5414c42378abe3a3c514422b91461f8411b8291045620bc12dc359044b159c53d802680bf148428d805f044a0d82115c0b111fa22442ec8d0915e625e402c85dd0cce177c32686c706520c1c3f086730c7a347c758827914f615c4115829f1282096c494429191460a246ad829085270aec1484237846e234a148c32b0ce508de451829311fa0c84058821904de0c241938291056a24ec2cc86cb0bb6182c11b82e08527228c15d829187660a3e31586c70b3224ea13cc6c70c4618f42ae8400820b087413c408f859e023c08283e082b702d401e81210116056a13dc03d01bd09e62368337019e047c091813f007a39fa13bc08b0031023e10e808e84d304140848018811f023c1d841838302060c311426786620fe212dc369079e0eaa129c665055509162218ed284230e64108423b9a020bbc0fb41dd83ba0eea027c44f009d08ce74483b70525088e15a88ec84370cac54780af015605f41f7862b1a121b1c05fca29017d07560ea8384817f2bcc4bc80e3017e08c20fdc3230b262bbc58341df88462c1a0eac42103a7130c6ae8264835b038c0ef419591b216644a7414f829e06520d0c66d0a422bba0ccc2230031065600780f11261061644888a6827302ec0b140838272020a0b2c55f07b903c617f80f0829f003c01a413f819e2af4236411b82562562078c165001e03c408d843f08aa19e42ed86770d8e033c19b891f1c7e2d146ab411b81e2059408d800f027e00d62b38034827f017421c800f08aa19e42ed8184823711b406783371a9a38440a78d5703f601cc28681ca81e3059400780f1123e046c41140f181e2116c33c85db1122046c3fc831b163604fa078c00f15ee03c20c2c891114103c621f824f030a) (ReplayFast.packedGroup 6 0x1fe327883080bf023402f808d00fe026e22084550cf2176c33b8d090512003c1a6813301e203dc19483091ba633d467b827f00b2038c016809b00a6039a07bc1a3115d03c622084550cf2176c33b8d090512003c1a6813307da225c19483091ba633d467b827f00b2038c016809b01cf04742e781cd030209e2046c08d01cb009c22c86790bb62244413408d81ce023203bc4550ab2374c63586770cf2016436385db1c9a08a4158827880530ca4189844108aa374c6be8c6b0cee19e402c85db0546049403b8028811b01fc046800f069a2472046c07f0662003c1a6813307f602341f6844108aa19e42ed83130d4a31ac02c82a3024901fe01380e501e22004013807e81e303c4072864f062e11040078ecb021e22b2015c329062e110422a8dd318d619e42ed86bb0546059c0b480b30b0a161c01480ff0136121c1e5802b0cb61a5c1cd839909e103c645280e581e2193c0078ecb01e20394013813881e30394013883081cb003c0728ecb0626110422a86790bb61aec2c384a5140d03960078ecb01ce03944ae40e78882115433c85db1c9a0c4c33b8d090512003c09983290ab2374c67a822900b21b1c758827881cb003c765844108aa19e42ed86770d8e3424099879506622bcc4bc8eb101cd0276220813c80ff201418b80fd021d017e01387f880bb14dc15740359a9200d40e54027801e009c023c46d0246047c06783370122025c0784027808e0c84007846d004e050c0a582cf066e3b6c091805d083a10fc067814f157a037c17a80a700fe0de46b1809d08ae19e42ed827f01ed011e007846d004e052c0a78a3a804f017420e80cf004e0c84072816302a2017c02384f30b210396007846d0246047c067833701ca057408480f081cb009c190800f08da0cdc0678145157a039406f4027801e10fc067814f004e39fc05384570cf2176c0f84027829e1674626800f029e167406783371db6159c013846d028a055c0b78141027d05be152829d0c1a037a0abcc2d0ae2318a0a8c58f0a42164a0a7c33719fe003a09cc7fb040a20e207ec43d0ffd03ee1988c6a806b13242034019842a085c0e08049006a085400c83cd075e070c56081b907860a12028c0fb00a229fa07dccbb04162e1a07cca6f03ce36f465d4035812603e2007c00f07da00d2078c1991571039617a860c810f0c4c0b3400f801e0392027c03b01fa01b201dc087009e0c6401d80fb059a10fc1a5894705da03c207dc08701c900ee01d80e5829e1f7a04fc8a1054e24c2043c04f010e027c166806d00ae03ec196803b01ca10340868157022a31aa072c0e5088224f418b810f126d03ee04f82cd063204e407d8cfe827300ec04f4087809e003c166806d010e0cb42208319007633fc1768139081a04340ab811502de179c2f586110da20e7a09cc441086225a4135896e82370cb435280c31279041e048827681f70bb4418843f01e3380c22a408780da015c1ff404f820e01b402b8151023603c407d808701ca013c4ba408781ca05dc043887f061204e20bbc0e508e622ea07dc32702ee21540c8880301f6062a0bbc327061211cc40180870fe209c40cb8d8081e303c43dd80e50fd1046e083806d02a2015c08d883a82a3041c0368057108e11040df8494827309c42ac4107820e054409c4175862e11043528c6b08aa351c059413980da04e4083413d8d4a31ac22a86790bb60c5c0ff82a3016504e619686a50186246a07dc31f061619e434181e501f5041e02b806d020e193c09c810b10a104e6007843f08aa19dc34186c70c6604f4043859905ba1fba083c057027201b2027c32d0882041c352834904de030c15a804f1175056e218894c82a301b4196835e827b0f442cc87fe82730d8c2848836820f11045c740f7830a252a036c06d117d03d61848329088211440148dd318d619e406080bd0bb6041c0b440e780b20492039c0971d6d013e18f804f08a900a619484410cee19e468485db19ea05c467b827f01fe03d4014406d81ee04e4166831900da015c4048441027a04340738cff05da0c9415482ad00e6069429b8283081a056c0ab8e15022a13942c0816e81cf0b34086831919fe01cc176840d01ce344a09ec441062e043c467413980da193c46340b380b206b40b3406d81ee01b401d88d480db015c40488c701ee110422a86830cf2176c33b86c71ba60ca46358059026635f40598309171e33dc13f862701c600b404d806c824b0c4c72680a9020f059c016823080db137403640f780ae053c1338053001e1f3a03bc3ad0489015e03b805701ee041c460867500e5041e54b88c681ef01dc0a787ca81db11ac58b407780ee10fc12688f681970a1c11e407780ae01dc54b83c6811b157c48f408385ee246203bc365029e003c07e87e880af015c45f8057021623da02bc05700ee003c0a781650f9d01de1958073024a020c0488109119a055421e82b505e501ce2b3838d004d015e02b80730ace009c2af810b127101ce03980831db6049408482ed05c603dc15a81b080af053c56b855f00ad01ce18f80831db602dc0d2817e80af003c08587e880a7116468c8676809f03ec33c40378122053408340339a46150c0808d3c804329ac4c181ef14a5000e01b83230af20234001815f009e08741b080cf066e00cc4df807704c227bc05b803d098a0704039802100a6)))) (q (q (ReplayFast.packedGroup 6 0x116433c85db02d2029c33b86510d8e08fc1f4802b00ae035c02680911345004e009836500b9017e21f805f08a219e435d8d23127901ce18d8335069631a4091811f028e09ea02fc013068619dc328835d06fa04ec478405791b628a44ac404d86ba05241cb403b859e01ca019c1a5052900a6220821a804f0a2401d4019820a015a002c027000a017c0998029003100be1da805a80531104017401980522294002c005009a0c7401984350052006457b841b0b360c942c88e85183e1a9404085150a3e317c62a825903d2215a026c027005200143ff843d049a2bdc3fa402f881602c2014c029000a00bc1688097009900be041845301060a9c01780191211020e01780050032020c043808d17f2063c435408d8b3624aa043c02f0052001400c818d0102061c4b14083921a020c433402f8066006401780290882115433c85db1c9a125c2908113183d020e2cd8af7183e09b40364081863a166c6ca404d8882115c33c85db010e393407780a702aa05b406f402f9b6a2f9433f81a9035637f4017804d000e117c30c4029804e020400c843f08aa19e42ed86bb112200a40464081800a00cc0138019063a166c21a8af706a23a142c7885b010202a2019c033113e08fc0418033813e11040198097000a0b4405680b90166115407d8679022a176c0f181548173027c0568133003223fc058c3310139027e0568027003220540138453106100ce0568027006602c404f80b3847e250a058c027015a00cc00c88ff062a110400c84550cf21aec74988f88067006440a831310621fb40c78c67006620aa056c005004e006418e8af70b363a146c980a90102061c6cc823f10f9020640480810fd902a647a81871029027e69184411aa901660368b1f11b900a6691884a800b027c02c843f00520f1400c83310152001439588a9111e0d0c1cc830f00a619dc33c86a507f6197468485db018202f42ae8af302ce03a40ee40a980b210fc4a78ed9067d0016189833108ae1a941fd8d7d0cee19e406080bd075a34240c185db1dca2bcc726852f07e203a40568004813f009c02c87fb106a22442ed8679068620da04dc15b11ad01de19884550cee34243638eb103790196471843112c1017e00c808d00be08241a186790bb61aec4488d231009017e032840b1095016602f813300b2020c1848329088201da02fc02700bd02363fb881b054e208202fc43f0032115c33c86830bb618cc6a887f71122206a014c029011a110400c84550cf2176c02f809b1159017e014808d0882115433c85db0032017a046c027003202a202fc09b013d00a602f802900b2020e00c888c805300a402cc3290882020a014c01911f2110409980590051017e013808d00bd02a640b823f1071027e58f888e81372244043895102022402046c23f087e211422a86830bc62244400408385760bca02fc019102901360268b7b06210166193805e804f020c02c8027005a027a041c43b00b20064041808d08162232046c43b1b0613b405886c10c9a0ea420588f6810710ec20588f480b3009c01680590106251c647891e8107009c0168059003224c447d8293114101660b2808300ae10ec02c808d01360934647893c8137323c46a408d861e049c44b88c71d6202c410c86cb05c2176c0b5828d051608da041c43b08da04542af8083191e24f422886770cd60fdc49540838abe10ec48d84510cee19ac1fb891680b3016448c402d881a00b202fc26f171d00b61de80b8805723741268956804f00ac013802d0cea24fc013802b005a017c4974047887e3b6c19282f2805b247444f88cf022224da015c0270032011c067843f11f2037c05384571a8e08ba013c027047e015a013c43f0056009c246802c80570d6421f80cf008e00ac0468083091a00642578894811b24c4041c45b0cf2176c66c80de80bf10ec44f8ed5191e250a016c675003223ea013c43f004e00b202ecc8f11d501666478934809f24b412688ca805b0edc21f801908a219e477288f7073223d2015c02b087e017400c8059087e1144027867911b200b4442405d803201641ac8953115e3b64744405980ae0d64482404f88a2093433c894f115600b62ed8e8880570064479843b1232246c1198896804f1144129867880330a240278027003203943fc401980be020c02e802b00320ca42208455171e19e413985db112221b200cc30906520f14144800f0266006401680d3030605d2016c289001e0f140998329088211546e98c6b0cf201642ed8cf704fe2244071802d0152040c2e487ab03ad00ae041805f0056026c046402b80ba020c02f824f0512003c09980190056229202ec08306120a24007805f078a04cc206829f00ba039c0598329088218c4555827310e5039e007840d0882039c08a85b519e90176144800f00be1034041830908820f1409985b519ea0454073805d001e017c14f88a481cf025c0ac4083801e3b2c02f808301ee068449182a7001e3b2c48c4019812e0b3c2bc83210cda2bbc2dd85130a3a13dc2b382ed02320062041c05f001e3b2c220829f08aa19e435d8082811b1104144800f078a04cc22a83090cee19e43418d090bb618cc67a808d1bca0b1442f405d80ba02361948441011a1252059c05d06521104069808d085d0176007810d0bb6178c31686c51bca284415a805c811b34240b881830165) (q (ReplayFast.packedGroup 6 0x7d407683e68023019c007800b1aba000c12780af0bfe0acc21081eb0a4a084c23584690022067400b802d089e034421b82fc802f0ce400b80ca802b002c18d8d9f059601e2007c00b01b60374007831b04860d42007c0731aba000c05780268017000c290800b01ba091c02c82071a5a1672005cd5d0a46270c10a8213033a00cc6ae80150106009c005801b068e037c05a802f001a003a005c083063603640388421001614846cf802e80170c6c124800b043e003400b40b3890a064a04ec09d009a02fc60c409d81ae026c04e80bf05e1028e66a8cdf01462e62056cb9b19ae028c671407f96e230ec0518c4480ef028462a406580ee0194218807e814b028c5c440958a36146407c8d4900a1022e6568caf01462e1a03cc02f0105013e6b782e31aad01261c3821d012900f601e8b6516d602845b3403d807a30cc0518c3e807b02ac0278c2e806b02f4026402980b2355a00ec2ef16760162002c053000a0b340008dfd0006022c018814702a6053401a803d003a00a407680491ac20292024c0ed1b620e24203401d8aaa038c00e822d041d00f60018049007a31d41f3403d9bfa000c2aa80e3190232740e88cb280530ef41f2841d01c1001616a815300060014141859d0ace006467840058122022c002831f040200f4124804d065613941118082800b00c403d80ad05aa01340028153188e01e434582650a2e0762002c09f0116024415a80bb01920f3400280570052126c1398086815b02b402640af8b3a006a056c2b5000602bc043802701e602c2027c395009d02ae1c9804e81470e4402740a1871e013a03dc4d1009d008e1ba8022805f015c05c802f01650046050839d0146037a004c0090022026200bc01700220352028c04f00f635b4028407d8bc201d2022c07d009d00de01b80450155027e1ab805280df2e4c0274037806e0b0c15e809a806f01d415c80808067000c2ce400180023b2c54b8cff064a009c03680b10a12030c74d4001863600046d380830043027c0134001815a0c6c01b821d03b600dc16880ad068e01bc28d8001043a0c6c74589c50042117c1808033035d01be01b838b015900de1688037016e01bc06e8b4111620094018406f806e029c04180ad00060b44291806f01ca2fc401840e59436014a037c053081a038c0374037815a0c6c01b8521049100de0418003006e054c06f80bb00a619d4206805701c60cc42268e0f13b61ae201bc21f05ea0b4405680530cea286c00285210a46091c5898036800b041c1e08004806f037c01b80d507060aca056c31b1d1a009c1a882cd000602bc04fc0b3031201b204ac05904c1020e00180ae80e7074c1c4400581160012037c9f91c1d01260768dbe808b027c15b8082808302fc02f832d0159008e1b98344804300840b0815f026e03340118095008204b40468a0b130604d451a402181ca0b4417d833301d2098c4e2806f1a92097c25f8049012a269c02280e7004201ca074c33305d22992073c73902a604ba072c33305d20d2a061c0570186009a01bcb93004a01ca002c147006d000e002800281c7001448a40d7800a356a069c00513d5033e00282c88183001454240bf800a273205ec00513d102e600287828167001447e40b1800a24ca057c005129102b6002883c815700143f240a9800a257a04fc0050fad0276002891281370014483408d800a1f82043c0051145020e00287c081030014434407f800a219203bc0050fe501d6002887480e7001443c406d800a24ea032c0051101017e00288e080bb0014488405b89f235c202cc2e31c25015e002882e80a70014112404f800a24a2026c0051241011e0028b0e80630014438402b800a0b02013c00511a500660028a7a802700144ad400f9ac62d6c0388172800b003c0028013003204140138af7104a2cd449540278026009c495864f122d009e0098005003209d4053843f0496245a00cc013000a0064018802b1d3a014c0138047103201b4218890a808f3a740298825008e1dcc02d404791ce10c44b3402b800a0064009807301762324492813b124d006600980191a7e00ac04d806500a6009c1f4806d0256242a015c8331082042c4064019802600ac21f800500320c3c15d83b9008e06ec692402b887e235c126894c80270014009821d020a10fc015831b15ee0ccc22886770cf22c6c2f4883080570014009843f08a219e42ed864b00560014082843f08a2013433b86c71a12093c099804f07ae0cc475d8d5d013a248c3c4894701ea250c20682f8809f10fc2288679000a01fc41f89f5102d00ae27d8275014e08bc13f88f312362bbc48e82111231004e009806d000a0064015813306ca0cbc414809d127900ae00280310026001400c843f08aa19dc363806d06ca0cbc5148027103a240c03a8b8e8027004c015843f08aa19e435d8d231062046c46a402b8026001427d8031005610fc22a86770d061b1c3198d51032900ae002843f061e115c33c85db02d2029c05780ab048e35b4187843f08ae19e42ed816701de1a0c31986770d8e34240998d510056093441b8791017d00ae21f880b00b2045c03b4013800a00ac647867500e602ec02f8013125900ae0158459009b19e434186bb0c66348c6a88922805700ac21f804e8057001427d8323061e116433c85db02d2029c12482f505de087c76d843f061e) (ReplayFast.packedGroup 5 0x4e04f817a8023000401880c1008a01ec6138c4707a62daa004c31b1d5606d474089b305de07d401e40038026005c06d80dd0006004400481b500b2145400a4009802e036c00980088023000c18d801701ba036c009800b003a0d3c004c51b003e009a001c01701b6004c00580030012004400280470b3a009c65583c9178d004600b800b001200dc06d801305a6303c5fe8bb504aa009a004c01701b6002c00880190012006c01c82ef02f205cc227813080370064008801701ba069c06d801300160ddc6e1809902e601ac02c85150a3e14840068c448033005c0058003000a00d44f940118026004402b4017802e003c00c808d00360114058806d07322d84197825704aa195200dc017001e02340228b830a4601ec5bf40198026009a007c001000616740074017801600c2009c00b002e004c018401781b603740244013804a147c28c8d3b04ca036402c400f8002002c009803100da002c01a80b10732003c316817d0099003e0058095010602c432586bb1d4613942928e97002e0b540318d5d001d005e005898f1c4a031426c40138002000c0058031012a009c0098d5d01f217fc057401380a2147c28c80131ada391c12340138116028c1388012801f00d40074011804e10c4036400b8016146c28a8011063608ec6cf80788023002c28a801101a6023428c851b0a02005c00180a9039e089c60f8c551cf209f404d8613033635ac0598bf8802f10ac184856d03fa029c507805c80230044041803b0032005c01040198016146c029840d189900466ae80970016146428d851500a60044206806f1ada091c05b80b51bc204841b884068023000c2628d5d012e008c00b84710a1e1184110855103ee004200bc09f011e0274041400d802e02846088c35001a2eda00bcc5117763054006c2591361002e00b800d0016089c00c8017001a000c2ce800b056a01fc0448d6d1bc203ac10b4019800616740e789f3183e317c6228b7101561c741018c548027004c284805e802f0034001859d0016025c06e809301a6016c1bb8c3b0b3a27cc622820d00ed004607180ac801f33140528cc2801b0004005800f059600440138079001a06dc00c8567082632d467682591795003618d8d9f0a46148400080db01b2031c1238d6d033a01bc00684128023027c03c400f801e0d442908523141e03740cf400f9a5a0cd403c400b9aba002c0078011042a17fc13280158036009a008c015056a003c6ae8011063e270c0cd851f0bfe12f47208247131610b455080a700822a3c0154011802a0b5c00b8011004d005e0418d5d0006087404f8d3b04ca075406480cd013a0b8c159804b081a))) (q (ReplayFast.packedGroup 3 0x146425f89c4801300040468007043a000c6ae81b3001607d401e84cf0a3e349c0218cfd014e063404180cf110e01f42ef80450c0a07e2003c0030016002403485ed0d56036c0038d5d002600fc030800d17de021403240138016000c00380090392117c03485ed0d56036c6ae800501220ddc00680651846304c0f98c3e8013002c0018001000e002472a80df014e003c046802b00ca0b0c2f040098016001c0048d6d001e02340328011808a2d745b581e916c100260018d5d0079001e0018d5d0016027c74081c5038e26cc003845f06ee00f2000c0030016004c03c8001011a000c6ae800b0012148429180550021) (q (ReplayFast.packedGroup 2 0x346b68e1f00223894014851b008e004c664401181ba000c00380db001a387c004800b0a420042009ccc301423312008c005006230b460f81f318a9002600380030012036c06e8061001b354c0274009800202340018d5d0016002418f800d007a35b4008807508560202006c00b00120b8c003821d0006) (ReplayFast.packedGroup 1 0x2c4000808300da04a404340018002003c00440018012001c00080031aba002c06d80dd000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20955 : (runProg 6 (evenMask 217) (s20955,get4 s20955 0) p20955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h27 h44 h46 h60 h63 h64 h72 h78 h80 h88 h91 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u72 Z2072 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2076 72) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s20955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5215,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,Z6156,Z1023,Z1023⟩,⟨Z2235,(R (R Z7414 u16 16) u80 80),Z2235,Z2235⟩,Z3505⟩,⟨⟨(R Z163 u8 8),(R (R Z5392 u103 103) u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1278 u27 27),(R Z6354 u88 88),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u49 Z2524 49),(R Z7549 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3763⟩,⟨⟨(R u14 Z478 14),(R Z5599 u102 102),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1499 93),Z6556,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2787,Z4246⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5964,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,Z6815,Z1789,Z1789⟩,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z4492 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5245,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),Z6200,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2316 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3566⟩,⟨⟨(R u65 Z227 65),(R (R Z5448 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,Z6414,Z1348,Z1348⟩,⟨(R u113 Z2558 113),Z7620,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3818⟩,⟨⟨Z542,(R (R (R Z5658 u27 27) u91 91) u112 112),Z542,Z542⟩,⟨(R u93 Z1533 93),Z6596,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u120 (R u104 Z2880 104) 120),Z4318⟩,⟨⟨Z923,Z6008,Z923,Z923⟩,⟨Z1934,(R (R Z6937 u16 16) u80 80),Z1934,Z1934⟩,Z3318,(R (R Z4572 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5269 u100 100) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,Z6254,Z1140,Z1140⟩,⟨(R u45 Z2386 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3644⟩,⟨⟨Z318,Z5510,Z318,Z318⟩,⟨(R u60 Z1429 60),(R Z6458 u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2612 113),(R (R Z7686 u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3877⟩,⟨⟨Z593,(R (R (R Z5688 u27 27) u91 91) u112 112),Z593,Z593⟩,⟨(R (R Z1630 u16 16) u64 64),Z6674,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u60 Z2962 60),Z4362⟩,⟨⟨Z968,Z6048,Z968,Z968⟩,⟨(R u109 Z2122 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3375,(R Z4947 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5328 u27 27) u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1195 u88 88),(R (R Z6310 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u113 Z2507 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3704⟩,⟨⟨Z406,(R Z5537 u112 112),Z406,Z406⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6512,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2713 113),Z7794,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4072⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z3011 63),(R Z4436 u102 102)⟩,⟨⟨Z998,Z6094,Z998,Z998⟩,⟨Z2183,(R Z7291 u64 64),Z2183,Z2183⟩,Z3456,(R (R (R Z4997 u27 27) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5223 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1030,Z6172,Z1030,Z1030⟩,⟨Z2240,(R (R Z7420 u16 16) u80 80),Z2240,Z2240⟩,Z3527⟩,⟨⟨(R Z167 u8 8),(R Z5423 u103 103),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1307,Z6366,Z1307,Z1307⟩,⟨(R u49 Z2528 49),Z7564,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3771⟩,⟨⟨Z499,(R (R Z5608 u100 100) u102 102),Z499,Z499⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6568 u64 64),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u63 Z2807 63),(R (R Z4266 u27 27) u91 91)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5976,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6838 u64 64),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R Z3183 u46 46) u61 61),(R (R Z4505 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5250 u27 27) u91 91) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1098,Z6214,Z1098,Z1098⟩,⟨(R u109 Z2321 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3613⟩,⟨⟨(R u14 Z255 14),(R Z5455 u102 102),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1354,Z6428,Z1354,Z1354⟩,⟨(R u49 Z2578 49),(R Z7637 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3825⟩,⟨⟨Z551,(R (R (R (R Z5667 u27 27) u91 91) u100 100) u112 112),Z551,Z551⟩,⟨(R u29 Z1556 29),(R Z6636 u44 44),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2895 49),(R (R Z4324 u27 27) u91 91)⟩,⟨⟨Z930,Z6016,Z930,Z930⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z6944 u16 16) u80 80),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,Z3323,(R (R Z4604 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5280 u102 102) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1145 u88 88),Z6270,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3656⟩,⟨⟨(R u72 Z329 72),(R (R (R Z5522 u27 27) u91 91) u100 100),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u60 Z1433 60),(R Z6474 u88 88),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u113 Z2616 113),(R Z7722 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3881⟩,⟨⟨Z600,(R (R (R Z5700 u27 27) u91 91) u112 112),Z600,Z600⟩,⟨Z1645,(R Z6688 u64 64),Z1645,Z1645⟩,Z2979,(R (R Z4373 u27 27) u91 91)⟩,⟨⟨Z985,Z6060,Z985,Z985⟩,⟨Z2145,(R Z7152 u44 44),Z2145,Z2145⟩,Z3412,(R Z4958 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5347 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z6324 u16 16) u44 44) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u113 Z2511 113),Z7490,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3715⟩,⟨⟨(R u1 Z421 1),(R (R Z5554 u102 102) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1487 93),Z6524,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2743,(R (R Z7822 u44 44) u64 64),Z2743,Z2743⟩,(R Z4086 u102 102)⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R Z5789 u102 102) u103 103),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1723,(R (R (R Z6786 u16 16) u44 44) u80 80),Z1723,Z1723⟩,(R (R Z3049 u91 91) u124 124),(R Z4452 u112 112)⟩,⟨⟨Z1002,Z6114,Z1002,Z1002⟩,⟨Z2187,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2187,Z2187⟩,Z3464,(R Z5030 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5230 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1037 u88 88),Z6182,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3545⟩,⟨⟨(R u72 Z178 72),(R Z5434 u102 102),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1322,Z6384,Z1322,Z1322⟩,⟨(R u49 Z2532 49),(R Z7575 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3794⟩,⟨⟨(R Z507 u78 78),(R (R Z5627 u103 103) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1507 29),Z6580,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u120 Z2867 120),(R Z4280 u102 102)⟩,⟨⟨Z904,(R Z5984 u88 88),Z904,Z904⟩,⟨Z1822,(R Z6855 u64 64),Z1822,Z1822⟩,Z3208,(R Z4521 u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5256 u27 27) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,Z6228,Z1108,Z1108⟩,⟨(R u109 Z2326 109),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3618⟩,⟨⟨(R u14 Z267 14),Z5462,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1358,Z6436,Z1358,Z1358⟩,⟨(R u49 Z2588 49),(R (R Z7667 u44 44) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3860⟩,⟨⟨(R Z562 u91 91),(R (R (R Z5674 u27 27) u91 91) u102 102),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6654,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2921 113),(R Z4333 u102 102)⟩,⟨⟨Z934,Z6030,Z934,Z934⟩,⟨(R Z1998 u40 40),(R (R Z7069 u16 16) u80 80),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3335,Z4666⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5290 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1149,Z6284,Z1149,Z1149⟩,⟨(R (R (R (R Z2456 u40 40) u44 44) u46 46) u64 64),(R (R Z7475 u16 16) u80 80),(R (R (R (R Z2456 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2456 u40 40) u44 44) u46 46) u64 64)⟩,Z3680⟩,⟨⟨Z340,(R (R Z5526 u27 27) u91 91),Z340,Z340⟩,⟨Z1456,(R Z6484 u88 88),Z1456,Z1456⟩,⟨(R u60 Z2648 60),(R (R Z7753 u44 44) u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3885⟩,⟨⟨Z607,(R Z5718 u102 102),Z607,Z607⟩,⟨(R (R Z1657 u80 80) u88 88),Z6704,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R Z2993 u124 124),(R Z4402 u112 112)⟩,⟨⟨Z990,(R Z6076 u44 44),Z990,Z990⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z7189 u16 16) u80 80),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3427,Z4977⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5358 u27 27) u91 91) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1206,(R (R Z6332 u16 16) u80 80),Z1206,Z1206⟩,⟨(R u113 Z2515 113),Z7498,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3738⟩,⟨⟨(R u14 Z460 14),Z5575,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u93 Z1491 93),Z6536,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2757 u56 56),(R (R Z7832 u44 44) u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4190⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5797 u102 102) u112 112),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1737,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1737,Z1737⟩,(R u60 Z3056 60),(R (R Z4472 u27 27) u91 91)⟩,⟨⟨Z1006,(R Z6124 u88 88),Z1006,Z1006⟩,⟨Z2205,(R (R Z7405 u16 16) u80 80),Z2205,Z2205⟩,Z3489,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5237 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),Z6192,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2306 45),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3551⟩,⟨⟨(R Z191 u100 100),(R (R (R Z5444 u27 27) u91 91) u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1333,(R Z6404 u88 88),Z1333,Z1333⟩,⟨(R u113 Z2554 113),(R Z7612 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3811⟩,⟨⟨Z517,(R (R (R Z5654 u27 27) u91 91) u102 102),Z517,Z517⟩,⟨(R u93 Z1527 93),Z6588,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u120 (R u104 Z2872 104) 120),Z4308⟩,⟨⟨Z908,Z5994,Z908,Z908⟩,⟨(R u45 Z1873 45),(R Z6880 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4556 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5261,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1117,Z6238,Z1117,Z1117⟩,⟨Z2382,(R (R Z7451 u16 16) u80 80),Z2382,Z2382⟩,Z3633⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z5475 u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1425,(R Z6450 u88 88),Z1425,Z1425⟩,⟨(R u113 Z2602 113),(R Z7675 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3873⟩,⟨⟨Z573,(R (R (R Z5681 u27 27) u91 91) u103 103),Z573,Z573⟩,⟨(R (R Z1604 u91 91) u127 127),Z6664,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u60 Z2947 60),(R Z4340 u103 103)⟩,⟨⟨(R Z958 u27 27),Z6040,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R u45 Z2096 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3352,(R (R Z4925 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5315 u27 27) u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1158,(R (R Z6300 u16 16) u80 80),Z1158,Z1158⟩,⟨(R (R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46) u64 64),(R (R Z7481 u16 16) u80 80),(R (R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46) u64 64),(R (R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46) u64 64)⟩,Z3697⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z5533 u102 102),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R (R Z1463 u91 91) u124 124),Z6496,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z7776 u44 44),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z4062⟩,⟨⟨Z615,(R Z5726 u103 103),Z615,Z615⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6766,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2998 u124 124),(R (R Z4424 u27 27) u91 91)⟩,⟨⟨Z994,Z6084,Z994,Z994⟩,⟨Z2176,(R (R Z7198 u16 16) u80 80),Z2176,Z2176⟩,Z3451,(R (R Z4991 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,(R (R Z5377 u100 100) u112 112),Z141,Z141⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z6344 u16 16) u80 80),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u113 Z2519 113),(R Z7509 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3759⟩,⟨⟨(R u14 Z472 14),(R (R Z5591 u27 27) u91 91),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u93 Z1495 93),Z6548,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u120 Z2773 120),(R (R Z4208 u27 27) u91 91)⟩,⟨⟨(R Z774 u80 80),Z5954,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1762 u100 100),Z6808,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u109 (R u93 Z3141 93) 109),(R (R (R Z4481 u27 27) u91 91) u103 103)⟩,⟨⟨Z1013,Z6146,Z1013,Z1013⟩,⟨Z2221,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2221,Z2221⟩,Z3498,(R (R Z5210 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5216,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1024,Z6164,Z1024,Z1024⟩,⟨Z2237,(R (R Z7417 u16 16) u80 80),Z2237,Z2237⟩,Z3506⟩,⟨⟨(R Z164 u8 8),Z5418,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1286 93),(R Z6356 u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u49 Z2525 49),(R (R Z7551 u44 44) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3764⟩,⟨⟨Z483,(R Z5600 u103 103),Z483,Z483⟩,⟨Z1500,Z6560,Z1500,Z1500⟩,(R u63 Z2801 63),Z4254⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5970 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1811,(R Z6817 u64 64),Z1811,Z1811⟩,(R (R Z3180 u61 61) u64 64),(R (R (R Z4493 u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨Z35,(R (R Z5247 u27 27) u91 91),Z35,Z35⟩,⟨(R u93 Z1082 93),(R Z6208 u44 44),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2317 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3589⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5449 u27 27) u91 91) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1349,Z6416,Z1349,Z1349⟩,⟨Z2575,(R Z7622 u64 64),Z2575,Z2575⟩,Z3820⟩,⟨⟨Z543,(R (R Z5661 u27 27) u91 91),Z543,Z543⟩,⟨(R u93 Z1535 93),(R Z6600 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u120 (R u104 Z2883 104) 120),Z4319⟩,⟨⟨Z924,Z6010,Z924,Z924⟩,⟨Z1943,(R (R (R Z6939 u16 16) u44 44) u80 80),Z1943,Z1943⟩,Z3319,(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5277 u102 102) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u88 88),Z6256,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2393 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3645⟩,⟨⟨Z320,(R Z5516 u112 112),Z320,Z320⟩,⟨Z1430,(R (R Z6468 u44 44) u88 88),Z1430,Z1430⟩,⟨(R u113 Z2613 113),(R Z7696 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3878⟩,⟨⟨Z594,(R (R Z5691 u27 27) u91 91),Z594,Z594⟩,⟨(R (R Z1631 u16 16) u64 64),Z6676,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,Z2965,Z4364⟩,⟨⟨Z969,Z6050,Z969,Z969⟩,⟨(R u109 Z2128 109),(R Z7106 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3378,Z4952⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5330 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1196 u88 88),(R (R Z6312 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u113 Z2508 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3706⟩,⟨⟨(R u1 Z408 1),(R (R Z5542 u100 100) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1484 93),Z6516,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2731,(R Z7795 u64 64),Z2731,Z2731⟩,(R (R Z4074 u27 27) u91 91)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5759 u100 100) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6782 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z3046 u124 124) u127 127),Z4442⟩,⟨⟨Z999,(R Z6098 u64 64),Z999,Z999⟩,⟨Z2184,(R (R Z7305 u16 16) u80 80),Z2184,Z2184⟩,Z3458,(R (R Z5000 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5224,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,(R (R Z6174 u16 16) u80 80),Z1031,Z1031⟩,⟨Z2241,(R (R Z7421 u16 16) u80 80),Z2241,Z2241⟩,Z3528⟩,⟨⟨(R u72 Z172 72),Z5429,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1310,Z6368,Z1310,Z1310⟩,⟨(R u49 Z2529 49),(R Z7565 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3773⟩,⟨⟨Z500,(R (R Z5609 u100 100) u103 103),Z500,Z500⟩,⟨(R u29 Z1504 29),(R Z6574 u44 44),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R Z2810 u56 56),(R (R Z4268 u27 27) u91 91)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5978,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1815 u100 100),(R Z6841 u44 44),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3195,(R (R Z4506 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5251 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1099,Z6216,Z1099,Z1099⟩,⟨(R u109 Z2323 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3614⟩,⟨⟨(R u14 Z256 14),(R Z5456 u103 103),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1355,Z6430,Z1355,Z1355⟩,⟨(R u49 Z2579 49),(R (R Z7642 u64 64) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3830⟩,⟨⟨Z556,(R (R (R Z5670 u27 27) u91 91) u100 100),Z556,Z556⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6640 u44 44),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2901 49),Z4325⟩,⟨⟨Z931,Z6020,Z931,Z931⟩,⟨(R Z1949 u46 46),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3325,(R Z4613 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5283 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,Z6272,Z1146,Z1146⟩,⟨(R u45 Z2397 45),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3672⟩,⟨⟨(R u72 Z331 72),(R (R (R Z5523 u27 27) u91 91) u102 102),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1450,(R Z6476 u88 88),Z1450,Z1450⟩,⟨(R u113 Z2617 113),(R Z7734 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3882⟩,⟨⟨Z601,(R (R Z5708 u100 100) u102 102),Z601,Z601⟩,⟨(R (R Z1653 u80 80) u88 88),Z6692,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2989,(R (R Z4374 u27 27) u91 91)⟩,⟨⟨(R Z986 u91 91),Z6062,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2146,(R Z7156 u44 44),Z2146,Z2146⟩,Z3413,(R (R Z4967 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5353 u27 27) u91 91) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,(R (R Z6326 u16 16) u80 80),Z1200,Z1200⟩,⟨(R u113 Z2512 113),(R Z7494 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3716⟩,⟨⟨(R u65 Z434 65),(R Z5557 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),Z6528,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2751,(R (R Z7826 u44 44) u64 64),Z2751,Z2751⟩,(R Z4088 u102 102)⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R Z5790 u102 102) u103 103),(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1725,(R (R Z6787 u16 16) u80 80),Z1725,Z1725⟩,(R (R (R Z3050 u91 91) u124 124) u127 127),Z4462⟩,⟨⟨Z1003,Z6118,Z1003,Z1003⟩,⟨Z2188,(R (R Z7400 u16 16) u80 80),Z2188,Z2188⟩,Z3465,(R Z5034 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5233,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1038 u88 88),Z6184,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z7425 u16 16) u80 80) u88 88),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3546⟩,⟨⟨(R u72 Z179 72),(R Z5435 u103 103),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1323,Z6386,Z1323,Z1323⟩,⟨(R u113 Z2550 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3799⟩,⟨⟨Z509,(R Z5633 u112 112),Z509,Z509⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6582,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u120 Z2868 120),(R Z4293 u112 112)⟩,⟨⟨Z905,Z5988,Z905,Z905⟩,⟨Z1828,(R Z6863 u44 44),Z1828,Z1828⟩,Z3209,Z4532⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5258 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1111,(R Z6232 u64 64),Z1111,Z1111⟩,⟨(R u109 Z2328 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3619⟩,⟨⟨(R Z270 u8 8),(R (R Z5464 u100 100) u102 102),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1359,Z6440,Z1359,Z1359⟩,⟨(R u49 Z2589 49),(R (R Z7670 u44 44) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3861⟩,⟨⟨Z565,(R (R (R (R Z5675 u27 27) u91 91) u102 102) u112 112),Z565,Z565⟩,⟨(R u93 Z1581 93),Z6656,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2933 113),(R Z4334 u102 102)⟩,⟨⟨Z936,Z6034,Z936,Z936⟩,⟨(R Z1999 u40 40),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z3337,Z4668⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5293 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1152,(R (R Z6294 u16 16) u80 80),Z1152,Z1152⟩,⟨(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46),(R (R Z7477 u16 16) u80 80),(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46),(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46)⟩,Z3682⟩,⟨⟨Z343,(R (R (R Z5527 u27 27) u91 91) u112 112),Z343,Z343⟩,⟨(R Z1460 u91 91),(R Z6488 u88 88),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R Z2651 u56 56),(R Z7758 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3886⟩,⟨⟨Z611,(R Z5719 u102 102),Z611,Z611⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6708 u64 64),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R Z2994 u124 124),Z4414⟩,⟨⟨Z991,Z6078,Z991,Z991⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3433,(R (R Z4979 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5361 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1212,(R (R Z6334 u16 16) u80 80),Z1212,Z1212⟩,⟨(R u113 Z2516 113),(R Z7500 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3741⟩,⟨⟨(R u14 Z465 14),(R (R Z5587 u27 27) u91 91),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1492 93),(R Z6542 u44 44),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u120 Z2762 120),Z7849,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z4194⟩,⟨⟨(R Z771 u80 80),(R (R Z5823 u103 103) u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6799 u44 44),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R u60 Z3061 60),(R (R (R Z4473 u27 27) u91 91) u100 100)⟩,⟨⟨Z1007,Z6130,Z1007,Z1007⟩,⟨Z2206,(R (R Z7406 u16 16) u80 80),Z2206,Z2206⟩,Z3491,(R Z5203 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5238 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1065,Z6194,Z1065,Z1065⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R Z7431 u16 16) u80 80) u88 88),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,Z3555⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5445 u27 27) u91 91) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1335,Z6408,Z1335,Z1335⟩,⟨(R u113 Z2555 113),(R Z7614 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3813⟩,⟨⟨Z519,(R (R (R Z5655 u27 27) u91 91) u103 103),Z519,Z519⟩,⟨(R u93 Z1528 93),Z6590,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u120 (R u104 Z2874 104) 120),Z4313⟩,⟨⟨Z920,Z5996,Z920,Z920⟩,⟨(R u45 Z1885 45),(R Z6882 u64 64),(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u120 Z3305 120),(R (R Z4560 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5262,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1119,(R Z6246 u88 88),Z1119,Z1119⟩,⟨(R u45 Z2383 45),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3635⟩,⟨⟨Z300,(R Z5482 u103 103),Z300,Z300⟩,⟨(R u60 Z1426 60),(R Z6452 u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2603 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3874⟩,⟨⟨Z579,(R (R (R (R Z5682 u27 27) u91 91) u103 103) u112 112),Z579,Z579⟩,⟨Z1606,Z6666,Z1606,Z1606⟩,(R u60 Z2957 60),Z4342⟩,⟨⟨Z959,(R (R Z6042 u16 16) u80 80),Z959,Z959⟩,⟨Z2107,(R (R Z7076 u16 16) u80 80),Z2107,Z2107⟩,Z3353,Z4931⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5317 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1167,Z1167⟩,⟨(R u49 Z2498 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3699⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z5534 u103 103),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R (R Z1464 u91 91) u124 124),Z6500,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u49 Z2682 49),(R (R Z7781 u44 44) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4064⟩,⟨⟨(R Z616 u80 80),(R (R Z5727 u103 103) u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6770,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2999,Z4428⟩,⟨⟨Z995,Z6086,Z995,Z995⟩,⟨Z2177,(R (R Z7199 u16 16) u80 80),Z2177,Z2177⟩,Z3452,(R (R (R Z4993 u27 27) u91 91) u102 102)⟩⟩,⟨⟨⟨Z149,(R Z5380 u100 100),Z149,Z149⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u113 Z2521 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3760⟩,⟨⟨Z475,(R (R Z5592 u27 27) u91 91),Z475,Z475⟩,⟨(R u93 Z1496 93),Z6550,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u120 Z2775 120),Z4210⟩,⟨⟨Z776,Z5956,Z776,Z776⟩,⟨Z1765,Z6809,Z1765,Z1765⟩,(R u109 (R u93 Z3150 93) 109),(R (R (R Z4482 u27 27) u91 91) u103 103)⟩,⟨⟨Z1017,Z6148,Z1017,Z1017⟩,⟨Z2223,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2223,Z2223⟩,Z3500,Z5211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5220,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R Z6166 u64 64),Z1025,Z1025⟩,⟨Z2238,(R (R Z7418 u16 16) u80 80),Z2238,Z2238⟩,Z3512⟩,⟨⟨Z165,Z5420,Z165,Z165⟩,⟨(R u93 Z1287 93),Z6358,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u49 Z2526 49),Z7554,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3765⟩,⟨⟨Z488,Z5602,Z488,Z488⟩,⟨(R u29 Z1501 29),Z6564,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u63 Z2804 63),Z4256⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5972 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6826 u88 88),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z4495 u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5248 u27 27) u91 91) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z6210,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3591⟩,⟨⟨Z244,(R (R Z5452 u27 27) u91 91),Z244,Z244⟩,⟨Z1351,(R Z6424 u44 44),Z1351,Z1351⟩,⟨(R u49 Z2576 49),(R Z7629 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3821⟩,⟨⟨Z545,(R (R (R (R Z5663 u27 27) u91 91) u100 100) u102 102),Z545,Z545⟩,⟨Z1553,(R Z6630 u44 44),Z1553,Z1553⟩,(R u120 (R Z2888 u88 88) 120),Z4320⟩,⟨⟨Z926,Z6012,Z926,Z926⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z6940 u16 16) u80 80),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,Z3320,(R Z4596 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5278 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1143 u88 88),Z6258,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3649⟩,⟨⟨(R Z323 u8 8),Z5519,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u60 Z1431 60),(R Z6470 u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u113 Z2614 113),(R Z7704 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3879⟩,⟨⟨Z595,(R (R (R Z5693 u27 27) u91 91) u112 112),Z595,Z595⟩,⟨(R (R Z1632 u16 16) u64 64),Z6678,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z2971,Z4369⟩,⟨⟨(R Z983 u91 91),(R Z6054 u88 88),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z2136,(R (R Z7117 u64 64) u88 88),Z2136,Z2136⟩,Z3384,(R (R Z4954 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5335 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1197 u88 88),(R (R Z6314 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u113 Z2509 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3708⟩,⟨⟨(R u1 Z415 1),(R Z5545 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1485 93),Z6518,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2734,(R Z7818 u44 44),Z2734,Z2734⟩,Z4080⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R Z5762 u100 100) u103 103),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6783 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R (R Z3047 u91 91) u124 124) u127 127),Z4444⟩,⟨⟨Z1000,Z6108,Z1000,Z1000⟩,⟨Z2185,Z7323,Z2185,Z2185⟩,Z3460,(R Z5007 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5225 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1035,(R (R Z6176 u16 16) u80 80),Z1035,Z1035⟩,⟨Z2272,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2272,Z2272⟩,Z3531⟩,⟨⟨(R u72 Z173 72),(R (R Z5431 u27 27) u91 91),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1317,Z6378,Z1317,Z1317⟩,⟨(R u49 Z2530 49),(R Z7567 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3774⟩,⟨⟨Z501,(R Z5615 u100 100),Z501,Z501⟩,⟨(R u29 Z1505 29),(R Z6576 u44 44),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u120 Z2820 120),(R Z4276 u100 100)⟩,⟨⟨Z883,Z5980,Z883,Z883⟩,⟨(R Z1817 u103 103),(R Z6847 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3206,(R (R Z4508 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5252 u27 27) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1102,Z6220,Z1102,Z1102⟩,⟨(R u109 Z2324 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3615⟩,⟨⟨(R u14 Z264 14),Z5457,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1356,Z6432,Z1356,Z1356⟩,⟨(R u49 Z2586 49),(R (R Z7651 u64 64) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3847⟩,⟨⟨(R Z559 u91 91),(R (R (R (R Z5672 u27 27) u91 91) u102 102) u103 103),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1567 29),(R Z6644 u44 44),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2902 49),Z4328⟩,⟨⟨Z932,Z6024,Z932,Z932⟩,⟨Z1993,Z6956,Z1993,Z1993⟩,Z3327,(R Z4616 u102 102)⟩⟩,⟨⟨⟨Z87,(R Z5286 u103 103),Z87,Z87⟩,⟨(R Z1147 u88 88),Z6276,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3675⟩,⟨⟨(R u72 Z332 72),(R (R (R Z5524 u27 27) u91 91) u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1451,(R Z6478 u88 88),Z1451,Z1451⟩,⟨Z2626,(R Z7740 u64 64),Z2626,Z2626⟩,Z3883⟩,⟨⟨Z605,(R (R Z5709 u100 100) u103 103),Z605,Z605⟩,⟨(R Z1655 u80 80),Z6696,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2990,(R Z4384 u100 100)⟩,⟨⟨(R Z988 u91 91),Z6066,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2156,(R Z7169 u64 64),Z2156,Z2156⟩,Z3417,(R Z4971 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5354 u27 27) u91 91) u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1202,(R (R Z6328 u16 16) u80 80),Z1202,Z1202⟩,⟨(R u113 Z2513 113),Z7495,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3733⟩,⟨⟨Z455,(R Z5560 u103 103),Z455,Z455⟩,⟨(R u93 Z1489 93),(R Z6532 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2754,(R Z7828 u44 44),Z2754,Z2754⟩,(R Z4104 u112 112)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R (R Z5791 u102 102) u103 103) u112 112),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1735,(R (R Z6790 u16 16) u80 80),Z1735,Z1735⟩,(R (R Z3051 u91 91) u127 127),Z4464⟩,⟨⟨Z1004,Z6120,Z1004,Z1004⟩,⟨Z2189,(R (R Z7401 u16 16) u80 80),Z2189,Z2189⟩,Z3467,(R (R Z5196 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5235 u27 27) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1040 u88 88),(R Z6186 u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3547⟩,⟨⟨Z181,Z5437,Z181,Z181⟩,⟨Z1327,Z6394,Z1327,Z1327⟩,⟨(R u113 Z2551 113),Z7582,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3800⟩,⟨⟨Z512,(R Z5645 u112 112),Z512,Z512⟩,⟨(R u29 Z1509 29),Z6584,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u120 (R u104 Z2869 104) 120),(R Z4296 u112 112)⟩,⟨⟨Z906,Z5990,Z906,Z906⟩,⟨Z1834,(R (R Z6868 u44 44) u64 64),Z1834,Z1834⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4545⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5259 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z6234 u16 16) u80 80),Z1114,Z1114⟩,⟨(R u109 Z2361 109),(R (R Z7449 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3620⟩,⟨⟨(R u72 Z276 72),(R (R Z5473 u102 102) u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1413,Z6444,Z1413,Z1413⟩,⟨(R u49 Z2590 49),(R (R Z7671 u44 44) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3866⟩,⟨⟨Z567,(R (R (R Z5678 u27 27) u91 91) u102 102),Z567,Z567⟩,⟨(R u93 Z1582 93),Z6658,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2942,(R Z4336 u102 102)⟩,⟨⟨Z946,Z6036,Z946,Z946⟩,⟨(R Z2001 u40 40),(R (R Z7071 u16 16) u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3339,(R Z4702 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5301,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1154,(R (R Z6296 u16 16) u80 80),Z1154,Z1154⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,Z3684⟩,⟨⟨(R Z352 u103 103),(R (R Z5530 u27 27) u91 91),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z6492 u64 64) u88 88),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u120 Z2661 120),(R Z7765 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(R Z3934 u100 100)⟩,⟨⟨(R Z612 u80 80),(R (R Z5720 u102 102) u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1659,(R Z6712 u64 64),Z1659,Z1659⟩,(R Z2995 u124 124),Z4416⟩,⟨⟨Z992,Z6080,Z992,Z992⟩,⟨Z2165,(R (R Z7192 u16 16) u80 80),Z2165,Z2165⟩,Z3434,(R Z4983 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5368 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1223 u56 56),(R (R Z6336 u16 16) u80 80),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u113 Z2517 113),(R Z7501 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3756⟩,⟨⟨(R u14 Z466 14),(R (R (R Z5589 u27 27) u91 91) u102 102),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1493 93),(R Z6544 u44 44),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2769,Z4196⟩,⟨⟨(R Z772 u80 80),(R Z5826 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6803,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u60 Z3067 60),(R (R (R Z4476 u27 27) u91 91) u100 100)⟩,⟨⟨Z1008,Z6134,Z1008,Z1008⟩,⟨Z2209,(R (R Z7408 u16 16) u80 80),Z2209,Z2209⟩,Z3493,Z5208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5239 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),Z6196,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2313 109),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3561⟩,⟨⟨(R u1 Z201 1),(R (R (R Z5446 u27 27) u91 91) u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1342,Z6410,Z1342,Z1342⟩,⟨(R u113 Z2556 113),(R Z7615 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3816⟩,⟨⟨(R Z536 u27 27),(R (R Z5656 u27 27) u91 91),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1530 93),Z6592,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u120 Z2877 120),Z4314⟩,⟨⟨Z921,(R Z6004 u44 44),Z921,Z921⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z6933 u16 16) u80 80),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R (R (R Z3313 u112 112) u124 124) u127 127),(R Z4564 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5263 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,(R Z6248 u88 88),Z1128,Z1128⟩,⟨(R u45 Z2384 45),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3639⟩,⟨⟨Z315,Z5497,Z315,Z315⟩,⟨Z1427,(R Z6454 u88 88),Z1427,Z1427⟩,⟨(R u113 Z2604 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3875⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R (R Z5685 u27 27) u91 91) u103 103),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1628 u64 64),Z6668,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u60 Z2958 60),(R Z4350 u112 112)⟩,⟨⟨(R Z960 u27 27),(R (R Z6044 u16 16) u80 80),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z2110 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3357,(R Z4942 u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5318 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1172,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1172,Z1172⟩,⟨(R u49 Z2505 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3701⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z5535,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u29 Z1468 29),(R Z6508 u44 44),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2694 49),(R Z7786 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4065⟩,⟨⟨(R Z617 u80 80),Z5736,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6779 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 (R u60 Z3000 60) 63),(R Z4432 u100 100)⟩,⟨⟨Z996,Z6090,Z996,Z996⟩,⟨Z2178,(R (R Z7200 u16 16) u80 80),Z2178,Z2178⟩,Z3454,(R (R (R Z4994 u27 27) u91 91) u103 103)⟩⟩,⟨⟨⟨Z161,(R Z5383 u102 102),Z161,Z161⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2522,Z7516,Z2522,Z2522⟩,Z3761⟩,⟨⟨(R u14 Z476 14),(R (R (R Z5593 u27 27) u91 91) u112 112),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1497 93),Z6552,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2778,Z4212⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5960,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R Z6811 u44 44),Z1770,Z1770⟩,(R u109 (R u93 Z3151 93) 109),(R (R (R Z4484 u27 27) u91 91) u103 103)⟩,⟨⟨Z1018,Z6150,Z1018,Z1018⟩,⟨Z2224,(R (R Z7412 u16 16) u80 80),Z2224,Z2224⟩,Z3501,(R Z5213 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5222,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z6170,Z1029,Z1029⟩,⟨Z2239,(R (R Z7419 u16 16) u80 80),Z2239,Z2239⟩,Z3521⟩,⟨⟨(R Z166 u8 8),(R Z5422 u102 102),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1304 u91 91),Z6362,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u49 Z2527 49),(R Z7556 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3767⟩,⟨⟨Z489,(R Z5603 u112 112),Z489,Z489⟩,⟨(R u29 Z1502 29),(R Z6566 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u63 Z2805 63),Z4262⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5974,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6828 u64 64) u88 88),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z4496 u27 27) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5249 u27 27) u91 91) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,Z6212,Z1095,Z1095⟩,⟨(R u109 Z2320 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3596⟩,⟨⟨Z247,(R Z5454 u100 100),Z247,Z247⟩,⟨Z1353,Z6426,Z1353,Z1353⟩,⟨(R u49 Z2577 49),Z7630,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3823⟩,⟨⟨Z547,(R (R (R (R Z5664 u27 27) u91 91) u100 100) u103 103),Z547,Z547⟩,⟨(R u29 Z1555 29),(R Z6632 u44 44),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2893,(R (R Z4322 u27 27) u91 91)⟩,⟨⟨Z927,Z6014,Z927,Z927⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z6941 u16 16) u80 80),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,Z3321,(R (R Z4602 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5279 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),Z6260,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2395 45),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3651⟩,⟨⟨(R u72 Z328 72),(R (R Z5521 u27 27) u91 91),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u60 Z1432 60),(R Z6472 u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2615 113),(R Z7712 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3880⟩,⟨⟨Z599,(R (R Z5696 u27 27) u91 91),Z599,Z599⟩,⟨Z1639,Z6680,Z1639,Z1639⟩,Z2978,Z4370⟩,⟨⟨(R Z984 u91 91),Z6058,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z2144,(R Z7127 u64 64),Z2144,Z2144⟩,Z3385,(R Z4957 u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5342 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1198 u88 88),(R (R Z6316 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u113 Z2510 113),(R Z7489 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3710⟩,⟨⟨(R u1 Z420 1),(R Z5549 u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1486 93),Z6520,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2742,(R Z7819 u44 44),Z2742,Z2742⟩,(R Z4084 u100 100)⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R Z5766 u100 100) u103 103),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1712,(R (R Z6784 u16 16) u80 80),Z1712,Z1712⟩,(R (R (R Z3048 u91 91) u124 124) u127 127),(R Z4450 u112 112)⟩,⟨⟨Z1001,(R (R Z6110 u16 16) u80 80),Z1001,Z1001⟩,⟨Z2186,(R (R Z7398 u16 16) u80 80),Z2186,Z2186⟩,Z3462,(R (R Z5021 u102 102) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5226 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1036 u88 88),Z6178,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3536⟩,⟨⟨Z175,Z5432,Z175,Z175⟩,⟨Z1321,Z6382,Z1321,Z1321⟩,⟨(R u49 Z2531 49),(R Z7572 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3793⟩,⟨⟨(R Z506 u78 78),(R (R Z5620 u102 102) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6578,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R (R Z2839 u103 103) u127 127),(R Z4278 u102 102)⟩,⟨⟨Z894,(R Z5982 u88 88),Z894,Z894⟩,⟨Z1821,(R Z6849 u44 44),Z1821,Z1821⟩,Z3207,(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5253 u27 27) u91 91) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,Z6224,Z1107,Z1107⟩,⟨(R u109 Z2325 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3616⟩,⟨⟨(R u14 Z265 14),Z5458,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1357,Z6434,Z1357,Z1357⟩,⟨(R u49 Z2587 49),(R (R Z7659 u64 64) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3854⟩,⟨⟨Z560,(R (R (R Z5673 u27 27) u91 91) u102 102),Z560,Z560⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6648 u44 44),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2907 49),(R Z4332 u100 100)⟩,⟨⟨Z933,(R Z6028 u64 64),Z933,Z933⟩,⟨Z1996,(R Z6979 u88 88),Z1996,Z1996⟩,Z3333,(R Z4644 u103 103)⟩⟩,⟨⟨⟨Z88,(R (R Z5287 u103 103) u112 112),Z88,Z88⟩,⟨Z1148,Z6280,Z1148,Z1148⟩,⟨(R u109 Z2421 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3677⟩,⟨⟨(R u72 Z334 72),(R (R Z5525 u27 27) u91 91),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1453,(R Z6480 u88 88),Z1453,Z1453⟩,⟨Z2628,(R Z7748 u44 44),Z2628,Z2628⟩,Z3884⟩,⟨⟨Z606,(R (R Z5717 u102 102) u103 103),Z606,Z606⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6700 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2991,(R Z4388 u102 102)⟩,⟨⟨Z989,(R Z6074 u44 44),Z989,Z989⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z7188 u16 16) u80 80),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3424,Z4973⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5355 u27 27) u91 91) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1203,(R (R Z6330 u16 16) u80 80),Z1203,Z1203⟩,⟨(R u113 Z2514 113),Z7497,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3735⟩,⟨⟨Z459,(R Z5564 u103 103),Z459,Z459⟩,⟨(R u93 Z1490 93),Z6534,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2756 u56 56),(R (R Z7829 u44 44) u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z4114⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5794 u102 102) u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1736,(R (R Z6791 u16 16) u80 80),Z1736,Z1736⟩,(R u60 Z3054 60),(R (R Z4470 u27 27) u91 91)⟩,⟨⟨Z1005,(R Z6122 u88 88),Z1005,Z1005⟩,⟨Z2203,(R (R Z7402 u16 16) u80 80),Z2203,Z2203⟩,Z3488,(R Z5200 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5236,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1041 u88 88),(R Z6188 u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z2302 45),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3550⟩,⟨⟨(R u72 Z184 72),(R (R Z5443 u27 27) u91 91),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1330,(R Z6402 u88 88),Z1330,Z1330⟩,⟨(R u113 Z2552 113),(R Z7587 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3810⟩,⟨⟨Z513,(R (R (R Z5653 u27 27) u91 91) u100 100),Z513,Z513⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6586,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u120 Z2871 120),Z4306⟩,⟨⟨Z907,Z5992,Z907,Z907⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6873 u64 64),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4546⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5260 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1116,(R (R Z6236 u16 16) u80 80),Z1116,Z1116⟩,⟨(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R Z7450 u16 16) u80 80),(R (R (R Z2381 u78 78) u102 102) u112 112),(R (R (R Z2381 u78 78) u102 102) u112 112)⟩,Z3632⟩,⟨⟨(R u72 Z285 72),(R Z5474 u102 102),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1424,(R Z6448 u64 64),Z1424,Z1424⟩,⟨(R u49 Z2591 49),(R (R (R Z7672 u44 44) u64 64) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3868⟩,⟨⟨Z568,(R (R (R Z5680 u27 27) u91 91) u103 103),Z568,Z568⟩,⟨(R u93 Z1593 93),Z6660,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2946,(R Z4338 u103 103)⟩,⟨⟨(R Z957 u27 27),Z6038,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u45 Z2084 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3351,Z4923⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5313,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1155,(R (R Z6298 u16 16) u80 80),Z1155,Z1155⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R Z7480 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,Z3688⟩,⟨⟨(R u72 Z380 72),(R Z5532 u100 100),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1462 u91 91) u124 124),Z6494,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u120 Z2667 120),(R Z7767 u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(R Z3954 u112 112)⟩,⟨⟨(R Z614 u80 80),(R Z5725 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6749 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2996 u124 124),(R (R Z4422 u27 27) u91 91)⟩,⟨⟨Z993,Z6082,Z993,Z993⟩,⟨Z2174,(R (R Z7197 u16 16) u80 80),Z2174,Z2174⟩,Z3439,(R Z4986 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5375 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6340 u16 16) u80 80),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u113 Z2518 113),(R Z7506 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩,⟨⟨(R u14 Z471 14),(R (R (R Z5590 u27 27) u91 91) u103 103),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u93 Z1494 93),Z6546,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u120 Z2771 120),(R (R Z4206 u27 27) u91 91)⟩,⟨⟨(R Z773 u80 80),(R Z5845 u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6805 u64 64),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z4477 u27 27) u91 91) u102 102)⟩,⟨⟨Z1009,(R Z6144 u44 44),Z1009,Z1009⟩,⟨(R Z2214 u44 44),(R (R Z7409 u16 16) u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3495,Z5209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5242 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),Z6198,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2314 109),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3564⟩,⟨⟨(R u65 Z221 65),(R (R Z5447 u27 27) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,Z6412,Z1347,Z1347⟩,⟨(R u113 Z2557 113),(R (R Z7617 u44 44) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3817⟩,⟨⟨Z539,(R (R Z5657 u27 27) u91 91),Z539,Z539⟩,⟨(R u93 Z1531 93),Z6594,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u120 (R u104 Z2878 104) 120),Z4316⟩,⟨⟨Z922,Z6006,Z922,Z922⟩,⟨Z1931,(R (R Z6936 u16 16) u80 80),Z1931,Z1931⟩,Z3317,(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5266,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,Z6252,Z1139,Z1139⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7455 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3642⟩,⟨⟨Z317,(R (R Z5509 u27 27) u91 91),Z317,Z317⟩,⟨(R u60 Z1428 60),(R Z6456 u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 Z2605 113),(R Z7685 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3876⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5687 u27 27) u91 91),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6672 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u60 Z2959 60),(R Z4352 u112 112)⟩,⟨⟨(R Z962 u27 27),Z6046,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u109 Z2116 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3359,(R Z4944 u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5325,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,(R (R Z6308 u16 16) u80 80),Z1193,Z1193⟩,⟨(R u113 Z2506 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3703⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5536,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u29 Z1473 29),Z6510,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2708 113),(R Z7793 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4070⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5745 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6780 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 (R u60 Z3005 60) 63),(R Z4434 u102 102)⟩,⟨⟨Z997,Z6092,Z997,Z997⟩,⟨Z2182,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2182,Z2182⟩,Z3455,(R (R Z4996 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5391 u103 103),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1254,Z6350,Z1254,Z1254⟩,⟨(R u49 Z2523 49),(R Z7546 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3762⟩,⟨⟨(R u14 Z477 14),(R (R Z5596 u27 27) u91 91),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1498 93),Z6554,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R Z2785 u102 102),(R Z4224 u103 103)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5962,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1788,Z6812,Z1788,Z1788⟩,Z3158,(R (R Z4488 u27 27) u91 91)⟩,⟨⟨Z1019,Z6154,Z1019,Z1019⟩,⟨Z2225,(R (R Z7413 u16 16) u80 80),Z2225,Z2225⟩,Z3503,(R Z5214 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20955 ok20955)
