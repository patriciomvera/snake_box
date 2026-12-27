import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s30070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 10330573028832560971784) (lf 100065759117336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819292335) (lf 1130538755796418572) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 7305658325498614562824) (lf 7449927719) (lf 7449927719))) (node (node (lf 11208351879) (lf 954852740864573456) (lf 11208351879) (lf 11208351879)) (node (lf 12282355879) (lf 9371900838335818137628) (lf 12282355879) (lf 12282355879)) (node (lf 44535120437257) (lf 1130512368188047382) (lf 44535120437257) (lf 44535120437257)) (node (lf 140753461969072) (lf 6125057700878335901710) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 6346382602072256233604) (lf 12885426211) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 25841409253391) (lf 7896026214343152943150) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 1130538757407031332) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105599) (lf 101166210285606) (lf 2105599) (lf 2105599))) (node (node (lf 1946361877) (lf 7379481334988652527632) (lf 1946361877) (lf 1946361877)) (node (lf 1499191) (lf 9371909876321398472788) (lf 1499191) (lf 1499191)) (node (lf 1810589) (lf 1098986071620747332) (lf 1810589) (lf 1810589)) (node (lf 3260711) (lf 7231871364596804927524) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138823) (lf 3228009) (lf 1138823) (lf 1138823)) (node (lf 1302683) (lf 123155503644696) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151792) (lf 1130517865209397262) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 197919140249672) (lf 74773770731528) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 9731907719) (lf 963859940656201752) (lf 9731907719) (lf 9731907719)) (node (lf 11879620745) (lf 7822239229252087496734) (lf 11879620745) (lf 11879620745)) (node (lf 114362699776136) (lf 11812429872) (lf 114362699776136) (lf 114362699776136)) (node (lf 16443547861) (lf 96766955749396) (lf 16443547861) (lf 16443547861))) (node (node (lf 96217938927759) (lf 14227767363) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781442908838841073806) (lf 139649654702126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 1130533259983028262) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 130853695766576) (lf 3293443) (lf 3293443))) (node (node (lf 954848892909928580) (lf 9371810759746200797200) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 1130493675550572552) (lf 100617327796375) (lf 100617327796375)) (node (lf 140752589668560) (lf 1130537660177088582) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359031) (lf 828752498369429540) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3211639) (lf 4630618117) (lf 4630618117)) (node (lf 157232243359758) (lf 94568469331996) (lf 157232243359758) (lf 157232243359758)) (node (lf 15369576645) (lf 747682760227078164) (lf 15369576645) (lf 15369576645)) (node (lf 15906726061) (lf 135249326424076) (lf 15906726061) (lf 15906726061))) (node (node (lf 1138699) (lf 10940039198) (lf 1138699) (lf 1138699)) (node (lf 15772000427) (lf 8265105202209998159902) (lf 15772000427) (lf 15772000427)) (node (lf 15906414733) (lf 1269864) (lf 15906414733) (lf 15906414733)) (node (lf 16577781975) (lf 1153018271562596372) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175837705) (lf 6420151563962208682000) (lf 26939175837705) (lf 26939175837705)) (node (lf 1450159) (lf 123157516910646) (lf 1450159) (lf 1450159)) (node (lf 48934106603593) (lf 96767425970224) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162383) (lf 129755526299716) (lf 3162383) (lf 3162383))) (node (node (lf 87421443301511) (lf 7379400274593406222360) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639129) (lf 1071941932593037320) (lf 12416639129) (lf 12416639129)) (node (lf 1990887) (lf 138004682096728) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 1153030367264423972) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 1351717) (lf 9371765730346996776988) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 1130534358286712852) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140203773452463) (lf 6051198666989325418510) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 80999653353768227677749252) (lf 11544059948) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 8265006130714777223212) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 792723704772952100) (lf 15101206673) (lf 15101206673)) (node (lf 17181868216) (lf 7305658333195195957270) (lf 17181868216) (lf 17181868216))) (node (node (lf 936845489248256140) (lf 6420178585559972954128) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 417811) (lf 9371900858127027437632) (lf 417811) (lf 417811)) (node (lf 1810587) (lf 1130533261190987832) (lf 1810587) (lf 1810587)) (node (lf 3473693) (lf 15838576728) (lf 3473693) (lf 3473693))) (node (node (lf 7896026205551489900678) (lf 6420241640352802766872) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564827) (lf 882790748511567884) (lf 1564827) (lf 1564827)) (node (lf 7852564517) (lf 78074452492296) (lf 7852564517) (lf 7852564517)) (node (lf 3178833) (lf 1153052358302613552) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 101715094446217) (lf 9371765728147973521432) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325167) (lf 10403037198) (lf 17114325167) (lf 17114325167)) (node (lf 16577847527) (lf 792708308187611144) (lf 16577847527) (lf 16577847527))) (node (node (lf 13356032135) (lf 734172511369134104) (lf 13356032135) (lf 13356032135)) (node (lf 15503646887) (lf 6715389548831227346974) (lf 15503646887) (lf 15503646887)) (node (lf 57730333810761) (lf 137998776467478) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577896691) (lf 738668410120208398) (lf 16577896691) (lf 16577896691))) (node (node (lf 25839664226311) (lf 963875879145463872) (lf 25839664226311) (lf 25839664226311)) (node (lf 11142049619144025096206) (lf 105564793733166) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 117112149942421) (lf 882796796832153638) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249067201) (lf 11140923430) (lf 17249067201) (lf 17249067201))) (node (node (lf 5704491029) (lf 8264925050528321617936) (lf 5704491029) (lf 5704491029)) (node (lf 30239992635415) (lf 138005084799003) (lf 30239992635415) (lf 30239992635415)) (node (lf 17114587351) (lf 140750642962500) (lf 17114587351) (lf 17114587351)) (node (lf 3391789) (lf 9002758795676143108132) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 1279038238836817932) (lf 8265105198911463276568) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 581699) (lf 137998239596558) (lf 581699) (lf 581699)) (node (lf 7449960523) (lf 81373255860236) (lf 7449960523) (lf 7449960523))) (node (node (lf 13490004103) (lf 734173611149213724) (lf 13490004103) (lf 13490004103)) (node (lf 101166882275492) (lf 7822284265248361283614) (lf 101166882275492) (lf 101166882275492)) (node (lf 1663115) (lf 13153894427) (lf 1663115) (lf 1663115)) (node (lf 69826975260727) (lf 9932832788) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 711647915559436422) (lf 15033172035) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1450033) (lf 8265105211006091182126) (lf 1450033) (lf 1450033)) (node (lf 135804116164807) (lf 1130537658029604902) (lf 135804116164807) (lf 135804116164807)) (node (lf 3514795) (lf 107764488110136) (lf 3514795) (lf 3514795))) (node (node (lf 47830433718291) (lf 116557896908816) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653869361651925158) (lf 828747552714588168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 827459) (lf 114359611883600) (lf 827459) (lf 827459)) (node (lf 3359035) (lf 1153022670682914852) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3342711) (lf 9463472261) (lf 9463472261)) (node (lf 999903581552459926) (lf 7084333436405832597532) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369674949) (lf 1130504671472320532) (lf 15369674949) (lf 15369674949)) (node (lf 1957999) (lf 7231862344203410636812) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 963859941058854942) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 7379481350381815316524) (lf 1417261) (lf 1417261)) (node (lf 1062970472298791052) (lf 15973179502) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 140204310323415) (lf 96767089967126) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10035389090457605750792) (lf 83572547584016) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953460909) (lf 9371900852629469298742) (lf 12953460909) (lf 12953460909)) (node (lf 48934106505241) (lf 1071953478740197424) (lf 48934106505241) (lf 48934106505241)) (node (lf 3457297) (lf 13288276038) (lf 3457297) (lf 3457297))) (node (node (lf 118207768879239) (lf 8264843990133075312664) (lf 118207768879239) (lf 118207768879239)) (node (lf 1581241) (lf 1130538755527983112) (lf 1581241) (lf 1581241)) (node (lf 1925283) (lf 130852286480488) (lf 1925283) (lf 1925283)) (node (lf 3342661) (lf 140748494929956) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (node (lf 11611185285) (lf 7896071240443822080028) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 10403102742) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960177) (lf 91268994875406) (lf 16040960177) (lf 16040960177))) (node (node (lf 95118293049483) (lf 819750800632234030) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936768500368374268044) (lf 9371846803936382615596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102158438002440724053245970) (lf 882795697320525860) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 3113076) (lf 101166076067876) (lf 3113076) (lf 3113076))) (node (node (lf 1543675923) (lf 86871082516496) (lf 1543675923) (lf 1543675923)) (node (lf 1089971177395601554) (lf 117661166649416) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826971) (lf 1130538758749208632) (lf 1826971) (lf 1826971)) (node (lf 3408159) (lf 15838576744) (lf 3408159) (lf 3408159))) (node (node (lf 31337759301653) (lf 94568200896536) (lf 31337759301653) (lf 31337759301653)) (node (lf 1400987) (lf 1130517865075179532) (lf 1400987) (lf 1400987)) (node (lf 15906676901) (lf 91268592222216) (lf 15906676901) (lf 15906676901)) (node (lf 3277139) (lf 936856480538820676) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155659) (lf 3162467) (lf 155659) (lf 155659)) (node (lf 828746454143238280) (lf 7896071238244798824472) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926222979120) (lf 747682759824424974) (lf 175926222979120) (lf 175926222979120)) (node (lf 16577781927) (lf 882780300735184904) (lf 16577781927) (lf 16577781927))) (node (node (lf 40133315338247) (lf 819738699561877528) (lf 40133315338247) (lf 40133315338247)) (node (lf 8486322024707295297670) (lf 8264916051025648255006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 1130538756467507222) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577880243) (lf 1153012773601722382) (lf 16577880243) (lf 16577880243))) (node (node (lf 81604190059559036492267526) (lf 13423370312) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 9371810776238875213870) (lf 97318524477583) (lf 97318524477583)) (node (lf 990909030104334484) (lf 936839992360697894) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248821441) (lf 135251071254566) (lf 17248821441) (lf 17248821441))) (node (node (lf 86321931657349) (lf 7822239221555506102288) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437233557518980268054) (lf 698136016694919176) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 193520556769360) (lf 108862053744710) (lf 193520556769360) (lf 193520556769360)) (node (lf 3178801) (lf 7305703376888051138596) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3211631) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846763051944411276) (lf 7084261378811794538524) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630403) (lf 1130534357884059662) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 91268860657676) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268778629) (lf 10940022812) (lf 10268778629) (lf 10268778629)) (node (lf 101166882259080) (lf 7822320294045380313118) (lf 101166882259080) (lf 101166882259080)) (node (lf 13624713357) (lf 13288824902) (lf 13624713357) (lf 13624713357)) (node (lf 13798732086116386390102) (lf 135249863294996) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 783713206178758790) (lf 963886874261880899) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416605713) (lf 7822284278442500816950) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804116066455) (lf 882802294390292528) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 12348883000) (lf 3178761) (lf 3178761))) (node (node (lf 30238650327059) (lf 8265096187314162008080) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 891797947497889800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876611) (lf 1130533262801600592) (lf 876611) (lf 876611)) (node (lf 3350935) (lf 9002893903664964468772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 303139) (lf 7895990175650529263644) (lf 303139) (lf 303139)) (node (lf 12027736550504451858498) (lf 1130512368053829652) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1648378493627318318) (lf 8707601870102859120652) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7453250302387237781643) (lf 1144001175226966046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 100067101294636) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750363153) (lf 16509747227) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896633) (lf 17181098006) (lf 16577896633) (lf 16577896633))) (node (node (lf 114908697059469) (lf 6346382602065745772560) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953460909) (lf 7896107289032050409536) (lf 12953460909) (lf 12953460909)) (node (lf 53332287234073) (lf 1107982275759226928) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277079) (lf 13959364688) (lf 3277079) (lf 3277079))) (node (node (lf 118209782145171) (lf 6715326495137909162008) (lf 118209782145171) (lf 118209782145171)) (node (lf 172626681348122) (lf 10403020812) (lf 172626681348122) (lf 172626681348122)) (node (lf 7315726437) (lf 135250333057128) (lf 7315726437) (lf 7315726437)) (node (lf 3260743) (lf 9003074047650059616292) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764917767) (lf 684626312694005776) (lf 4764917767) (lf 4764917767)) (node (lf 1368103) (lf 7822320292945868685340) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 747682760361295894) (lf 48933703852103) (lf 48933703852103)) (node (lf 17248919761) (lf 108861181181966) (lf 17248919761) (lf 17248919761))) (node (node (lf 9731940485) (lf 1008901984982138926) (lf 9731940485) (lf 9731940485)) (node (lf 8707709974640019669132) (lf 139649520484396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309215443) (lf 90166933094427) (lf 16309215443) (lf 16309215443)) (node (lf 25636626550) (lf 11006574628) (lf 25636626550) (lf 25636626550))) (node (node (lf 14161191059) (lf 6420241635954756255760) (lf 14161191059) (lf 14161191059)) (node (lf 3422855189) (lf 9371954905720602493000) (lf 3422855189) (lf 3422855189)) (node (lf 2056395) (lf 1130517868833275972) (lf 2056395) (lf 2056395)) (node (lf 3178789) (lf 130857722298476) (lf 3178789) (lf 3178789))) (node (node (lf 48932092846103) (lf 9371720692151699734552) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559213) (lf 137998105378828) (lf 12953559213) (lf 12953559213)) (node (lf 1099008066820014244) (lf 114358336749576) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490133) (lf 936857580050448454) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 253979) (lf 7822320290746845429784) (lf 253979) (lf 253979)) (node (lf 141300197695665) (lf 1130511268139532302) (lf 141300197695665) (lf 141300197695665)) (node (lf 197919140266084) (lf 891787499989942280) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 9740205138888510980100) (lf 10200834072) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 8264925058224903012382) (lf 12416589991) (lf 12416589991)) (node (lf 114362699792580) (lf 16845668388) (lf 114362699792580) (lf 114362699792580)) (node (lf 958579) (lf 82473304375316) (lf 958579) (lf 958579))) (node (node (lf 87420906365067) (lf 963880277192015939) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971407) (lf 9371846805035894243374) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 91266444738587) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 108863462883376) (lf 3219847) (lf 3219847))) (node (node (lf 702645114753925252) (lf 7379562399781945344016) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015777091751) (lf 9127026696) (lf 105015777091751) (lf 105015777091751)) (node (lf 193520556769360) (lf 1062958374113345606) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375413) (lf 1153018272636338212) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 2483101701) (lf 2483101701)) (node (lf 8117414155484147122316) (lf 9371657643955939688476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940559313576148996) (lf 698140415546802196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693613) (lf 114358605185036) (lf 7315693613) (lf 7315693613))) (node (node (lf 110511187435657) (lf 774708756708950046) (lf 110511187435657) (lf 110511187435657)) (node (lf 7181017131) (lf 123155906297886) (lf 7181017131) (lf 7181017131)) (node (lf 14832771213) (lf 720923) (lf 14832771213) (lf 14832771213)) (node (lf 16577880247) (lf 6789140490831622602772) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361898509) (lf 1144031961552699459) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751783085) (lf 109963377180726) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108003719927611542) (lf 936845489918836784) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326217) (lf 108864805060676) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279848181766) (lf 6346382606463792283672) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953558553) (lf 85221278679048) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925349) (lf 1130538760359821392) (lf 1925349) (lf 1925349)) (node (lf 3473729) (lf 891802893152731172) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 7379517370382741323804) (lf 1351843) (lf 1351843)) (node (lf 118210990497927) (lf 85222084116500) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943791) (lf 792710506137124876) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957888523) (lf 864785690750451747) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403915789) (lf 7379562415175108132908) (lf 59926403915789) (lf 59926403915789)) (node (lf 1843409) (lf 2097307) (lf 1843409) (lf 1843409)) (node (lf 140753999134904) (lf 7231862349700968775702) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 114908697043081) (lf 85771570872336) (lf 114908697043081) (lf 114908697043081)) (node (lf 1450129) (lf 123158187999296) (lf 1450129) (lf 1450129)) (node (lf 1827037) (lf 891813891691561016) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 134154378182736) (lf 3424537) (lf 3424537))) (node (node (lf 6715326495144419672198) (lf 7822131139562495524888) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548443) (lf 747682759690207244) (lf 1548443) (lf 1548443)) (node (lf 7852630117) (lf 1130537662861443182) (lf 7852630117) (lf 7852630117)) (node (lf 3195211) (lf 936839987864404006) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10134560903) (lf 783715955024183312) (lf 10134560903) (lf 10134560903)) (node (lf 10846928735012479320070) (lf 123155772080156) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 1130504671606538262) (lf 48933166964745) (lf 48933166964745)) (node (lf 140753462198480) (lf 130851414065166) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 95118293049477) (lf 954863187500105782) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189349391) (lf 7084369475098456277038) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933972369429) (lf 1130533259848810532) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445881521099734106302) (lf 134151425392676) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1220629) (lf 7822194185559232315408) (lf 1220629) (lf 1220629)) (node (lf 7852204069) (lf 123159664394326) (lf 7852204069) (lf 7852204069)) (node (lf 1843421) (lf 138001863475268) (lf 1843421) (lf 1843421)) (node (lf 3326245) (lf 135255903092846) (lf 3326245) (lf 3326245))) (node (node (lf 48932092846089) (lf 7822203197156533583896) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575607) (lf 1130534357749841932) (lf 12953575607) (lf 12953575607)) (node (lf 7047274567) (lf 130851011411976) (lf 7047274567) (lf 7047274567)) (node (lf 3359067) (lf 114356189331536) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 84122774184073) (lf 7822239225953552613400) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292319) (lf 698139315632504846) (lf 12819292319) (lf 12819292319)) (node (lf 7986798663) (lf 7231916385199915925512) (lf 7986798663) (lf 7986798663))) (node (node (lf 13355835527) (lf 954842291477438480) (lf 13355835527) (lf 13355835527)) (node (lf 11745419399) (lf 8265105201110486532124) (lf 11745419399) (lf 11745419399)) (node (lf 57730333745221) (lf 85222218203158) (lf 57730333745221) (lf 57730333745221)) (node (lf 140753327751344) (lf 6789140487533087719438) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1171471) (lf 12886237248) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 8264961095818015064110) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544308436063486623764) (lf 792724804284579878) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17249067233) (lf 107763280150566) (lf 17249067233) (lf 17249067233))) (node (node (lf 46731190542357) (lf 95667175669776) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 9371954913417183887446) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101321431) (lf 1130537660042870852) (lf 15101321431) (lf 15101321431)) (node (lf 3309863) (lf 7305658340891777351716) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3260777) (lf 1204359) (lf 1204359)) (node (lf 1269907) (lf 139648178307096) (lf 1269907) (lf 1269907)) (node (lf 1153027620231119024) (lf 85221681332238) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449976939) (lf 140746615881736) (lf 7449976939) (lf 7449976939))) (node (node (lf 110510650499207) (lf 963853888912908312) (lf 110510650499207) (lf 110510650499207)) (node (lf 12416491657) (lf 8264961087021922041886) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 16845766704) (lf 1663051) (lf 1663051)) (node (lf 134706416615636) (lf 101165002326036) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 96217938911371) (lf 14362001475) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651726) (lf 7896161322331974303790) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65426915254295) (lf 1071947981182058534) (lf 65426915254295) (lf 65426915254295)) (node (lf 3326211) (lf 134152230699056) (lf 3326211) (lf 3326211))) (node (node (lf 954848893111279748) (lf 109960827043856) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 135801968418967) (lf 747682759421771784) (lf 135801968418967) (lf 135801968418967)) (node (lf 140752589652176) (lf 1107994370387132486) (lf 140752589652176) (lf 140752589652176)) (node (lf 3408183) (lf 8707691955289546227748) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3228023) (lf 2483200005) (lf 2483200005)) (node (lf 122606218043535) (lf 7822194192156302082076) (lf 122606218043535) (lf 122606218043535)) (node (lf 13490495621) (lf 1130494775867523092) (lf 13490495621) (lf 13490495621)) (node (lf 1941733) (lf 17181016076) (lf 1941733) (lf 1941733))) (node (node (lf 1006739467) (lf 10603749406) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 9371909846634584522782) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472298791108) (lf 2056296) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16577781943) (lf 140747421188116) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361882121) (lf 6715299469142098378768) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751783057) (lf 139650191573046) (lf 106114751783057) (lf 106114751783057)) (node (lf 48934106603545) (lf 138000521297968) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244303) (lf 135253084520516) (lf 3244303) (lf 3244303))) (node (node (lf 100615985504407) (lf 85772107743256) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515703) (lf 1130534357481406472) (lf 1515703) (lf 1515703)) (node (lf 1892547) (lf 138005084799064) (lf 1892547) (lf 1892547)) (node (lf 3195205) (lf 90166933520420) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 3408255) (lf 1543577607) (lf 1543577607)) (node (lf 3020201989) (lf 7379562406379015110684) (lf 3020201989) (lf 3020201989)) (node (lf 8486466154191170060422) (lf 1130537656821645332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1144045712696983726) (lf 82472901722126) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9887652990688889487364) (lf 13087637548) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577765) (lf 9371810775139363586092) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 1130500274499485732) (lf 1728595) (lf 1728595)) (node (lf 2089211) (lf 936831191771381782) (lf 2089211) (lf 2089211))) (node (node (lf 936845489248256136) (lf 6715326490739862650896) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 942131) (lf 8265105220901695832128) (lf 942131) (lf 942131)) (node (lf 1827027) (lf 1071957876786708536) (lf 1827027) (lf 1827027)) (node (lf 3490077) (lf 15972810840) (lf 3490077) (lf 3490077))) (node (node (lf 7896026205551422750854) (lf 6715389545532692463640) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 1130511268005314572) (lf 2056383) (lf 2056383)) (node (lf 6778560549) (lf 6124994647185017716744) (lf 6778560549) (lf 6778560549)) (node (lf 3211601) (lf 936849883469054008) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 828746454143238280) (lf 7379562404179991855128) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325151) (lf 16845488142) (lf 17114325151) (lf 17114325151)) (node (lf 16040911047) (lf 7305793433487435923464) (lf 16040911047) (lf 16040911047))) (node (node (lf 7305658333200028598407) (lf 734173610880778264) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503515783) (lf 7084324430306089467934) (lf 15503515783) (lf 15503515783)) (node (lf 48933703852041) (lf 1130533258909286422) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443662547) (lf 738668411193950222) (lf 16443662547) (lf 16443662547))) (node (node (lf 25840603766799) (lf 1144019866924638272) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142328842871013457958) (lf 7822284274044454305838) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 134705007206597) (lf 1130511269750145062) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105569) (lf 129753513033766) (lf 2105569) (lf 2105569))) (node (node (lf 86321931657363) (lf 7084369458605781860368) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258023) (lf 138005219033115) (lf 65424633258023) (lf 65424633258023)) (node (lf 14967038111) (lf 140754334285892) (lf 14967038111) (lf 14967038111)) (node (lf 3457325) (lf 9076545771971115532324) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3195245) (lf 1335435) (lf 1335435)) (node (lf 156132597514260) (lf 9371909843336049639448) (lf 156132597514260) (lf 156132597514260)) (node (lf 614467) (lf 1062934733740933134) (lf 614467) (lf 614467)) (node (lf 7449960491) (lf 6051198665889813790732) (lf 7449960491) (lf 7449960491))) (node (node (lf 84122371432581) (lf 774708756574732316) (lf 84122371432581) (lf 84122371432581)) (node (lf 96768164659336) (lf 8265006123018195828766) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027415749) (lf 13154607172) (lf 14027415749) (lf 14027415749)) (node (lf 69826975162455) (lf 9932963860) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 783705509597364358) (lf 17046986878) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416622125) (lf 9371954891426951331886) (lf 35737416622125) (lf 35737416622125)) (node (lf 118211661586583) (lf 1107976778201088038) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 108863999754296) (lf 3547567) (lf 3547567))) (node (node (lf 30238650343447) (lf 117657408552976) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 1130504670667014152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 138002668650576) (lf 876647) (lf 876647)) (node (lf 3391803) (lf 7305793448880598712356) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 999903581552459918) (lf 7379481341585722294300) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14295801989) (lf 882790749048438804) (lf 14295801989) (lf 14295801989)) (node (lf 69826438324271) (lf 7305649320498383061004) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13624254603) (lf 963857187447791646) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131661) (lf 95669054717996) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970471896088716) (lf 16846274670) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140204310192311) (lf 108861718052886) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10035389090457605734408) (lf 7822104113566684741648) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11879686289) (lf 8265105215404137693238) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332425) (lf 1130534360165761072) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522833) (lf 13288407110) (lf 3522833) (lf 3522833))) (node (node (lf 118209782161559) (lf 9371648634557661675544) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526425) (lf 698136016963354636) (lf 12953526425) (lf 12953526425)) (node (lf 1990819) (lf 138004682096744) (lf 1990819) (lf 1990819)) (node (lf 3162439) (lf 1098968476817358884) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617368583) (lf 1335363) (lf 2617368583) (lf 2617368583)) (node (lf 15369347237) (lf 8265006121918684200988) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 16845553686) (lf 48933166964805) (lf 48933166964805)) (node (lf 17248936145) (lf 96766553096206) (lf 17248936145) (lf 17248936145))) (node (node (lf 10537246859) (lf 864786796906020910) (lf 10537246859) (lf 10537246859)) (node (lf 8707709976289488486564) (lf 116559775957036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430150867) (lf 891802896575283236) (lf 14430150867) (lf 14430150867)) (node (lf 3113068) (lf 107763145932836) (lf 3113068) (lf 3113068))) (node (node (lf 82814444134824463330082835) (lf 7822131135164449013776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825623077) (lf 123158724870216) (lf 3825623077) (lf 3825623077)) (node (lf 1728715) (lf 891820488761327684) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 16375513192) (lf 3440927) (lf 3440927))) (node (node (lf 48929945346069) (lf 7822194189957278826520) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056363) (lf 85221547114508) (lf 2056363) (lf 2056363)) (node (lf 16443547845) (lf 96766150443016) (lf 16443547845) (lf 16443547845)) (node (lf 3375445) (lf 936856481612562500) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3195235) (lf 286739) (lf 286739)) (node (lf 101165338640520) (lf 8265006119719660945432) (lf 101165338640520) (lf 101165338640520)) (node (lf 21475369016) (lf 1130494775464869902) (lf 21475369016) (lf 21475369016)) (node (lf 15503777959) (lf 1153029265873731592) (lf 15503777959) (lf 15503777959))) (node (node (lf 40133852274697) (lf 864774695835664408) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879637157) (lf 9371720695450234617886) (lf 11879637157) (lf 11879637157)) (node (lf 110514274869385) (lf 140754333909014) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224480056519836713138) (lf 1153018271159943182) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961376916589078724614) (lf 954873083104755784) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131403519221927) (lf 109962840309806) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269653364884) (lf 1130517866820010022) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162371) (lf 17181229094) (lf 3162371) (lf 3162371))) (node (node (lf 117108525703317) (lf 7896026197850478526480) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512781245968695334) (lf 1130481580922486792) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 193520556769360) (lf 138001997561926) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211569) (lf 792723700276658212) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (node (lf 990878240020267148) (lf 7379409283991684235292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1728707) (lf 1098963530759962638) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 96766418878476) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110511187370117) (lf 10469531676) (lf 110511187370117) (lf 110511187370117)) (node (lf 1400875) (lf 9371846796239801221150) (lf 1400875) (lf 1400875)) (node (lf 14832771269) (lf 16845946950) (lf 14832771269) (lf 14832771269)) (node (lf 13798700558169410289718) (lf 17181081620) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1187857) (lf 1008922875703066708) (lf 1187857) (lf 1187857)) (node (lf 1369129474381430828) (lf 7896071254737473241142) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108007568553951430) (lf 1130511270421233712) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3211529) (lf 134152767569976) (lf 3211529) (lf 3211529))) (node (node (lf 47832447049751) (lf 9371900831738748370960) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 1130512367248523272) (lf 1515577) (lf 1515577)) (node (lf 942147) (lf 1071971070926241872) (lf 942147) (lf 942147)) (node (lf 3375425) (lf 9076680879959936892964) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 8264925057125391384604) (lf 319523) (lf 319523)) (node (lf 12027736542807803314182) (lf 936833944576983060) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1648386740300103726) (lf 8781388846397831544844) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 1155085) (lf 783720904101576748) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 7896026213243641315372) (lf 26941055082509) (lf 26941055082509)) (node (lf 184723389874192) (lf 16510050422) (lf 184723389874192) (lf 184723389874192)) (node (lf 17249001657) (lf 6125057705276382412822) (lf 17249001657) (lf 17249001657))) (node (node (lf 97316511015049) (lf 6420169578360718196752) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686289) (lf 9371846814931498893376) (lf 11879686289) (lf 11879686289)) (node (lf 12691760790363645214744) (lf 1130538758212337712) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293463) (lf 13959495760) (lf 3293463) (lf 3293463))) (node (node (lf 100615985488007) (lf 7084261376612771282968) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 16845471756) (lf 1564861) (lf 1564861)) (node (lf 7852597349) (lf 138005219033192) (lf 7852597349) (lf 7852597349)) (node (lf 3293511) (lf 9076861023945032040484) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 734172510832263184) (lf 4765048839) (lf 4765048839)) (node (lf 30239724199943) (lf 9371846795140289593372) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874311) (lf 1130494776001740822) (lf 57729796874311) (lf 57729796874311)) (node (lf 17248919729) (lf 114358739402766) (lf 17248919729) (lf 17248919729))) (node (node (lf 95118293082253) (lf 900819991971561526) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 7896161321232462676012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 90170356203556) (lf 14430134419) (lf 14430134419)) (node (lf 25636626542) (lf 11006705700) (lf 25636626542) (lf 25636626542))) (node (node (lf 12013723795) (lf 6715389541134645952528) (lf 12013723795) (lf 12013723795)) (node (lf 7852154917) (lf 117661971955796) (lf 7852154917) (lf 7852154917)) (node (lf 1663131) (lf 107762542116932) (lf 1663131) (lf 1663131)) (node (lf 3195173) (lf 134156257230956) (lf 3195173) (lf 3195173))) (node (node (lf 31337759285257) (lf 6715398552731947221016) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559197) (lf 1062934733606715404) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 9127526408) (lf 1892455) (lf 1892455)) (node (lf 3178841) (lf 936857581124190278) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 1138821) (lf 1138821)) (node (lf 221203) (lf 9371846792941266337816) (lf 221203) (lf 221203)) (node (lf 869299194305118384) (lf 891797947900542990) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1621353597059760200) (lf 1153030365385375752) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9740205143286557491204) (lf 10201096216) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879637129) (lf 7084369466302363254814) (lf 11879637129) (lf 11879637129)) (node (lf 936859236700815496) (lf 11141341222) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 958565) (lf 6789077440436839301140) (lf 958565) (lf 958565))) (node (node (lf 96216999387275) (lf 1144024267454660680) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 116559910174766) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254355) (lf 91269867831334) (lf 65426915254355) (lf 65426915254355)) (node (lf 3227907) (lf 114361021104176) (lf 3227907) (lf 3227907))) (node (node (lf 7822122132367603810436) (lf 105562780467216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107859607) (lf 10402988040) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214564942032) (lf 1130533262130511942) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391797) (lf 7231952429390097743908) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (node (lf 1302559) (lf 6420241642551826022428) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 9932333076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1639370194860933164) (lf 9395961868) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 13490069641) (lf 864780749256523806) (lf 13490069641) (lf 13490069641)) (node (lf 7181033515) (lf 139648580960286) (lf 7181033515) (lf 7181033515)) (node (lf 15906513037) (lf 1269848) (lf 15906513037) (lf 15906513037)) (node (lf 17114783975) (lf 7305649324896429572116) (lf 17114783975) (lf 17114783975))) (node (node (lf 26939175854089) (lf 5756068777307456864272) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879702701) (lf 9371846809433940754486) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568553853078) (lf 1130517867491098672) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178765) (lf 114362363281476) (lf 3178765) (lf 3178765))) (node (node (lf 87421443301523) (lf 6420169582758764707864) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543129) (lf 137997836812296) (lf 4362543129) (lf 4362543129)) (node (lf 1990885) (lf 10402725976) (lf 1990885) (lf 1990885)) (node (lf 3506497) (lf 8707755005684329529380) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 100066027552796) (lf 1368227) (lf 1368227)) (node (lf 127008023044231) (lf 137998642249748) (lf 127008023044231) (lf 127008023044231)) (node (lf 17114718439) (lf 936825694213242892) (lf 17114718439) (lf 17114718439))) (node (node (lf 15944059559941) (lf 864785697394393132) (lf 15944059559941) (lf 15944059559941)) (node (lf 11068262641749675245580) (lf 105564659515436) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712273) (lf 2097403) (lf 1712273) (lf 1712273)) (node (lf 140753999134904) (lf 7305649325995941199894) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 792713258540826760) (lf 7822122127965194256400) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460881) (lf 139650862661696) (lf 12953460881) (lf 12953460881)) (node (lf 1810643) (lf 1130512370469748792) (lf 1810643) (lf 1810643)) (node (lf 3490073) (lf 135253889826896) (lf 3490073) (lf 3490073))) (node (node (lf 7895918115861830975622) (lf 7895918115857467949080) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056381) (lf 1130494775330652172) (lf 2056381) (lf 2056381)) (node (lf 7315693637) (lf 1130538762373087342) (lf 7315693637) (lf 7315693637)) (node (lf 3244363) (lf 1153052357631524902) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 819744752043212816) (lf 11208302727) (lf 11208302727)) (node (lf 10847144912193109418018) (lf 139648446742556) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259986953) (lf 882790749182656534) (lf 57729259986953) (lf 57729259986953)) (node (lf 140753462198448) (lf 134149948997646) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 10537246853) (lf 963870381587324982) (lf 10537246853) (lf 10537246853)) (node (lf 26941189316623) (lf 7379517380278345973806) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327403610181) (lf 1071946881670430756) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445881521099733975230) (lf 135250937036836) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15944596496403) (lf 8264916043329066860560) (lf 15944596496403) (lf 15944596496403)) (node (lf 7852204053) (lf 139652339056726) (lf 7852204053) (lf 7852204053)) (node (lf 15101304989) (lf 1062957274601717828) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 17181818990) (lf 3162407) (lf 3162407))) (node (node (lf 10330428896601853558792) (lf 9371729699350954491928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575599) (lf 1098963530625744908) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 134149546344456) (lf 7047274535) (lf 7047274535)) (node (lf 3391835) (lf 1107999865461997648) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 155653) (lf 155653)) (node (lf 101715094462613) (lf 7896026202248525037592) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325175) (lf 698140415144149006) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 7305703361494888349704) (lf 7986798631) (lf 7986798631))) (node (node (lf 11208417415) (lf 963849490866397200) (lf 11208417415) (lf 11208417415)) (node (lf 15503581351) (lf 9371954881531346681884) (lf 15503581351) (lf 15503581351)) (node (lf 48933166948361) (lf 137998776336406) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986913395) (lf 7231862345302922264590) (lf 7986913395) (lf 7986913395))) (node (node (lf 17043571204107) (lf 12885450816) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026049810447) (lf 9371765740242601426990) (lf 61026049810447) (lf 61026049810447)) (node (lf 12544308434414017740820) (lf 1130500274633703462) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249067201) (lf 108862791794726) (lf 17249067201) (lf 17249067201))) (node (node (lf 5704458261) (lf 7822203192758487072784) (lf 5704458261) (lf 5704458261)) (node (lf 65424767508519) (lf 137997836312584) (lf 65424767508519) (lf 65424767508519)) (node (lf 17114603743) (lf 1107993270875504708) (lf 17114603743) (lf 17114603743)) (node (lf 3326247) (lf 747687704002871332) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 1269899) (lf 8265096191712208519192) (lf 1269899) (lf 1269899)) (node (lf 1153027620096901296) (lf 137998239465486) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315742795) (lf 140746616012808) (lf 7315742795) (lf 7315742795))) (node (node (lf 10268778631) (lf 1144003925751349272) (lf 10268778631) (lf 10268778631)) (node (lf 12416589961) (lf 7379562407478526738462) (lf 12416589961) (lf 12416589961)) (node (lf 1486246156182241290) (lf 12349300792) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 2023543) (lf 107762072190996) (lf 2023543) (lf 2023543))) (node (node (lf 96217938911367) (lf 15033172003) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715618958) (lf 8265096203806836424750) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426781003799) (lf 1130534359494672422) (lf 65426781003799) (lf 65426781003799)) (node (lf 3350935) (lf 135251742343216) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 7896107262643771342864) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 1130494775062216712) (lf 135801968320663) (lf 135801968320663)) (node (lf 843877) (lf 1130538759688732742) (lf 843877) (lf 843877)) (node (lf 3424567) (lf 9002839860469435924516) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 855771350710796430) (lf 9371720694350722990108) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125908377215173) (lf 1130500273425743892) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676909) (lf 6125057699778824273932) (lf 15906676909) (lf 15906676909))) (node (node (lf 2885804043) (lf 954852741804097566) (lf 2885804043) (lf 2885804043)) (node (lf 15772016811) (lf 9371954882630858309662) (lf 15772016811) (lf 15772016811)) (node (lf 990906280788394124) (lf 15838961772) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16577650871) (lf 90170020102166) (lf 16577650871) (lf 16577650871))) (node (node (lf 44533509398541) (lf 7084234350616960499728) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953460911) (lf 7896161326730020814902) (lf 12953460911) (lf 12953460911)) (node (lf 53332287348809) (lf 1062946279485440048) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326223) (lf 17181474884) (lf 3326223) (lf 3326223))) (node (node (lf 118208171548823) (lf 7822122132363240767512) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 1130537656016338952) (lf 12416639129) (lf 12416639129)) (node (lf 1892515) (lf 138005219033176) (lf 1892515) (lf 1892515)) (node (lf 3227973) (lf 1062939679261392932) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 6778363941) (lf 105563585773596) (lf 6778363941) (lf 6778363941)) (node (lf 1035945575395639430) (lf 1130538756333289492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17248936173) (lf 6051207674188580175886) (lf 17248936173) (lf 17248936173))) (node (node (lf 86321394720907) (lf 954857689941966892) (lf 86321394720907) (lf 86321394720907)) (node (lf 103915728511117) (lf 109962706092076) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 828752501791981604) (lf 5839167571) (lf 5839167571)) (node (lf 2056435) (lf 91270471270436) (lf 2056435) (lf 2056435))) (node (node (lf 936845489248239752) (lf 7084261372214724771856) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388627) (lf 9371954901322555981888) (lf 12282388627) (lf 12282388627)) (node (lf 1827019) (lf 1130534360702631992) (lf 1827019) (lf 1827019)) (node (lf 3522845) (lf 16509747288) (lf 3522845) (lf 3522845))) (node (node (lf 1253401) (lf 7084324427007554584600) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 891797947766325260) (lf 1466539) (lf 1466539)) (node (lf 16443613413) (lf 7305586267904576503816) (lf 16443613413) (lf 16443613413)) (node (lf 3244369) (lf 891820484265033796) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286727) (lf 3514795) (lf 286727) (lf 286727)) (node (lf 84122707067016) (lf 105563317338136) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581121) (lf 738675560569667598) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 7674728314962298044424) (lf 16040911015) (lf 16040911015))) (node (node (lf 1122313) (lf 711652308504789016) (lf 1122313) (lf 1122313)) (node (lf 100617059360903) (lf 7379472335485979164702) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874249) (lf 1130534358420930582) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443662515) (lf 9076536752677232869390) (lf 16443662515) (lf 16443662515))) (node (node (lf 25840603750411) (lf 13423108168) (lf 25840603750411) (lf 25840603750411)) (node (lf 11142328842871013457934) (lf 7896071250339426730030) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 134704470204565) (lf 891803996086911014) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105537) (lf 130853024677926) (lf 2105537) (lf 2105537))) (node (node (lf 117108257235091) (lf 7379517363785671557136) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633258007) (lf 698134917183275016) (lf 65424633258007) (lf 65424633258007)) (node (lf 17114587295) (lf 936857584546742342) (lf 17114587295) (lf 17114587295)) (node (lf 3359023) (lf 1153012775078117412) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (node (lf 156132597514252) (lf 9371954879332323426328) (lf 156132597514252) (lf 156132597514252)) (node (lf 680003) (lf 1130533258372415502) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 82472767504396) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731907717) (lf 783715955829489692) (lf 9731907717) (lf 9731907717)) (node (lf 101166211170440) (lf 9371810767442782191646) (lf 101166211170440) (lf 101166211170440)) (node (lf 14027415693) (lf 16845930564) (lf 14027415693) (lf 14027415693)) (node (lf 69826975162423) (lf 129752305074196) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 783713206245908618) (lf 17046683715) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 26941189365777) (lf 7379562420672666271798) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804653068487) (lf 1130538757541249062) (lf 135804653068487) (lf 135804653068487)) (node (lf 3358983) (lf 114361557975096) (lf 3358983) (lf 3358983))) (node (node (lf 47830836387863) (lf 123154966773776) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 882790748243132424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 843843) (lf 114359612014672) (lf 843843) (lf 843843)) (node (lf 3473723) (lf 882795692824231972) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 95667980976156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 1130511268542185492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438291503) (lf 738667310608580620) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11476787339) (lf 1008895937332641822) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416811) (lf 7895990184446622285868) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472298741900) (lf 16375832692) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 9372058511608756486326) (lf 10067050518) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 79724190736521) (lf 7895891089861657165840) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450157) (lf 109964048269376) (lf 1450157) (lf 1450157)) (node (lf 53332287332377) (lf 1098975076504469552) (lf 53332287332377) (lf 53332287332377)) (node (lf 3358995) (lf 129755660517446) (lf 3358995) (lf 3358995))) (node (node (lf 100615985488019) (lf 6346391613663047041048) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515673) (lf 698139315498287116) (lf 1515673) (lf 1515673)) (node (lf 8929278100447367282850) (lf 134150821412968) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211591) (lf 1107975676206317604) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764852231) (lf 684626310546522128) (lf 4764852231) (lf 4764852231)) (node (lf 15369281669) (lf 9371810766343270563868) (lf 15369281669) (lf 15369281669)) (node (lf 57729259987013) (lf 738675561106538518) (lf 57729259987013) (lf 57729259987013)) (node (lf 17248936113) (lf 101164599672846) (lf 17248936113) (lf 17248936113))) (node (node (lf 11610988683) (lf 11677319203) (lf 11610988683) (lf 11610988683)) (node (lf 8707655931444491223180) (lf 117659287601196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16309199059) (lf 1130512369127571492) (lf 16309199059) (lf 16309199059)) (node (lf 25502318700) (lf 108862657576996) (lf 25502318700) (lf 25502318700))) (node (node (lf 10134659219) (lf 8264852992934283558928) (lf 10134659219) (lf 10134659219)) (node (lf 3825623061) (lf 139651399532616) (lf 3825623061) (lf 3825623061)) (node (lf 2056403) (lf 1130512371275055172) (lf 2056403) (lf 2056403)) (node (lf 3490079) (lf 16509747304) (lf 3490079) (lf 3490079))) (node (node (lf 31337759301641) (lf 7895981166252251250712) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056347) (lf 137998105247756) (lf 2056347) (lf 2056347)) (node (lf 16443547813) (lf 101164197019656) (lf 16443547813) (lf 16443547813)) (node (lf 3391829) (lf 107759119564868) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3228003) (lf 548883) (lf 548883)) (node (lf 101165338624136) (lf 9371810764144247308312) (lf 101165338624136) (lf 101165338624136)) (node (lf 21475369008) (lf 792718756098211854) (lf 21475369008) (lf 21475369008)) (node (lf 1108016365720617126) (lf 7674737322161552801800) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9739988966106397196292) (lf 900809545872900120) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 7084333437505344225310) (lf 12416508069) (lf 12416508069)) (node (lf 114912455614601) (lf 11006148635) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007157) (lf 936826793724870670) (lf 2007157) (lf 2007157))) (node (node (lf 9961448974183116652550) (lf 954873077803057219) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221903) (lf 7822320302841473335342) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098995421161226388) (lf 91269867700262) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3187075) (lf 101166881374256) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235077) (lf 8264961079325340647440) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512781245968695318) (lf 698139315229851656) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 23623114840) (lf 108862053875782) (lf 23623114840) (lf 23623114840)) (node (lf 3244337) (lf 792723701350400036) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3260783) (lf 872488965) (lf 872488965)) (node (lf 990895282651873428) (lf 86871887822876) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1613893) (lf 1107970730014720014) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 101164465455116) (lf 1941613) (lf 1941613))) (node (node (lf 13490004101) (lf 954852741669879836) (lf 13490004101) (lf 13490004101)) (node (lf 3154485291) (lf 116558836432926) (lf 3154485291) (lf 3154485291)) (node (lf 15906513093) (lf 13959913552) (lf 15906513093) (lf 15906513093)) (node (lf 17114783987) (lf 6125057704176870785044) (lf 17114783987) (lf 17114783987))) (node (node (lf 9346855575561) (lf 1144030862041055267) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369121227842879504) (lf 8265006136212335362102) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 999917328870719638) (lf 891809493645049904) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227913) (lf 135252279214136) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279848181778) (lf 9371954874934276915216) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 4362543159) (lf 936833943771676680) (lf 4362543159) (lf 4362543159)) (node (lf 106994141370981130044981282) (lf 1130534362313244752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408193) (lf 1153029267752779812) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 352291) (lf 9371729701549977747484) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 85222083985428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1648386740300070958) (lf 9002749775282748817420) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 15944059559947) (lf 783720897659125804) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416805) (lf 8264961094718503436332) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712329) (lf 16846340214) (lf 1712329) (lf 1712329)) (node (lf 17248985273) (lf 6493992586751244533782) (lf 17248985273) (lf 17248985273))) (node (node (lf 114908697059465) (lf 6715317483540607893520) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460881) (lf 116561118134336) (lf 12953460881) (lf 12953460881)) (node (lf 679963) (lf 882806692436803640) (lf 679963) (lf 679963)) (node (lf 3326231) (lf 129756331606096) (lf 3326231) (lf 3326231))) (node (node (lf 118208171532423) (lf 7379409281792660979736) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 738675560435449868) (lf 1548467) (lf 1548467)) (node (lf 7047258181) (lf 1130534364192292972) (lf 7047258181) (lf 7047258181)) (node (lf 3342663) (lf 1153051257985663012) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79187223900077411688054791) (lf 711647910458277904) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 56628540203047) (lf 116558702215196) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 792718756635082774) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906513073) (lf 9530310670) (lf 15906513073) (lf 15906513073))) (node (node (lf 10537279629) (lf 12215148598) (lf 10537279629) (lf 10537279629)) (node (lf 1433647) (lf 9371900847131911159852) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 137999715991588) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 210015244697710) (lf 129753378816036) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14161207443) (lf 7379472327789397770256) (lf 14161207443) (lf 14161207443)) (node (lf 7852154901) (lf 123159530176596) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956932425629850) (lf 138001863344196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227941) (lf 135255768875116) (lf 3227941) (lf 3227941))) (node (node (lf 48929945329673) (lf 7379481339386699038744) (lf 48929945329673) (lf 48929945329673)) (node (lf 12684992669) (lf 1130533258238197772) (lf 12684992669) (lf 12684992669)) (node (lf 7449944167) (lf 9127657480) (lf 7449944167) (lf 7449944167)) (node (lf 3211609) (lf 108858631192646) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 221195) (lf 116558433779736) (lf 221195) (lf 221195)) (node (lf 9445602264933595545776) (lf 1130512367651176462) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1621353597059760200) (lf 936823495189987336) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9740205143287027277830) (lf 954852741401444376) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416508041) (lf 7379517371482252951582) (lf 12416508041) (lf 12416508041)) (node (lf 936859236700815496) (lf 16845684774) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 958549) (lf 90169885884436) (lf 958549) (lf 958549))) (node (node (lf 87420906365063) (lf 1144024264971190339) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010555477762724118670) (lf 117659421818926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106587159) (lf 137999850209318) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260675) (lf 11812012080) (lf 3260675) (lf 3260675))) (node (node (lf 954848893111279762) (lf 7822284257551779889168) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 135802102669479) (lf 16845438984) (lf 135802102669479) (lf 135802102669479)) (node (lf 140752589668572) (lf 1071965573368102982) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424565) (lf 7305739405685070168100) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 1288046537603203086) (lf 6715389547731715719196) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 11953940565910645915652) (lf 738675560972320788) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941739) (lf 9396092940) (lf 1941739) (lf 1941739))) (node (node (lf 13490135177) (lf 864777994370547742) (lf 13490135177) (lf 13490135177)) (node (lf 11745468587) (lf 8265096195010743402526) (lf 11745468587) (lf 11745468587)) (node (lf 15906611397) (lf 2056280) (lf 15906611397) (lf 15906611397)) (node (lf 17114783959) (lf 738671709728833556) (lf 17114783959) (lf 17114783959))) (node (node (lf 44531361898505) (lf 5829855753602429288464) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460911) (lf 116560447045686) (lf 12953460911) (lf 12953460911)) (node (lf 9076798001593970114710) (lf 96767425839152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 13154058308) (lf 3195149) (lf 3195149))) (node (node (lf 100615582834835) (lf 6715317487938654404632) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526455) (lf 137997836943368) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 16845176920) (lf 1876163) (lf 1876163)) (node (lf 3522881) (lf 9002902910864219226148) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400995) (lf 7822239228152575868956) (lf 1400995) (lf 1400995)) (node (lf 1035945575462789314) (lf 1130533258775068692) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911023) (lf 1062926485121859596) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740152582149) (lf 900814494413422636) (lf 24740152582149) (lf 24740152582149)) (node (lf 11068532859376786292748) (lf 7822284272944942678060) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15101206729) (lf 747687708499165220) (lf 15101206729) (lf 15101206729)) (node (lf 16510779576) (lf 738672809240461334) (lf 16510779576) (lf 16510779576))) (node (node (lf 936828446616682632) (lf 9371648630159615164432) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466419) (lf 7896161332227578953792) (lf 1466419) (lf 1466419)) (node (lf 1810635) (lf 138001058037816) (lf 1810635) (lf 1810635)) (node (lf 3375389) (lf 17181573200) (lf 3375389) (lf 3375389))) (node (node (lf 7896026205551489900690) (lf 8264852997332330070040) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564851) (lf 792718755963994124) (lf 1564851) (lf 1564851)) (node (lf 7315693605) (lf 1130538762775740532) (lf 7315693605) (lf 7315693605)) (node (lf 3293515) (lf 1062946276331159600) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355786375) (lf 900799095143686160) (lf 13355786375) (lf 13355786375)) (node (lf 10847144907794593103878) (lf 7896161312436369653788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 1130511268676403222) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857723101360) (lf 135249460641806) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 11610988677) (lf 900825489529700416) (lf 11610988677) (lf 11610988677)) (node (lf 61026184060967) (lf 100067235512366) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933972254741) (lf 1130534359360454692) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445881521099197104318) (lf 17181212708) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1677893651) (lf 9371720687753653223440) (lf 1677893651) (lf 1677893651)) (node (lf 7852040213) (lf 139653010145376) (lf 7852040213) (lf 7852040213)) (node (lf 1810645) (lf 1071964473856475204) (lf 1810645) (lf 1810645)) (node (lf 3211559) (lf 135256305746036) (lf 3211559) (lf 3211559))) (node (node (lf 10330573028832560988180) (lf 7084369463003828371480) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575583) (lf 1130537656284774412) (lf 12953575583) (lf 12953575583)) (node (lf 7986864231) (lf 135249057988616) (lf 7986864231) (lf 7986864231)) (lf 3490139))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 548869) (lf 548869)) (node (lf 101715094462601) (lf 8264961083723387158552) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819226783) (lf 1130485979371716622) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 792708307113869320) (lf 6912794663) (lf 6912794663))) (node (node (lf 13355901063) (lf 1144003925214478352) (lf 13355901063) (lf 13355901063)) (node (lf 12282290311) (lf 6420241643651337650206) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 85222218334230) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986896947) (lf 7305649321597894688782) (lf 7986896947) (lf 7986896947))) (node (node (lf 17043571204103) (lf 954868679756505152) (lf 17043571204103) (lf 17043571204103)) (node (lf 61026049777679) (lf 7379562416274619760686) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470319301) (lf 1130504672680280102) (lf 134704470319301) (lf 134704470319301)) (node (lf 17249067233) (lf 114360350015526) (lf 17249067233) (lf 17249067233))) (node (node (lf 1946329093) (lf 7895990169053459496976) (lf 1946329093) (lf 1946329093)) (node (lf 65424767508503) (lf 138004682096667) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101321375) (lf 1130538759554515012) (lf 15101321375) (lf 15101321375)) (node (lf 3375405) (lf 747687705076613156) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 1286173) (lf 9371900836136794882072) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 85221681463310) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 78074720927756) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187370119) (lf 1143997876692082712) (lf 110511187370119) (lf 110511187370119)) (node (lf 828759099600830600) (lf 105563719991326) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1925323) (lf 16845832248) (lf 1925323) (lf 1925323)) (node (lf 69826975260759) (lf 114359142055956) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6420178585566483398790) (lf 15033720928) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 9371900848231422787630) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 1098969578946330662) (lf 65426780905495) (lf 65426780905495)) (node (lf 3416479) (lf 17181311024) (lf 3416479) (lf 3416479))) (node (node (lf 17044108140563) (lf 9371846788543219826704) (lf 17044108140563) (lf 17044108140563)) (node (lf 7010591510958326464662) (lf 1130500272620437512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 140754334302278) (lf 942181) (lf 942181)) (node (lf 3506487) (lf 9076626836764408348708) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630814725) (lf 3277175) (lf 4630814725) (lf 4630814725)) (node (lf 999886538786652302) (lf 6715398554930970476572) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111478853765) (lf 828747553519894548) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941677) (lf 6789140486433576091660) (lf 1941677) (lf 1941677))) (node (node (lf 5033287691) (lf 954849988058832926) (lf 5033287691) (lf 5033287691)) (node (lf 8633859947400709554314) (lf 7084333445201925619756) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963874826322060) (lf 16846258284) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 140204310421719) (lf 91269531746326) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 44533509398537) (lf 7379382255796850196496) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879702673) (lf 8265096208204882935862) (lf 11879702673) (lf 11879702673)) (node (lf 53332287348761) (lf 1130533260654116912) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375377) (lf 114362497499206) (lf 3375377) (lf 3375377))) (node (node (lf 100615582834823) (lf 7895909108658213191704) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526425) (lf 1107970729612066824) (lf 12953526425) (lf 12953526425)) (node (lf 1990891) (lf 138004547862632) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 1107975676206186532) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 7822284264148849655836) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 140754333892628) (lf 1646665) (lf 1646665)) (node (lf 16040960209) (lf 90169483231246) (lf 16040960209) (lf 16040960209))) (node (node (lf 9731940491) (lf 954857684640227372) (lf 9731940491) (lf 9731940491)) (node (lf 130303739076749) (lf 7896107278036934131756) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151123) (lf 1130504672546062372) (lf 5839151123) (lf 5839151123)) (node (lf 2056427) (lf 96768029491236) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 7379409277394614468624) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 116561655005256) (lf 16308953267) (lf 16308953267)) (node (lf 2056415) (lf 1130537659237564472) (lf 2056415) (lf 2056415)) (node (lf 3359007) (lf 2097240) (lf 3359007) (lf 3359007))) (node (node (lf 13745439023113) (lf 7379472332187444281368) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056371) (lf 1130512367516958732) (lf 2056371) (lf 2056371)) (node (lf 15906676933) (lf 90169080578056) (lf 15906676933) (lf 15906676933)) (node (lf 3342673) (lf 1153030369411907652) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548871) (lf 3539297) (lf 548871) (lf 548871)) (node (lf 101165338640532) (lf 7822284261949826400280) (lf 101165338640532) (lf 101165338640532)) (node (lf 175926222979120) (lf 1130493675953225742) (lf 175926222979120) (lf 175926222979120)) (node (lf 16577781959) (lf 882780299661443080) (lf 16577781959) (lf 16577781959))) (node (node (lf 13745036271623) (lf 774708756306296856) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005875364007) (lf 94568603549726) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 1130537656955863062) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577880275) (lf 1153011674090078222) (lf 16577880275) (lf 16577880275))) (node (node (lf 25840603750407) (lf 13422362691) (lf 25840603750407) (lf 25840603750407)) (node (lf 97318524510375) (lf 8265006131814288850990) (lf 97318524510375) (lf 97318524510375)) (node (lf 1098999269653364932) (lf 1130512369261789222) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248821441) (lf 134151559610406) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108525670547) (lf 100065222246416) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 1130480481410842632) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843297) (lf 1130517868967493702) (lf 1843297) (lf 1843297)) (node (lf 3457327) (lf 7231916400593078714404) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (node (lf 103914386137229) (lf 6715326497336932417564) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 1071941932995690510) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 90169349013516) (lf 16040943819) (lf 16040943819))) (node (node (lf 110510650499205) (lf 10469269532) (lf 110510650499205) (lf 110510650499205)) (node (lf 101166882275464) (lf 109961766567966) (lf 101166882275464) (lf 101166882275464)) (node (lf 15906463941) (lf 13288128539) (lf 15906463941) (lf 15906463941)) (node (lf 69826975031351) (lf 134150351650836) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 783713206245908614) (lf 963886879429279828) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416622097) (lf 105565330604086) (lf 35737416622097) (lf 35737416622097)) (node (lf 122609976533143) (lf 1130504673351368752) (lf 122609976533143) (lf 122609976533143)) (node (lf 3383707) (lf 12348751928) (lf 3383707) (lf 3383707))) (node (node (lf 47832447000599) (lf 139647641436176) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 1130511267736879112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843811) (lf 138002668781648) (lf 843811) (lf 843811)) (node (lf 3506491) (lf 882795693897973796) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 1335331) (lf 7822203199355556839452) (lf 1335331) (lf 1335331)) (node (lf 56630687883271) (lf 891797948303196180) (lf 56630687883271) (lf 56630687883271)) (node (lf 13503584176538450182190) (lf 738667311682322444) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 13624270987) (lf 1144003926154002462) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964965) (lf 8264925065921484406828) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 16846323828) (lf 1712209) (lf 1712209)) (node (lf 17249001717) (lf 135249997512726) (lf 17249001717) (lf 17249001717))) (node (node (lf 97316511015053) (lf 9371630615761105649680) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751766673) (lf 7822320312737077985344) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972287513) (lf 1130537658700693552) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162391) (lf 135253218738246) (lf 3162391) (lf 3162391))) (node (node (lf 118208171532435) (lf 6420178589958019465240) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 698140415009931276) (lf 417835) (lf 417835)) (node (lf 1876069) (lf 138005084799080) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 140748495061028) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617434119) (lf 734170311808974864) (lf 2617434119) (lf 2617434119)) (node (lf 1026915284114751620) (lf 109961632350236) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1130493676490096662) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040730801) (lf 107761669537806) (lf 16040730801) (lf 16040730801))) (node (node (lf 86321394720901) (lf 11678277678) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486540) (lf 123156845821996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 137999715860516) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 114360215797796) (lf 2089087) (lf 2089087))) (node (node (lf 12013707411) (lf 9371657637358869921808) (lf 12013707411) (lf 12013707411)) (node (lf 7852204083) (lf 9371900862525073948744) (lf 7852204083) (lf 7852204083)) (node (lf 1728667) (lf 936856485035114564) (lf 1728667) (lf 1728667)) (node (lf 3522847) (lf 2097256) (lf 3522847) (lf 3522847))) (node (node (lf 48929945346057) (lf 8264916047727113371672) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150015983770) (lf 85221547245580) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15369543845) (lf 108860778528776) (lf 15369543845) (lf 15369543845)) (node (lf 3424597) (lf 140750642544708) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 237595) (lf 109961363914776) (lf 237595) (lf 237595)) (node (lf 175926222979120) (lf 882790748645785614) (lf 175926222979120) (lf 175926222979120)) (node (lf 1621353597059760200) (lf 891787498916200456) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 79791760533807327459983364) (lf 900803493190197272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11208532105) (lf 95668115193886) (lf 11208532105) (lf 11208532105)) (node (lf 114912455598217) (lf 11007123492) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852679253) (lf 1153052356020912142) (lf 7852679253) (lf 7852679253))) (node (node (lf 9961448981879765196806) (lf 963880282359513160) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 96218744414351) (lf 7896107279136445759534) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653250196) (lf 137999850078246) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195139) (lf 107763951239216) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 9371765723749927010320) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512780695877238806) (lf 1130485978969063432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 23623114832) (lf 138001997692998) (lf 23623114832) (lf 23623114832)) (node (lf 3309873) (lf 9076590807967389319204) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651873420) (lf 8264852999531353325596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940565910847266882) (lf 1130538755930636302) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7315742765) (lf 107761535320076) (lf 7315742765) (lf 7315742765))) (node (node (lf 10268844169) (lf 1144003926019784732) (lf 10268844169) (lf 10268844169)) (node (lf 3020251147) (lf 117658348077086) (lf 3020251147) (lf 3020251147)) (node (lf 14027366541) (lf 16846028880) (lf 14027366541) (lf 14027366541)) (node (lf 16577880279) (lf 6493992585651732906004) (lf 16577880279) (lf 16577880279))) (node (node (lf 26939175854093) (lf 1144030862041055299) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879702701) (lf 9371810780636921724982) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568553951382) (lf 1130512369932877872) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 17181376568) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546404981246148614) (lf 5829873772398985314328) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 1130517864806744072) (lf 3825655833) (lf 3825655833)) (node (lf 1892581) (lf 1130537660848177232) (lf 1892581) (lf 1892581)) (node (lf 3440961) (lf 891802892078989348) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 11074183301) (lf 11074183301)) (node (lf 417827) (lf 7084369465202851627036) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 137998642118676) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114718443) (lf 9076536751577721241612) (lf 17114718443) (lf 17114718443))) (node (node (lf 24740152582155) (lf 819749701120606252) (lf 24740152582155) (lf 24740152582155)) (node (lf 59926672416781) (lf 9371765739143089799212) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027399313) (lf 2097179) (lf 14027399313) (lf 14027399313)) (node (lf 17181884660) (lf 6789140491931134230550) (lf 17181884660) (lf 17181884660))) (node (node (lf 114910844559503) (lf 7084252365015470014480) (lf 114910844559503) (lf 114910844559503)) (node (lf 1581233) (lf 117660629778496) (lf 1581233) (lf 1581233)) (node (lf 190221015138330) (lf 1130511270958104632) (lf 190221015138330) (lf 190221015138330)) (node (lf 3408153) (lf 130855843250256) (lf 3408153) (lf 3408153))) (node (node (lf 118209782210711) (lf 86871619387416) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 1130493675819008012) (lf 1548459) (lf 1548459)) (node (lf 7047258149) (lf 1130537662727225452) (lf 7047258149) (lf 7047258149)) (node (lf 3162443) (lf 1153018272770555942) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597689991) (lf 774708755769425936) (lf 9597689991) (lf 9597689991)) (node (lf 56628003266567) (lf 117658213859356) (lf 56628003266567) (lf 56628003266567)) (node (lf 57730333745223) (lf 1130500273559961622) (lf 57730333745223) (lf 57730333745223)) (node (lf 17248690353) (lf 129751902421006) (lf 17248690353) (lf 17248690353))) (node (node (lf 11611021453) (lf 12214362166) (lf 11611021453) (lf 11611021453)) (node (lf 26941189349415) (lf 9371954890327439704108) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 1062939682415673380) (lf 1744981) (lf 1744981)) (node (lf 9445881521099734106334) (lf 130852890460196) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7748434236364146507923) (lf 94567664025616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825508373) (lf 139652204838996) (lf 3825508373) (lf 3825508373)) (node (lf 15101305045) (lf 107762542248004) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 17181802604) (lf 3309861) (lf 3309861))) (node (node (lf 48932092846101) (lf 95667712540696) (lf 48932092846101) (lf 48932092846101)) (node (lf 105565801250972) (lf 1071941932861472780) (lf 105565801250972) (lf 105565801250972)) (node (lf 7986815079) (lf 129751499767816) (lf 7986815079) (lf 7986815079)) (node (lf 3277145) (lf 140750776762438) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 1286299) (lf 117657945423896) (lf 1286299) (lf 1286299)) (node (lf 1153027620231151800) (lf 936833944174329870) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 197919140266056) (lf 936823496263729160) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 9740205143287027277828) (lf 954846689523949592) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12416589989) (lf 100066161770526) (lf 12416589989) (lf 12416589989)) (node (lf 114362699792520) (lf 11811553307) (lf 114362699792520) (lf 114362699792520)) (node (lf 16443662549) (lf 91269397528596) (lf 16443662549) (lf 16443662549))) (node (node (lf 96216999387271) (lf 14227767331) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715651750) (lf 123156980039726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254343) (lf 1062940781927301158) (lf 65426915254343) (lf 65426915254343)) (node (lf 3285391) (lf 129754184122416) (lf 3285391) (lf 3285391))) (node (node (lf 954846693886673028) (lf 8265006115321614434320) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802102669463) (lf 738675560167014408) (lf 135802102669463) (lf 135802102669463)) (node (lf 1153045214564942032) (lf 1130534361642156102) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506485) (lf 828752497295687716) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3162487) (lf 2483134469) (lf 2483134469)) (node (lf 157232243359766) (lf 7084324429206577840156) (lf 157232243359766) (lf 157232243359766)) (node (lf 14295834821) (lf 1130493676355878932) (lf 14295834821) (lf 14295834821)) (node (lf 15906726061) (lf 134149814779916) (lf 15906726061) (lf 15906726061))) (node (node (lf 7379382255801213173892) (lf 900806791725080606) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234443) (lf 9371900839435329765406) (lf 11611234443) (lf 11611234443)) (node (lf 14832672909) (lf 851995) (lf 14832672909) (lf 14832672909)) (node (lf 17114783927) (lf 9076536755975767752724) (lf 17114783927) (lf 17114783927))) (node (node (lf 44533509398543) (lf 6346364587667236257808) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879702673) (lf 117659958689846) (lf 11879702673) (lf 11879702673)) (node (lf 53332287348821) (lf 138000521166896) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 13154189380) (lf 3244301) (lf 3244301))) (node (node (lf 118207768879251) (lf 7084252369413516525592) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526455) (lf 1130533257969762312) (lf 12953526455) (lf 12953526455)) (node (lf 1876131) (lf 138004547862616) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 9076689887159191650340) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 8264961085922410414108) (lf 1466531) (lf 1466531)) (node (lf 963880284776317062) (lf 1071941933398343700) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17114718383) (lf 81373390077966) (lf 17114718383) (lf 17114718383))) (node (node (lf 24740957921293) (lf 900814488306475052) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292621) (lf 7896071249239915102252) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399313) (lf 1130494776941264932) (lf 14027399313) (lf 14027399313)) (node (lf 17181884600) (lf 9076536757075279380502) (lf 17181884600) (lf 17181884600))) (node (node (lf 7674638247921714299016) (lf 6346391609265000529936) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 450611) (lf 8265096213702441074752) (lf 450611) (lf 450611)) (node (lf 2056413) (lf 138001058168888) (lf 2056413) (lf 2056413)) (node (lf 3391773) (lf 852056) (lf 3391773) (lf 3391773))) (node (node (lf 7896026202252887867526) (lf 9371657641756916432920) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564843) (lf 828747552983023628) (lf 1564843) (lf 1564843)) (node (lf 7852564549) (lf 76974940848136) (lf 7852564549) (lf 7852564549)) (node (lf 3342667) (lf 140749300236336) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10134610055) (lf 10939924496) (lf 10134610055) (lf 10134610055)) (node (lf 10847144912192639614982) (lf 8265096193911231774748) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 891797948437413910) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153052362329948336) (lf 17181032462) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 11611119757) (lf 900825483422752832) (lf 11611119757) (lf 11611119757)) (node (lf 61026184060943) (lf 7822239238048180518958) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327403610133) (lf 1130537657895387172) (lf 64327403610133) (lf 64327403610133)) (node (lf 9408965512754617893054) (lf 96768163708966) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1946329107) (lf 6715398548333900709904) (lf 1946329107) (lf 1946329107)) (node (lf 1387172460663029780) (lf 8265105231896812109908) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 14832803997) (lf 1130534361507938372) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 6789149506826970382372) (lf 3227943) (lf 3227943))) (node (node (lf 10330573028832560988168) (lf 7379517368183718068248) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114341567) (lf 1107970729880502284) (lf 17114341567) (lf 17114341567)) (node (lf 7449927751) (lf 17180983304) (lf 7449927751) (lf 7449927751)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p30070 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10a40398454a1a3096c30685cca19f09fc866d01f0e61432e04c87738ee643264278732a18f20843cac8450f29431630d90c384fa430680f881c8f2321343c850bf8852114c04c90bd8f96213439850bb891a11cc5d950b99ace0ddc63147ef90961fba85bc04f08991a3e2e686e50d1e15d285ac3d10f66214e43087a88e4f214c39388050b2942ce2138438a16310a422850af909a1f2a856c5610ae61312855c25104cd42a64a68943036624f2345c6e50d15421e21385d508fe10e2842c73f0ee91a2e3458574a0c71754241861ca08305b40cd5023838a162c1264f4d8b1a102c37e4f218806408a27fc4ff0b293c762be843f09893c6637185890d961bea78bc219035608fa786c4d50d051c662cb84ff882a1096405880d0f75092611082488457085c2ca84ff0455068e1a2867a833b067400e81a2884710941e98422805f13cc01780230a6e14d430784608e2f005c38c87168623021c1884eff8b2e3b263798ec790be200a634c33920811d66403831390961d62188c4310a62183c232412f88121bfa048c5f50c3d0036031806500ce01840488143028204bc7a38e711d963c647828311062617cc00647158bae099a006cf4b001a000414990848627017c7a5825b001a00041488293074a3bb47a785d70bee3d32097c1410266018c032806100be10c41898c691cc63b1c76483110c2604bc23290670b16100c1244313886205040a1813300ca018402f87151dfe3c6c7398f070626184c85490669dff1c540a0809102660194030805f1dfe0c4c78b8f0d0c16421c84684911e053c5e02f90ab0cde39e2189c3131cd20c54786431386260c4473c4eff9cd63bfc790831b21551c560a0814301220194030805f001a000438a8f1b1ce63c1c18890671ea60e6c1d282930bea3bbc2eb861d103e1c643b9826705b23d5433986de8e2b04cc032806100be3c5c38a8f091e3a42ac73a4f1d862239d238ac4310e2a023c048813300ca018402f90631e3a39a4843812f1e06124422f81d7038a27fa78ec13300be184c78e90aba0ce184c21890a9825e075c23250639e2e0244032806120c619dc78950638622184c02f8f1da11a12448318e6e9e2f0504032805f1dfe184c84684911e3a3c5a853c4050df1142e283850b0ae942560078001212942962be84c88fef213440e471f8e3e1fdc2a950a382da077a37fc6e30dfd1c560a0806300ca018402f838121461c547318ec71d920c4483350a3870205040a1809100ca019c030805f001a00047a38e711e323c14188825b052217cc1498f4b210b3bb42eb8f4d8c3a207c38c877304ce0b6433a8f4c8e2b050c048813300ca018402f843121463c1c64d8e69193a1c54097812b0486033c8438f030922117c29584b30ae91c56851806500be050c78380611cd23c240a08eff01220bd418a8f0d210e4214248908d0cea183c78587151e21421e02f8f0908624294232860f210d42967848531210f421c78850a3870205040a1806100be419c8518f1b062239ca851c05f0702419c309814100ca0184851908509224232851c38100be419c04880611e3a0c4c1888e7920c639d278ec61308620504048805f08ca3c7429890871e494286217825900b600c284fc4eb0ae9424e8498552a13b204430e482f909a20ba84dcc31185e15d2408d099103d1c562fe800f001a1744311861d103a1c54408882f0b6a1aa432747c790021f1a84cc84f0ee51de602b819e8e4b1c943bc50978062034611280d0a12b175430e904d0875424e4119091906e1fda847c43108bd42362188460a117182c309831ea10310c48405077a0963052395c76f0b2e1cac4074767a0ee1d9a844c64906450c5e18b83eea10f17dc82850859cde3c5c1888f02a1071b8c148860d0c221bfa840c61308c141fe12d8290a0fb05b40ec50078af6401a83dc2bd066e0c8a83cc3f5046941de4308802a0eb065c0c78030a0e706340ca8030a0e30af419142358afe08d2837c57d0a2141b6307906b88621192834c4310c26119282cc21f20b1419e12d8613052141961f984208f8b1f1439fc8450e7d418e2fa9050a0af087c82b482d908a20b2830c84f0f85417e00780010bb618ec21c882d108a1f1282ec75f10091e2642a8788a0b7405440250598b02415e1f98236a0ab1f1c4008776a0a70fc481b50098b02402237cc6e30df1414600780010baa10e4827c61d209b1f0c427881ea09708841128128867b0cf481f479d8f3a212c42b5049857a0c7a823c72910b541160698635206d410e42f8850a0830fc420d503f878e106a81ec3b107ca0c9a81dc0fb046d40e612e825f07dd40de15e82ee8e5f1cbc3d08394a06b40ac20950338f6a1d7e42a875ea06340ac208479b86fe1ed442a879aa05f05e434a8512a05b10c4305808708c140ae80a87b4a053067c119502786be0e52812c3c10425408e11081c3049140862f5844ca03f21343bd412d825a0084097501d90d210443dec72b0f79406e38a88110b691e3e41e878e8f1b21843c6501982da00c2125c2210495405e2758512a02b215442950138f6640464308766a01f219c3b6c80d0ed9217e430885ea01b16d440e884d1021402e42f88610f65402610f80ff200f0fd411b47298e521d8a11ac21f032608d2802c21f0469400e10b822aa003086411f4fff817a08527fec3b9082d) (q (ReplayFast.packedGroup 6 0x1fc23adc80d0eb51c8e3d887228e8b1ec43a247398f621ce23a6c8010e991c8640087208fa720043e9475390021d4a3a4c83d0e911f5e42a87d68e3b215438e47db90c21f6a0b5c86102d501d643080748f4321843d044e9906e13a23fcc837108d1ebe42287ae8fcb21143f247ad909e1eb239ec84f0e791eae42687aa8e27213438945b5903616d23f4c8190b691f7e40b85b48fbb20542da45578ffe155a3edc7f90aad1f663fe85568faf1fec2ab44e98fd213a2252c7df09491ebe3ed84a48f5b1f6425247ab8fae12923a6c7dd09490f463d783d08e5b1eb41e8471d8f560f420b5c74d02d501d63968074802f1c7400b471b8e36005a389c713002d1c8639080168e471c8c00b5157843e458a8a9c06d22ad450e0399142875f10c41d7510988f2454a87ec43122110a4612d8290a1bf096487e50d58dca437a133c5dd04cd408e03990d4a00f08848114c6987f631a237ec21f200d05de11181768d271b9434942c784ba0b1a37bc6e30ded1bee37186fa8c671b8c37e4231843e08c2119c21f046508e610f823884df096413744f58dce18ca231c43108c50da612f8368886710cc27a42478442091a126c221049909161108244a2f3183c8bc4f19880a3c627a6c6e31e99419e0449066a2570f941ef83a888a317e4214912b08a146d60dd8030a347120c8d151b38d121b32179c5d504ff17ec129919f04fd0bb617683d705e546c6249908ca35f01f4835445f8862146422f4465886211928d6c0c30229447e022911ea35701f48d4c60b211944de2fb919f22391fde89b84528ef717e43bd87f722051d8e3b183d1101a1eba3c2c7b10f091f2e2ad85328ef7094c214877b0f9609fc22a83810a32077a3a1c8450e86044a21cc0410871430e129809105fa430a862c25305fa43128d3c1df234b00a4095412f8b1204ba8d1c04520c6413488f51518d661d568a88754a343027c8cfd0c10c3946762ea85f921e544162c091048fdb21543f6511f884e175488f519b84b60ab28ccc0650c3a45ec8c55189885246228cbc08920d146562908b688877109c21d519384a609fa8afc2530bf6457a8c8c5f908a544f61299157060e44f28c7c2f52299463609a8098a1cb021412d83a521c9462e01b81f5013546262908454a24f094c89351878bf645028c2c0cb0ae9460e041906aa30317542fa861aa2ff050404c517d8ba6440a87ac73921ea186a8bdd0f50e7114b60b481eb036d14a62968528a2f310c4043853108c520c631188138ca216d4418884f1025442e037910aa2d715f4289401180220452230c43100fa1182420c0650c0a45aa41ac847106e20d2009c5fd0c461acc4208849109e1ec440987550b6a004c0db482b909e20aa3a0c84d0e8120ce4228832a2ef0b5c2ed915a8f231e4419a5175805204c28b9c7070b0a167a3d4c8610f520f428b8c3ff0e1210828a0c2532281459e2909166a2df1ec43aa51678852181c8b3916d8706450a8b5c09f0d0a1acc8a887848a2f1b141d645158a2a156c28b515d80e645728b4c6c50a711136217844ca2cf12fc22a5165822a44443e751638afe08ca8b0c56b0aca14ca3c8c7910ef51d3e426874ea2bf0e0c13f515d8c0612fc04fc253013d456e311863a8b87170c2e28030a2b30bd4095513588520e3c88d9143097f44d43e944b1897e12c42ba45298a5215d28abc5ff08a5455635a85cca2a7019c30151518f6221228a7c84f102616d241fc84d107d11963628464a29b03240a7812aa1b3094c032809f8c0a436204ec09d0002027a8a5c427007610ea8a4c205214543263af87688f8743243e15147807642da8a2c2530c0a0e3c13f514384a6181c13f50cf84a607b41c190cf0139450617d827ca27f0bd4098513d8fa644d413e513b80a24102301c4290c06147c22a5139881644362c68248904f209c3c242e58bf60e0c88690c122610b7e17282df07dd44de83087cca26b20043c151338aca130a898c5d10c3944be39c87b10faa114a896c6090d9a171c331512b8c3a44a6857881ca24f0bf413e50b7884e177c27d843a8a7710c424990b68a7314e42b1853aa24b0224840512389d614da890c6890bd6173288fc4fd087540862179020800b018c0db8005013544761c7910c904f1ec44138618a237180c2938454a233440c033882501361cde4008736875f183c03e8462875b0eb41ee83aea21b094c886511784a60e1413f90c10c3d445633187010df5444e3bf9111908a1d0a887c01d00320762886c5fb00de09fa22ec43108b9442e129816903d20e0c13f81b70f021d4641b8750a213020c230423f84321bc4807823ea20f07142c5853683c3064c2bf851283bb078401181dca14f1afc85350f982da066226ec4dd21f1441601480eb20511e2e41e878aa20717e430e51018192040287fc6630cf90a462018407052143f62f7826ea1f710041d350f98e16168287bc16d03b543d63d88826a1e71874878c81d109a1f2c229426784a200fc16c8266a1df05b40cf50ed8e1a1a0a875c0c9025543a6064812690a70f444298850a1cf096c872c6110521168e1e484228b43168c2ac85a090cb0e54425c8650f4b212c3d24237843e08da871c3c90835438615186dca1bf13b434950dd819204a286dc25d057e00c285fc067217d43661c2827ea1af00942e650d58c0e114e2148452a1a7) (ReplayFast.packedGroup 6 0x124c7238e651d023a2474285fb0baa468c730816d22920e0413f819f09ee4252723cee510823e4c7238f8e908321048c34e478bf601ac2ea9063234609fc40e8381203e461c76a91491d6d044e0898ef290db17cc835411382260a9476c846710da3a04741806f0bf6457c1c187830fa609fc23385d51d0a124c74491891d0d21b60898ed91dca0a944368e47054a3e6c2ea85fb0152119c30e9137103a3e9c857902320da3e72723c5fb00d202f4233915f0706407c40e8e49034a07c48318e47075a3ecc2918a049c930bcc7d64e478c3a174c2ea8fb10d9e3ed2436c2a508ce124c4368f9d1f3e202c8118fa7215e207440d8fa50d9e3ea2436c5fb070621b2089c1131ccd059e857902282273b6423381131dba3b4c0b38edb204642bc40e84670b49059e15280a908ce124c8368ed682273b640b381130931391620581758b1a092a089c16702263b6477982a508ce05d47ce8f7f0bf2408c857881d098244c47d1417588ce05d4715d1351f05187e857861e82eb119c8e681751f6e408c857881d098244c47e2486d80d6464c420d01f0c3d05d623384c102ea0e147769023215e2074898881b1fa63f443678fd482eb01ac13f91930ba21e0c7dd87d32045059e1528ed9015202f4233849302ce3dfc7d08f9b00d617540ba816d03be1d0e1c0827e82eb3e842fd8eb882cf3bcc772806b02ce3eb42ea884506223f1a0b3c5fb00d63bac2ea82f3234621141c081df02da0c4475f4113854a3b6405480bd08ce3bbc0ba88411c8e059c43681131f063b7c7c0411384a6044c3a184271f5521b67258e451c92408c2ea90af0f9f20748814743818601ac8e681131f5601048dc416788ce02f442080a9017602d4436816703ee1d0c7258e451c5605b484b84be8e8704e40618e4f1f063ad403685f908a643dc3e7823b0e85393e0898eec9c8f3e747bf81131c8d21b67db8f8502263932420cfb91f0e044c727416782ce392c722806d22ba17e48118841097e395c8578e530702182440e81df103644c40168e551ca21c5e316880c82cf04e4438894d10da1c5c035811302ce05b40ef838104fe174c7de850d033d1c5e7c1806d0a3e17e42298f8b215e3e3440e86cf10363e220b3c0c300d647340898ebb007a1c5c1c0838503be3efc0b38721104a18742e98fc10d9e3ef238bc03d239a01ac061813923261df438b816703b608ec8b1411380d6030c09c9023097e1f3c1c0911103ba08ec0894175854a3b6405480bd017602d4777849302e946e68ed87c1203e1c4c8c98167212f0e040ef4175886205d48dc816d21ee077c201906b0622092c2e2912b0aca425a8dcce9d1dd23af60fb8ef082eb46e4218886f02ea076c0ef803108060c44125912b0aca03420bac86d10e2059c0b681751dd6474c75a8e2b1d7a01ac06180412379474e775886d10e201148ef8f851c9a3f0c03591d2a3bf3bac27e906f129547762e9861ca3b7010484345df8bbe10ea8ecc1af08a9475e2908e88a3ab207480f9192a3a7030c8de51d18baa21328e7c3d3076147168e28114a39b17ec3038fb89327250c0d68992a18b0bec8624117827e045a8e5c3f3200940a61fe82449db3470c8148ed89d733e6c75c8fa123463e7a814d1c320523bba8e4c36502ed471e2c08232a37b46f484351c5a2221c6a8cac57d204f14442b584c49dbf17e403680410fee421a76cd0271d8a3bb48ca8ef09daf3b7476b8ed91dbe3b4c2ea806b108918861e283ac8c3f20742d2c6210b4a187a810c50d2041470e03e908ea383163412651bf895203428ddcceb19da15d281ec4012079459e1f283b0a04f459c03c9027003a077c0ed8403009e01248dd51bd8e261f028ddc24b0ab2159426251679dde409c027804922ce02ac4d191b99cce04e4717516780f2459a8b6d04d222543068609112a2cf423c8b38fb908fe3eaa8b1c06b022644443bf9193228617ec7dc50279dde409c8b69162a36f444c2ea8045103e418421d516380f2423c8dc80bf026646dc8b1829d1d063e847ce806d0bf21f9622987cf0fca134a8b1d08f22c546e61038ee8a36f0a94774516d80f245b4777518780d6461a8d0c5fb04f9444e2ea861a822f01ac17d827d2226045a25fd023097e450a813d0271ddd0b2e165836d0e3945f637086890dbd409e813807922db423c814516788e611a47d751639cce3bb47728ee7227b01b43c25027a04e399c7798eed226b01b4841c5f92105409e03c9179204e399c7798ee51df601ac430512188020ea288fc70d0845446e0728030a233161c12551178e1e108a862c115222609f2814d0291f6e11cc7e147d58ac6144a3c2d0230c0e0bec3ea878504f9420e22990af103a187a81dc8330ca140a624484711f71409e309846290c317ec88b485588f64462427c21f205121362fd90c48873109c21c48478bf6430a422c5fb234121062ff913c907b01cc8b3483784b6420a40dc47722f920660309186902f0e14420481580ca4502406c42f2241202e0399134900310a488d47ff80e645b238ac2510e29090610c82408ffb160481d422d842e08b2114c217045110de2138436887b109c21e47fb876a409a11ec219047909e6129827888ab10a422a427d84a609f213dc25304f51efe241911e8edf1efc3b747658f7e1d923a5c7bf0e951f6640687d88fe3203440547b1901a))) (q (q (ReplayFast.packedGroup 6 0x40d4375526b8b161b140eb8536a4d30e4420992678f4a1eda317c6e70c5e15d2932c57f019e03242ba83db046d498e26a8443094149860e781d50061497e10b87d6a4bb13ac288525b85860c8a92cc4030b16075c12452578806070c12252558b16071412352538b16071412452518806074c122524fa48641742ca524da48641742cb474b8e96203a925c457093149262b585650a6d491e12092458ece1652920c3412481490e06f822ca4830a04190500da01a186a281c4e50a86140a905c0b706b2482a91fc0b706b2059291ec5ed04dd48ee35e86de864b1af42c486fa86430c941ef8320a473064c8ab523785020eb2383c7070c67197c319523583261442919c28122560c7a918c1c9042548be3de85568c671024319522da0161bc2915c0f5046548a6385859ca44f1e341845221878e4882912c4f302ed488e3869152a4430d5c88f433d87f60cf23cfc3cb0f3d48269048856a43f16142ce521d8736021483e50898206422290dc3c906a9486635f86faa42f1c743d18390a42b1c348e6517389b215e48b947b185020c7a3cfc3f3083d1e6607a90588aab0fec1a2842086ff0dfc3cc879f0f521ec42aa8502a4271a743ce521184de483e2f686dca41b1c0432f90a6a4170f3415852098fde140a390c7210fd118fe322863f0b99481e34a86e8a40b0f2c88b52038d3a1ba28b8c35122e148062b284c8a05740ac37451ff8bce11328fed0310dd147ee35281a5075947e614383a6a3ef40ac375484b90961bc2270c70b09c147d607b8164a3e715ec37e900500a203a40c58030a3e30d7c3cec79d0dd147be2778176a3db0f1c0528212a3d718d437551e989d614d28f3c0f30461479638691e289c313842d051e38796108a8f0c85b0fe216428efc3c9223d475e32380f705dd106e1fc83bf0835474e2c38f20a39b0fe41df841ea2bf101c8af51bd8de2403c12051b98302400a3cec79d06fd4636275850ea3131f64433517586860fec191516d8d5e1bc28b2c35f0f51458e2c1859ca2bf048488c5153878e0d561aa8422a26f048419151358c1e1182893c0f3046d44460d290f78d4a0eaa770c281063938062bd82369bcb021c8474de39dc2379403980711bc537967708e0100de3792770c06300ca019c77050f380ca11e4303809b217a11527c5c5e31f15431e030813b0129406603f9018a18b05b485050c18c0e09f285bcf8b0282432a0b7c16f06d1425e16383ee9d170204745508380fe45d40f1506d80721ccc3989099203e1c548d082b50e5941a601c814121963ef23c7c58b0491003604d800d01391cb62fd80652342464c1af830d861a1e3c396504f8bf640862eb861a8bbf020c8d445018a02177a7eac03b10a93f4e2fd861c9fa317ec8314fcf8a3211723c3c7a90f0e0b727e6c037090a3b6a7e5c48d0b493eb62f78fac9d73178c75c4fc78b16092a346c68d06d13f0e028842f0a1a00c407581a09f8300dc0f988549f7f14bc8354fbd8bae3e2a7ddcedd01393ee604c8edd8e6e3b727dbc5f908f600e47dac5d71f4d18c601a90be858f18c41634fb38076026a7d8c5d70bea42747c54faf806a01848c64fad80b611327d5c0350bea050c7d3d0f501313e960f3809a9f4717d48794fa180b240827cfc5e11f153e7630091268cab180440a46538ca616ac32a4f9b8bc642ca7cac601006a04d47ca45ff8bfe00d40a190be89eb129c27a4f9980fe3a3a7cbc60100ca04f47cac3071f230264866827c812f01848a990bd012d3e3e239861a8e771cec0714f8d80ee05340648e8e9f1700fc16990aa9f1301bc1c191929f0f01cc2fd85d508da43ca7c2c335218e16927c1c5590a6d3e0607b84c69dbf184c8d84edd904a169276dc4fd08753b6602385d7209e10ea4b3c4830bc642ac82a843a8fa326944a381ad12cd1c7e74185210e3e1f4276bc5d721393b561c182f29da716048024ebf808e175c75dc61b103e41848594eb9808e10ec27b819e9c5717ec7154eb78e3a1e8c1ca44cd80ca462a263c4c70aba133275ad01f1d1e450c01490969d1f181c039901f22b209f2746c6470cf91f962fc84730fc93a2e18d860d20fd3a2601881cd024d3a1e8b691da9d0b17e48784993932642c2741c071231102d605a8e669d031e2c3964e658b2a1f5c4024e6180da454c17f91649caf0d9c86a4e55858a1732729d04d0b4939460bb80309c9f148c35940b59de602d40368ed908ce420a05aceed016a01ec8344e4b87fa10823e2c5db0186010416b80e30f8a42ca724c50f033d391e0d58b3e932742443e8486d8ebe400a420c3d7046d1e16037915e822f1f6c3ae41138c1641aa05aced91dde044c05a84671d163e1c7ca913d1f72124c7d78fc3055202f405d87851dba045c3028fcd0da63f3a08bc13f00d6450408b90c50efa000c83090b71f9621043688fcc90830e3c1e189928f0b02a405e886d1d163e1c7ca82a9022e08ec1e181dc816b044c1548ed9016a119c72487851d023a1c03785fb0b4a207485791d708a91e16034878521063e0a3c2c8411f22202c72387849c93119c2498e491d023a142ea91371d1a1b4c7474e499dca21047c785d5226e3e5c723c6d31f3102d608980b51db11e160358fbf0f0a3e5a715d0c1230d02d61548467016a38ac7408e471d0d38ae71588411f22391e30f9022816b02a405e80b508ce) (ReplayFast.packedGroup 6 0x48f202ec0e11772199c02e4b8d891e121c6b9405d977201742338ca1044608945d690a117822e345cf8bb505a600fc7de84730eea2ec439f85df0e6a2e425e0ccfb00b92ee602e8223044a2ee45e090a1175b2eb4243848d1add2eb65da847f17592f065dc805d194208941108cfb171a2f045cf8bb505a63ef40a287750f2a33dc19a8b9105ea05940934cfb891e12346d44bb980ba119c6508bb91ca6123c23d8beb19f636262b985690ac215bc8dd8d891b39394e5dc8ca1171a2f045cf8d898bea175c93d8fbc977301741118225214236245d684831771362611282232142038424386711b11308e0308c2299f742041554ce587360ac265dcd6b18da33a2652c5f9217d31b60338fb6979b02640338cb080bb017465d4ba980e621325d1c0c3026e398202ecca10446089402e8ba9171a2eb48508ba3173d2ea66558ca10446087c11290a117522f5401c85a5104a1cdc93a81e503de07d45e78bcd178f016487c4ba997460504112822321423b7401a82230442003404c81e503f207bc0328ce518da4a0466e481190222f825d1cfbd213244fa02ec05d19412e56033845480bb3b745ca8cfb1ca600ec2ea84350f7e10ec27b8ca517460504006809903ca0174032821f033a310202ecba302820264033800d03ca088c112825b052a2ea4627805d1f4d2ea610f819c9747087c5e6819d03ca081404d8063179d2e5667d8b8d17522e542f985f50bee17ec5e08bc717460e7483f8e8b052a0bd45c88b9f026e0b4c7c24b9580821754111821f0c3a468c40f8b9520c242648bb4cfb8baa088c10f8fcd0c3a468c40f882520c2426439b8cfb171a2e5402091779f1610ec5cf84f700ae06827e6cfcd227f207c2d24fcd8bf617e4111822520c242643df85a5104a1cdc67d8b8d17622e8c5ca8f8b04b62e7c02b8fa7886200c267dc03b03f2003493a4c5984b2096c1544c3d8baa175c698805b19c12f862fb861c8f8b019c3e1c1f90135170e11182250b8516f63e1826681c332840708cc4812b018c0f3809481c316f42b9856124f2038239ac0c3026e038a070c0e117350946658846d198103865e887350b7a00cc0a08be1187a019c070817b184e30ac17a831b1a36181c13e8d990efa11bc84c8d7704ce016c679417b80ce174423d85f91f4d0386033842902820b5c01980c319f61f146bb805b00b233cc62c825104ce1dc43ba87770e261cfc39b80e102f602523e2c14108de1f1267dc5d108f617e487a8fae987b00cc61e814105ae365467d87330efa1e4c19a82f51f9a01646278c2b1836461c8638d0d03ce07cc306907f18fe0e6c6ac4fcd8ae615842654cfb8ba215cc11185690ac215bc11290612132099c8dd90a11ad6121c8594c3d8ae61584305908d0922132a5f9cedd1f5d2f862b9856109911f0e3bb873700191e5e85987c3013104c61128221063604c239ac3e907c244fc19182f50b7a089411087350f2e00cc61e8cfb171a013c0268be117e62f542ed83352156358e84c879299f70b5c19a8793105642648bb826719f6016c0278b9e99f72eb40268ce8987b15cc2b0927917811cd61f483e1227e0c7c19182f50b7a00cc39a8bf3187a177485587750f2a0cd41f483e124ee0c8a39ac3e907c244fc18f83230b7a089411087350f2f04cc094473580ae089411190a105ea00cc1108cfb1ac61cd47e682d7066a1e4c3cb882b0e6e45dc04a8c4b03ca079c0f98c7b1aaa417e1cd910e9f9b2f8423792848e6b089411190a10e6a02626b1c2f517ee35f416b8dc9090e3e1267dc2250446428467d8d63013a1cd6399873520c21e5419a82d717c22f342ed8fcd17d5358e11282232142358c14a905f03e607e462a505f8c462f7c6aa82d720bd358e62f81f3052a358a67dc06708ce4a149418cfb1b394a162338cfb17c94a0e16b83350f2620ac8bb8d6b19f7184c87e4c3d806615cc2b485610ade2fcc5ea8cfb02824a0c19a87930f2e20ac39b917719d2016461e9287001a0254233806725094a1e111822103ca07cc0f38ce518da4a061cd81d8a27f44fc9408c96a50b43f48dd52838be6184c6758cf300ce174423d8fa6a5034a0489f8cc917e6099c3ba879519ee0894110813118114a0694085bd227e33245f98b8d17aa177401990ab2132207c5f785f50c36123c5f552818ac215cc2de9279809e132a67bc2ff026e0cd25f9ccf724f22fca67bc2d305ae33da6a2cd4505fe0bec6914d458ae615a42b0856f18220bf484d4c2b844a088409845bd87b20fa417785730446158411285bd1a8a2f7489f8ce105b230ac265513f8ae6088c2b08225227d347e68482fb182d16f62de8573044615841128d1f05aa0b5c5ea913fa142132a6ccc225044204c482582f502663e426bdd0cd0131347e1ec83e905de238e111822511c2238c0184c2b885e238401845bd87b20fa41778223044a2fcc2de803104b233dc16988e08b7b0f641f482ef2502347c5f98225044210bc2188d7b1b32010430380730b7a33dc16985e3215630ac3b845bd8b7a09ba615d01f228209f489f8c2aa50315cc1118561044a096c018842f099549fe2ea8fa6a13b427438a527d8e2a49ee84c881f0c3149e616a8bd4a4ef04cc8255275844a088404e90c7026604a45e5527385020f041575271879a084402b82b0a4df18f432185cca4db179c2f2850ea06b)) (q (ReplayFast.packedGroup 6 0x19c5cf8ba3843e08943238100973f30f47d14815998a051c3688815097636ca40accc50c6217e403390f123011b4666284bb1b19000e0458223043e08843688815000632946ce8b9f2302175440f882520c21cdc21d8099013a13dc02f806303ca31fc0ec839b1ab207cc89d8c4e973f2e8c6624631897613046b7400384b633141118225000200cc001803b173e2e8c7308b8d010200c42178cbb05ce48f43188d80974713046b54b9f898235f25c6c4c1182d20560458cc510162e323e3c15120951b460458cc50da217ec3e38d35217e202e01d84c11a611f1e3688cc90bf6019486146d1811633146868c6d19ba19562f482e700a609ba318c5d31f45022e662805d01c2017c32a808b010201fc3e3863110161b445ec8d0d18e200d42fc80990e6242bc7418d148da3017404580810f8e331432a8631101601fc02f80e10bf6205401a8bdd17ca2f3c5cf8bf71752433c2e98bdf0da22fea40ac5fb00ba017c07080990e62407c8d0881505fa42fc69a48158bf6038485f8d9c9017017402f80e11a822fbc68d8dc9006a2ee2318cc0d0c6236523e3ccc50c5a0174045807f0102195402f80e10cce202c5d187c7102a0bd460680e100ba017c32a808b010201fc3e38bcb17de2f645cf85f923421a2480f8bfb103a47725e5c05d00be038401a80990e62407c02e808b0102017c66091a119352e8e02e808b01020094013808d198a17342f482aa901733143338609101636545f28d0d18fe36346d18035091a35ec88e480b973e00d45d18c0d1a36321c4058dd0974711ec7dc4b9f97de2f3c5ec8bff08f6202a40ac08b198a199c046822119051f1e6ca8be51b1a00d42468fb881171954662808b1b2a306c5f28bf30c6312346c68487096a35aa045c05d00be0384045847b0bf218c42fc847b179644bc5e847178baa42ca045c05d00be03846a08bef184e00d460680990e62407c0458c87010a346c145c6071029022e6628d41184e2fbc02e8c0d1746372431680e100be00d404c8731215e0a2c2f48655004e02340d288010116374430690d10e2e0bd435a86628e2f303402f803501321cc43a091ac8517195402e805f01c233145cf8c2f01321ccc84c828b1b2a34d43e3871519d50a2e0708b9f198a19546178ca500ba0234155828b010a038402f8b9f198a195461780990e6242bc3999099004a35046798bef184e321c7c590b7174620046bb85e11b92374438b8dcc985f31546068d9517ca12346c686671b11303623d84791b752e3662a8d351a8235242fa90be8cab0174046808905560174041808900be33146068667096a19546a48d311a0630546a08bdd090e3e5232acb8d0caa30bc6138c1123a2305a32acbd10e621cdc80f882519b2206432a8dc899b3346c69191811a112e3666284b5171a30ce6bb84851b753036046805d01120f8404183e9063a03840af8d4d181a33ec6d6848b1b75303604180870112017c6068bef190e309c68d8e5319b130360448083181a0094662862d0bd2009c30585cd0106021c044805f1aa230446028bcb0bf600d404c87310e6e407c412911d0c3630d42e98689186535460448bd10e62407c8c38c9a97a33ebc5e84d4d80ba020c0448087004a33146818c151a822f7463a8d390bf600d42468f971f5e352439987310e6e18b43059061203e20948ed911d1a62354440691dd1a993ede68882fb183d004600881b69f6b072c1074fab8a1a06827d3c1f510a9336601a8faf018633643984f858446089412d808900613b5e86590aa9d0f07b404e4d6380ca026268fc60119ef11fc7434cd984a61d0480f827d04f204442d681b10e2532d624685fb1f692eb65d6927f1add325e8098412990705940964c559a8211ec69a4c47891a175c7d54c2b8f161ee2606cd45130515262a481ad190530267de8d63066917fe23a85fe8f230bf43c88f9c976b07bc29090f281c301746508bd1026e0504604807717350176070805d0ce23362128c25119550f6623685f9222501762b9856100ba0f6412d8cf70989238e76b8fbc8e6b0f140e586c507550f6639a8bb50e6a0f64825473f8926177a1ecc7351942017462383d907d20ba462a873f0f8e02ec2ef47c78ae615a42b0856f17ca0b4c8dd473f815a238a39acc55188e32d402e8ca1192e30ac606803f05a6394c7de87750eee1cfc3e3873523b6347a39ac7351836013c2e191b09ca7309c17d8d1a981b337417d8c0c9857328464b83e107d20c7462a83d9188e0ba402e8c2b0b8a234c1698ceb236242b2615ccb51942325c0a283e107d20c7462a805d044608946158e5299ef088c112842f009e00c264bc3e107d20c7462a8cb500ba32845f28bd9179604fc17d84310446089464b85c30062423405d8878992f02b44c14c55996a017465083e904460f841128c55192e0c7467b8bd9179604fc17d88ef1ca7260c056803099ef15cc62a8cb500ba32842b084c519ee05141118225009e00c448680bb10fd325e62a83d907d2311c1748cb500ba32842b9856117a213141118225009e00c467b8c970176412a64bc8dd05a6325a67bc47308e236ea5dac3e907c22ed262ac5730ac210bc2624c47844a088c85090ac985710c46584bd58e7a038a5e0cc5503f2311a5dcc099219a3e7202ec05d19812ed618f8c2a976342140714b9f807200d45ea4b9180ae) (ReplayFast.packedGroup 6 0x30e62b584c2986b0d0478a4c33887e1452617c6b90d861732613c6590cba173227ec46d09f904c62398130984717ec8984c1f843e49923e1c0650f851f1623c87c48b7b00fc2de4967808e259a60dc4731f45305e2fc8f8e982b11fc7154c1189060bca606c46d2339301600d910490330cec40c4c038ba62f825ffc4eb2469003601a800c97f70d4c8eb44cd891e1332022c0451db52fde035914082d7086c0b544e9885a13a23d7c42b0f5d1eb621587ac894b10ac252474d88561d323d5c42b0f552f0619b8bc097e7011c7cd4bef80e643025f5c485228d1406022850097cb182c7df4bdf840a48725eec3f5224d2006038880097b30ff488c47fd843e1ff25e8c3f304692f3e02d90de9797404442f8bca979b0ff49294bcb8de2400435281a50a6d2f062048661050a41225dcd005046e032483a4bad90a22174808885f0f7a090437982ff0829060e0c1900297470a0487d4b9f8d721b0c9374b9b8af213642cd4b8d8662103a486d01110be40041c386f090ab0fd48f94819850a1974824481581ea48e23fbc65f0e023d323e8cbed17d615d23e4c38b0f511c460d690008b3f161c388859e8f8f165439ccec70de11c962008ee08da3163420586fa8d13070c20183a68c630f7c1e9834d0c8e0bba2e1c08121cd15be2c082368ad3102432f86f88ac31aec8aa4549881616347a686fb0cb6455225ec40b238112be25784bd0ae913f601d85d510aa17e42ea91030076207c40e9061215e10ec2a18b9485cf00e42eb885484a301948d04225a0c23ae20f1c07902da080c0ef413180e63e8a070c43f094102a68cf827c812b0e0c13f405d80fe078a001c0031736025466280a90142119c098805d0b8612ec260908d01c236446c6847d1ad503860708d7308e235ba070c46b08d236a2054c0950262028405d8224812b331409880951746017204ac0a9198a0fa42b483e10ade0b9c02e80e100fa01ec03b8079063a14d427e82511a8234d463a8d3d012a14844d2425185ce017407083e100f60fa403b831d09fa01f42b4856f00f214d466282211ca6025412880a50fa1094663882fb1809025612884b5012a11cc2448d9089fb01f42b4856f00f214d41108981130e2584052854912810b9e0988ba3198908961118225121a244401841318032012402e40959f6e34e2013c02721ad022e0c481851275000e662808b0006025424684870c610256001808b198a130461940039982022c6628095000600ec31840038116025436880950006022c662813105ce017c04184bb1a72158468842e78262025466282e70cce344403284fd0bf61a246cc8561983e04ec6bd881889fb33143338d3885cf04c42ea8435012a022c17387251a71014e02982aa85cf13f46a282e700c215842b9c13b013115863988737203e20948d08cd885cf30441738065109913f6046810320960b9c09981510bea34440328bac826302540018431011602247c280510ae604cc650813b0262412c6014131826204cc044813b05ce15842fa8825236e1cdc27e81850136412c6114131811204c43928d390276307a392c4bb198915ce045800308623e1402885d5012a331439c857318a646043338c5e8ae7000c0458095198a15cc399906117951a263338cc48ae710c47c280510baa1ce40448099013a01840fa8c23026215868c082e78ae615a42b0856f21361f1c6d940958006022c17387250032015402880530fee20543448131012a17542d287398442207c41290610e6e10ec04c809d00c607940c28c3920be2f0204ac22119d2312c2eb8d7d0bea186c412873706ee027404a8d5503ca417c63d46898032015440a805300a210c4662873919d2312c60b85d700c2026439b88250c360df42fb85f51b0236143448d7c8e73006440a908704421f248308739103e026404e911300c2018c0f285f7180a30d41d2910e8d1318b434485e521a120561108133028e04f486e8c148fef1c9400c87f70266051c09e90768fef022c392805105ce1fdc04c809d00ca31040fa8d148fef022c392805300a2015400f82e700061cdc41287f7102a019465a48158e6e20943999061086233146848cd9188218b430585012226349c2fb85e51a561a242e647f799d233743e6c5d51fa51c9617380030862022c6628223044a3e1426087250f9a1fdc04c87330e62418480f8b9f210e33a46848259103200c40418b8c8fef088c112805f00ca00c412c8cdc8f9b000c2188f85011a09841554725998a087c1128133028e040440a9055173d0b9e04587251989000e0458cc500061fdc17387258076130465546d18c623312173ccc5043e08943e68bb90da204cc25d810117960b2417387c90e4a3bba368cbb9194a1b425e5c7170c612ee60a38bb90e662f325dcd0611772421c6554bb9898233123e6ccc500320154028805301e21f3483087171ad618c4674880b828e31b23e6c80b0446088439987cd0132026c09d81e5196217e422a85192096076c60181e71809202e112822100ce01940308d0d18360c6c09347f7998a34d403387f7101602643999061173f12ec2608d39210e34c240accc505920b9c38a8ce08fef019c662880b0266331410f82250fee12ec08084c11a720b241738d31210e33843e487258e4a1c523fbc0551a6230f42fc87f72165000e0458cc5000604cc40a8d351a92)))) (q (q (q (ReplayFast.packedGroup 6 0xfcc20f840b0b1a09241cf8f951c8a3d3410f86e302e60fbc06682df04620c948a442c780360b1a959c20704914ac600d80190251049e0148023024d4abe12f802d004a076c1d852ad805604a20b9c1730d231a441b452ab879a084a94fc58103224a7a18cc1bd0631407680e916ca5530ed4818d03124054a9e0d98864a54b07248d3c07704253a0610b91a71d0208a26a6c3f51a994a8e9018b7494ff060453f519d880246727ebc3071fad4a862919000a53f03ec1194ba386ca2e8a94dc6b725354a7635b86c10c7d4a6e360926ea5330bdc1c8468f8c1e1a3a281c1850a05394e3b587a51ca5499e15a871c9c970fcc7254c4b8c8e312a2d1c3570b45394e1af83b71ca52e8e1e18ba2847f10041408ba3047e0ea2860d0c114410e4e1af841324ce0e4a64dc3b519354a5e3249268a52b09ac174529387821a22948d1270ed14a3e7749111a222400a946c26b05d94a2e13582a88be31a842f85289879a0aba943c02b004a049a942c029004604aa941c6bd22454a061db8394a2e30fc48b8527f8c6a0bb293cd1b906be1d8a93bd12708253ae61b383a8866f0cdc14084011d7149a619b82810802412278ace351e5a051478a479d86be1e727e0c5d11f8146ce36f91b30dc135ee90e86f28f3b0ed493441b9a022217c6bd41b58d3a06143ce400b8372002c0da51c1a0061ba40bc91c094ff061453f5047a20a411c90152758b16448a932c3bb1f4646e2913c26901620ac290ec86310d2313e8938c4ea43309ac35143cf8d8a1b7a185c3cf06ba0c2a900c26901fa0bb281fc3fd207d47e60d78864a3e70d941d551db90a21d7480183750dd1475e35291d187860ea28d6c2d10f51107615491ad055d0c567a683151c890ef61fc83bd08393ebe2018fae9d030ddc1b68e8105b50dc61b882daa36b46d439251c18d2a405a8dbc35723bd46d61f28ba2a35f0d5c88fc3bd223d39563808e5486330d945d140cd863203328d3c75d0ec21ea43c591a6a35b013491e430b875209c418551a7879e0dac16d48658d5e21948b651a182fe061c39143a187420c7286ac3670d3e4352187c30f22554676808885f1b1a0f946bd5177a022217c8aad001228f148c3784d0389aa340a8a0d06f0ad63c7289dc6950db5449e3af901520060dec37445f1889217c2888c37d0dd1443e35086e0a20b062480150d7a1ae490a879c7b5082541163af90152089439e0258198a08b08b482286ea9adf217c6b7485390a61ba286fc6a10b9943762b2824a9d2b04f46f54e5b9d2a396c09a8e1ca1af40cc5c650cf921a1eca865c8510dd1430e16180eb237d43060d781ab158142ce3248103064142b6275906f887e41ba6cecd9d0de5427e275857d087e143a84dc1d3039a00c21c6c6f1071a4002844c57d213d42162058d26858f006409540cd819a0b1a63fcc7f017d42062798574a0ef1dac18981fc9b1b404442f8d8ca0e3101490c505f8d2a1b8282ac6a50a7939862018e60a01b0f446584acf959e4034587504ba05610521e8c76d07a1403e168871ca01b0cbc1968ae09a63217c37842dd9a620b72390c27504e61c827e6c2b505b53efe3828e549f6f162c1264faf8b16075c1264d359a6a490a31ec6570c793e8e8198412904320b44104f9b80ee01ec18e441f87fa107a11fc6a5034a08fa7cbc56501d2034263fc07918fd1ca606987289f2b092403f824a9f1f158c1244f8ba1d609127c2c049017d3b86431916c9b2345b40d98d908e531ca41164edb80f2077a75cc2bd063a412408186490fdb3ae412047578fda1d5a763c2b1055201ec8734eb9a01e1bca730c1d323f1395635f86d09ca706ac1ca4e2b905e20a26e8c6a90d5a40326e6c3b9082537260ea824682eb163420581749b770d04719463d8c7a13d26d9c6a51b5b192437a4da98c8e0bb22a4cf4d0cae1522184c27102060c226d1c07700fe08326cecc4f10d1366612086f10de6400408186a50c92069419091250a7136560e484590a71364680790009b1b1bc488890009b133eb46c2c55b0ad6132a6c0c75f066235f63da84149af71bcc84482409aef411c1164d738ab248026b7c6a50de10e2610c90110f1a0e243d44d6b8c9219f26acc85110ba35564868c4e9aa307048da4d4d81fe08c26a4c701214d35160dd91ee9a831a540f0c4eb03c134f61ae87a89a7334d48014cfb824a33ea69ad0470dd134c63c587609a5704b43808e7e9a4f092c0648ca49a470bc433982e89a3716347904d15882a0ad491387b299bb33743b44d11819a3292686c6bf0dbd342681984149a0710fc2634cc5a026090241bc0bd034a08420bac837010205d2643c6d10d7e321a1f4c3e507ae0fa46624cfb824600c2679ca07169606b45514ceb85020ea2097c6bd025d30e62be843f1872143a1c4c309071208f2674d243208e1baa670d011048133763af924299b30a0c0928320999301542504cc5a07239541f74acf865e0cc45674cc1828638ca65dc40920e132d62178431093132c608582409957325c78b4ca58492092c650c07f0255326e809840e990f163420586d10492092c35e807f234d320e01481de98ff01dc25e4c7b894246bc24c4c75887e130a638c58d08161bfa62fc32f08292ee62bf8bb898ab0b0427a4c5382f21a546194c4f8f7a104a625c3f501fe0bba620c65f067619ea61ec1b32001) (ReplayFast.packedGroup 6 0x374a603c5e90cf9114e188920e886f1b9c371806f1f120e0c7ce85f304f24c0c6e540c1a612407c15182a1052e1b9c1f186e307ce34bc2d2881f20c203041d384530bf6461c6a386e50ace1b8c2b68c79180e321403b8d65192210dc640853500e61b347ce8609191910de373857107da159c2af82590862183c34784fb0bd217b463e8c8b086e323a6b2cc850ace15b4352838522ba14dc13d8c8105fa044c6464d4780de3e2488e827d1f3a35946b482f52609114e14b8c9c81830a5c2d2881f20c203042f985fb1c924c02060c29705420a8c9848d2f203e1b943718d470182464c1c0811108a6408e3078c138a621b32229d0af203e3e748c9838104fa0bd437286e308a61b3430490231b3d114e37386e30a32115498941118546329c984901f013e3352060cd47052e4c2485780c108a6343a060c2970546341c6a382a1261234bc2d288232122207c8308741009a0f8c1f3825926220ea472485b70182310c0888d0b092614ec27b8de50a32345c0fb85528223468c68b40c18c163494218807903c6080c83e926108ae08ec06080bf0266046460982ff0221392614b8431009a1b9c372855f0ada096427d85cd1a1617b469485011886080c0b68e48a62310c4373857107da159c2af82590c1e1a3c27d8d170bd217b46858d21086e34a26a3cd4706224c42989d3051b3d4c4614b930e9a8f0a5c6a3930f996601cc64e4d47852e0a8c6a3930f1939483e15184310dce1b9412c860b241e1732987cca7070a3352986c07902aa125409680bf24a637926a3c3e707c60a5c15183a905424c24697901f0dce0fac3718d47063a4c34987918705fa4c2c618530f8dce1b8c60982ff26163492986c27b15f6304c24a80bb1a2604fc4bf4d47852e4c2480f8d4704f632726a3c29705420a8c9848d2f0dce1b8c17a8d471a5a0bf46ed930b8c16198a6a3c297193a0a5c15082a3261234bc17e82f507ce0f8c1d48079107e351c05e80bb08621b9c37286e304b204ac010851908ae1acc2e686630d0a17b46ec4d47852e0a8c1f383e307522ce2697d01f07c60f9c6828d2f0bf61e1463b8d470752354c1c2809f228634dc69f930b1a66124c59c530b809a468c84a8c4509ee080c8774d478b4a207c83090af0dce15c41f685670abe096469f90231a6e10c4307868f09f617a42f68d331a8e10dc6a75309903a4c1e2d28cc2a60b182433144fb8dce1b9412c842f0bde173221bc5d909f610da981c2f50cc54c062fc85fb1a1d4bfe6df84b51b554bf668b8d3f230e309297dcd971af211bc5de4d838baa174c6c152f980e602a297bc04d05514bd62e88826a5e70b5485552f1904e461a977c06b05f602a2976c06d23214bae16a8ae49c9b0b5472652e987e608c2973c60d055502a62fd80a886030d7c20783010f650e861f283a0884b1654212841288430fc41a884209fe302dc7f852e58b0e0ff412452e383563c5c1db90768ee70b543b952e181ea131a8bfc03522fd4b7e01c8098a5bb018c04d50d38c0e434a684cd0920054b6e29f8594a5b348b420a52d78ad6157428752d58afa143a969c1ab2489432680190c9200147e61af91f8a5a3165c4018805101e217c80a87bd0de21ba420992cf8d4a1a541d986dca59b102437c5209a4061a7490452cb879a1b8291ac57f24691f1601c87c4980b087c602431987820c626a2c18d1a892f960438be4a25f01cc897477b80e61dea76cc5fb1db13ad603f8eb49d1301fc7445271816249c2464c8c90a8e222a964d2c9169e153450552c98aa2152c5074ec99d921652962ca491c72383e707847f1c414b060e591689f470f4c1d54e959f4608b26f8c10b248d261e17f824092c3261c4b049a58c2617324a6c75d0ebe40444028241027e165a4a3c94d128e151c4d24de19d2a37c46f081471ce5466e2b5855d0a251ce639c859697db09645f6494d8aa225327f4c09303fd3f962438fe8949329247f6846f1fe92fb612e82ea949311ec2438fe4947f3eb4263494d8a8a2532001c635000528ee5248a3f065e28ea524c331065a2922425cd9317da2eec6df92c11b790e5e425839696bb466c507854716b9466e2a6853f1421416e82d86e899834b146604ff186b2058a43cc25923350a9e12c82a690ef3fc443c832b10ed3fc6198832f11a503c60788030930f25fc61e89869be33a5409d813f1be13c6e638840b22f20922728c3d30dfd0a9e12d82a69a2b0cac68a4e399fe23fe423d8e1c9c4f0ecc2094ddf9c4e377c78d8e38841308241038e509e3704d46f84ddf827204f46ef4e279ce6389c0a18de09d2b39ac74a8f1aa48b491480052c780de0252962d2c51c7205046f852c5828a051c6ef4cc19e3633046f552c3865a2c327c9c0f50add396672c82d91f251d9e2cb876704814b0601a814102f54afe64b82409907156c0bb40218042320a95ec02300320682180c2190601437e34f90dea5770884093824ca4ff41cc10a43918ebe405411686eb01a649fa16fc2df1c950c0680887a10f5208f41808390a087410c37552b986be499a95bc1c7051a0eb2860c193047133ce8608cf297ff15fc5ff477381361dcc855512b87860a048958724a56b17a41375097979e09bc2f484c2824f05cc1f7405d824e017220fc02906ca425a186c2b506190e8e07c819104610e7e942869082e70e8c0b942df8da2)) (q (ReplayFast.packedGroup 6 0x2ebc2fd85d51f0e2ecc22f800100d62e4c18883a917920e1430c80c1179217542fd86e5103e2074830901f107e09ec17a801b0a321acc5dd868509062f1421d85ed0c09006e04385d501820f6c2af9087176e055c6f2914d046e04ac233801b0052008421d821509ee068222fc0c11f0e2ecc2fd86e50dc6117c40e901f013e464c5e483812045117e2ea80958bf61862019c2e10066019c6068cac80670b84653800504b200cc6858065012a21842478d74812b35b437286e31b0e169c298860f22f2173c36684670e8500ce65380050baa121c01987ff012a418440f861d1fa64c041888d2c812b329c01984870baa025439b88251fa61e0204acca70066121c40b80951a521404621409580ca117c04a48178baa121c8a584f7000a329c019805702da1e04032809503ca067a3ffc4870baa17dc30e881f103a418480f90d90f0334a45f58d16806717b424385d50dce1b9412c8033086217342f9861d103e41848a5860589ee1a8a019c4870baa00ec6878fd3104a1cdc0198d928b4f1b9c2b883ed0ace157c6c38d6d08621a3a22fc1f903e6315a171c05b1f550b860608781055d09be1708bce8067123c3e1400581822c040028bab1a0e357c63c80650bf600cc6b4826f05c6355c88988250e6e02540f78d5c85c703045d58d5f04de0194373857107da159c2af8259085e17bc3478d5b1d0a03045d58d5f04de17ec2d38d6708be0b8c8988d608b4f17ec8ee445f8ace0964217855f0dce15c41f685ef0d1e356c5c88c49006e2ed46ae426f890e11ec6ab8d5b0c1e13ea019c0c1000a2eac683806518f2357c88e8783203e1cdc40e803304de123c6ae426f9806359c5c88c49006e3e92019cb01000a357c6838c79223a407c40e85fb05c6324c6b040059602030400280330b4e347464480650c0a43640f687830e6e1e046bc803b0136119c97d845f069a48f41378dcf0b6e3f3c40b445f8032015c62d845f22151e061a68bce8b4f2c040028033069a169c2d2848d090e2f3c6b886771b15169e40e8825203e1cdc86c8c7300c607b404a8bcf1a1504466c98d751b82182c27d403381822ef45d28b97223a407c40e87810ff20e142fd80c10c32169c35985231775001658080c1000a00cc5de8ba5172e2f242fd87850c1e407c27d881d175e418c5dd403388621b9c2b883ed0ace157c12c80331a3a31cc696806303da183c34784fb0bda342c69480951a2e0444399403380ca00cc2f9860f1ba632443c281ed0f06407c39b881d17ee123c6e24095890e3eca019c06508621b9c372825909f617342e785ed00661ffc2fd8065012a187463e8c8f190a044440f47ff806632246bc8dcf03da00ec04d87331b7a04468308bea806700cc6bc84851b7900ce24784871ae900161f383e3074e030401984fb0222378c3ff8005177a2e9476a8bae800b1ffc0028c068fff1b943718c891922320463e93010d9a146422a912907b100161c181ed000a1ffc3c28d96800b1b9437187810f061d4439b80050136146401d86cd1b0d301e68e8c731a1e342c0f685d51fa900ce0608de3160217cc0198d1d174a31cc687847b196e301c3984cb783da11ec006809b17b600dc1708c43172234a48ee881d180f42bc7418d16806717cc0608de3160200cc3048dd3179232446d2847b0f0a07b43c1901f0e6e20745fbc00d0136477460080371bba0b845c88c64806717cc0608de3160218540198383172e3224640847b1d0a301a019c5f32326407c40e803317ed324e2e8861897ef17cc0608d9717ee47746d386cf1b412fde5d9848f1b2500ce2f99193203e20743c187370b6e0304603834d0066324c5de847717ed324e060847b179e4bea019c0c10b4a2ef40f6809b006609ba603cb97191211ec8ee8c930d9e323a5fbcdbd08f62eea580c0c1055d04460888bbb1b2611bc6ba411182222ebc23c8d6c822311ac2428bb281830a5c15082a30182119c661811117ee44d45804827904e35d423f8daa96030f9c1f183a707d61b942b386e30ada4c0429a84530d9a182418f8c13180e34dc6878c811b3e364c1c182fd09122c046c784d90a8a2c0a603c47708e6345c97f92f5180d304e6ae84771ab5301e03987ff18ee3e746464bf78222330c06082a3052e301c980846708a62fdc6c98fad1ab6343c6408da50a46442c628850d0db9301e08880c108ce159c2b685372385209e24184891ae110de65e8489196d044621b80c108ce04448bc843119860a8c15082970dce1b9412c86dd0bda17342f9860b104e120c65648279a2e34fc6ae8dc51b8235d41c282fd0baa209c13d443787d60a8408884fb0c1601342f783db086e3a341374111854203040888cc297ef11dc2398d171aba371497f807325ea027a088c453022213ea229c45308da11dc6ba44539b26120c6b64111809a0fac1ed85b70222364c24184891ada363c21bc4b5096e0bbc137411188ee32f2060c0c1022210dc6cb411181824c2480f82971a3a0a846a190af0dc601cc5f7914321a63e7417a8381022214648968dca886f0304984901f0546357c14b8d1d0542350c21b8c890dca1b8c2298c2905f601ac5fb8279013e17cc1c08c131ba5114e14b82a1054603046a184312612407c6af8d1d086e322402686e707d615c41f6856707c6157c12c8453063e372c986860105fa09ec60383850d1e) (ReplayFast.packedGroup 6 0x3f1e37386e30c1a0c6c3314db9800a2e8416a8bbe9b6336e46d84fb3a24a3f5a6b8c0051ae23ecc67c4d7185aa0b4c5fa4827800a0fac1ed82e9098235fa1f3ccc31f8e336c00283e71dde35c43328db50bea209c75f43e79f8e336c656866520190826217804907ce15b40a680c9041202fa806cccb1fc217d423f8ebe9fc3001464c4fd786523f5600282aa9f9f02fc95990e89f8f157c2b884c28bb7176c02382d521393ece16b8bd688a3147c228481ba252206a7d5c1591f093e9609b8c089f3300141544f91809601e410180be9f0f207c7e94ed7845a1d7c4a68d7c9acb0eec6b24ed598be404c6584c0985a63022078c42f01ce03c2766c42f01de446a072c0e503313b2e5ae8b5f16c6150c50945278a4e3d22749c33108293a1609092569cbb133c968486d90da2012646d01110be400464686f09c970eec2094e49880e44da712c6c51ac5386e92384ff05fe3b22709c58b17ed37ce2c286f69bc70d2481f4ddd9d263f5c7f04ddb87f60ce48244dd587e20cf26e9c70d0dbd373e10c900c934b1c3433f49118e1a392a217c42f134a24426e0c3570cf536fe39386ea9b73001477782d51a7535fe1f58d7e9b6f13940c292088aab1c342aa4da782423eba6cfc0b72511360e7098d831c35363e08187ec97ef04845fb4d8ba0861bca6c3c0d302c1360e2368e249aff00141754d7985ae08b26bbc00507d60f6c19c82ea9adb04847224d65992e1c426b1c3c3246d357e1ff87050f3d351e2a381ad24890c8e20483229a5f06149714d298d3a3aba191c65f0645342e2c080f50471341e2059252999316049154cb78816329265ad03320053286081823c991b069435285389913201463ed015240531e619c905298cf1a8c3704c438f023b3241dc3fd1f8d1d1641d84318e8a0452217cc43086211dc633842f1e7d31ce1e680be886310bc63384311e71319e621846b090610c47a54c618b0e15ec2ce4c5b880e494a626c5592009310e7af842f188611b479e4c4388623d22618c2d31cb929265248c1988f23062612c46b08ee384260cc4851e71301e79e8f4908de37ca5fbc40704952fae23e846b1c292f8e12a82570e392ed634a81791a712e760698b019aee1baa4d2c4d51969009e013812a90c3012466447738bba1dca425c061027a123404c481780c6205a421d01f215e47648c9482180ce00e476b4817807207b404d455587e615523ffc5db08711c7e38f8f5f1ea211cc7a447818f023b2c2918f4e8f03148428f8ece8e871774979471f8e3e3d4c23b8f468e3f12242388f4a8e2f011c21d468f9042456a302c6110db917b67418c7885c317ec0a382e08b4f01940544501828201947c8401ba24a006a27dc1f10e3d117e354914e886b42ec5db847b1b1d030609f898280671acc311903b1085006e337801a800b00140198467224a13ea019c0c10066330c22f85a4818332b4060800504b210d227dc0c1196510d62f78cb302af1b9c3728431134903060608b9d198611ec2d2847b0bf2019c87841118dca1b8c30883a50d99025602b90ee800b3274002803381822e72010cbb709122eea002ccc30042407c40e800508f64c1a002c021203e20743c187370efa418466185fb000a1b9404a8033086a17bc0ab86a30a1a1b5427d8dab0222123404844fb899a319a0abc6191f96055a04ac095006700cc37285ed0d4613dc36a8d8b0baa121c8a54095812a17442d2848f096a36fa019c5fb1b061862010c0651986001414f8021091e121c23d803282af17442e98dd7096a36da019cd3f1f3a0442010ccc3000a00840ab86d51b1600ec0194157998600840ab84fb00ca001414f8cc30042328c412873722fe20748578f9d230e17ec8c9838104a20bd46bf8c1917c60324280911d18fa01fc2d38d6d21a63a3c28c81332292026401b8c4c8b4f1b9c371930a8a0335fc37386e3260a361a27dccc30042055c22fc03b07db207c1c2d0610e2d055e6c18fd28067175437285ed0d4613dc21d904d1fa50086002829f194601946618f9d004200cc6da814702ad0b8630d917b1ac5055e0328f9d230e30c42f7842f0bf6464c373857107da159c2af825905c2376c3478d9f1dba45fc04e8bf90caa3754611881d215e434c0d78c8d00fe055a170c0651f3a461c61884fb0d4a447430a8c8d0106055c5fc8edd22fd055e0328655019237548508c2302da20946308737006e0262019ccc30b4a330c00285fb00ca464c8c3802109f618240ab825105ea3b74170911d0702207485790d3006614646618005053e321497e829f0182159c1f1807f210645241c281331a4e33021c2c099006e315a170c06522fe0e0461b8db91802051c04c809d006e079463286551eea308c40e90af21a614640d78c9100fe428a0abc4fb0c12182c8c38c1d1b4a363c88e814719023b7403f806522fe02645f3803701924314628402180ca3e74661918709f6094417a9307104a1cdc8bf80210c1618240ab8c1d1b4a2f9c88e815101923284640415789f6330c2fd918700ca3e74983881d104a1cdc8bf80210c12182c85791930702001406086670066461c6e2884b184a44740a880c91f323212019d0d30a3217ec74184cd221232446328c3700fe4522010c4b717f1006e37383eb07c61b8c30585df063a198a002ccc3194e001406083e307ce0abc1708033174a))) (q (q (ReplayFast.packedGroup 6 0x336c00d80c082b302fc02582388037001436a86d306663f5c104801b180234b43f28d008037006c199832907d60f8c18f80050bee186440f8159213209cc66f41598bee0fac19483db000a0ba403e83330036207c40e9099203e44743388d7102b20e2c7de90ab17f200047ce438b84a6001467e8cff05fa188c34288d5229d082603e83cd1f5505660028c8b19f2081c7de8fab17e9030601081d90012336c0ac86d5066603042299301000a08246768619103e42647de84b717cd0826229804f26020ca400285710ace157c2b6847719de345c30c881f103a426480f8fbd17de4bf43e882f500ee17fa0acc02103b2002466d9301000a159c1f1856d0daa1b4c19985330412207c40e9099203e42bc0ac8bc91a5a34046e28da5230e2fbc8a18fbd1d0630dc17a8381180232440aa8d2700b905667eb856d0ace14cc0028209103e207484c901f071633b46878fbd230e44745f38c1d190205640248077040e02fa1c5d0af203e0ca4400838b1a2e4bf46428155040e3ad21c5c0050a3e180c869805f079a337c7d582739f7a2f6a0ecccdb000a1b4c14e912503b22e845e48bb30bae17dc06091031776207428f90af2161076689281d919b61b4c0028c9919aa32cc65e85d7221244a45f040c181822eca0ecc48f08f6364a060c477177500866518cdb0cee002666d8cc300121b54199400984e6336c06080211986117c64e8065076600140048fd3103e20744129099203e1cdc12886d31a022e2c01c871501360d7c93387a3072a07bc6e24009998603040108c9d1f0e07640048cc3018232742fd825307ce453a0ecc021121d002666d8009018207640108cc304e6117c64e838b0bf60ecc37186850d52187440e86d50792407c5c48dd916a609441818419a16a10421f3ccdb001203040ec8021198609cc64e83e70766001437185dd055610645a984110f6a4054315834d15d118ae31b86ea8bbb17ec002861d103a209480f873704a2192c15d8db519fa2e1c01c884b0e59117e1398cc30042336c00480c103b2001422f8cfd1a4a175c032827e88bf09cc661802119b600142ee806508be09ec3698d008bbb030464e445f8bea00140329193203e2074601827b0daa33fa13dc5d704fd09ce21783e71986008466d8009018207641d98005174e2edc5d28bc317422e1420c82530bf6175c8108131103e20745d990612132407c41783071726020c2ee80d30192053c3ba800f000201bc38a8b9722f22f24139827b0606117c17a90e903ae118c2e28bf31d1201545d7445f8dc62cec596864b0822453c3d986870f5109ce007825304e60d7c315845f0c9d18ae31586230f0d1dd60028ba10bf6408440f90990bba020c2eb918f015117760028ba1171e099c3398bbe87cf00241f344358bae0c1e183806b01510f9e1528ca2804300240108d431b5e36f424582a51779008600483e7054a00821f3c3e71a7507663368d431a7607641f3c4891a7d07663368d43000a338c2eb8d050bf6159c1f186d50da618746a78d53103a407c1be911d188a31dc0b682051faa01e41e1877b03b234dc2ef824a866700142eb85d319fd08267e9861d0bee34b2010c021091a123c6d540c18012336c060866d1945030600482991a8634ec6a580c11a6e001467185d7053a306c0338ba68183352c6a185f50182096c0ab82091a66179c33e4209800a3afc67140c1853244946a18d3b08e634da004ccdb07ce10d4060863509821994104829d0ae2159c2af856d00122fc45f484890fa1002600287ed00123bbc2ee8cf4801300fc16983331b5e34740a282fd0f220cd40048bd50f250cce1d98c9d1f7a1dd43ca82d305fa40d419947ed800a372c67e8d250bae1f967de85fb24f508261f380c10982336c33280051932332c6618fb117a503061f38435018230a43f2829d04111f96027856707c64acc05f824b0652209c0a68d7115c9082606083e7086a0824194882707d60f8c37187e505ea0c7c18e86490206177c3f682d51b8e366c69085d725f11fb657487ed15191f961f38435041230a4060804f0652209c6368c2d18422f5c3f282fb227a2b2416a8d9a8fcb04fc68e8d0f00da1f92636c5710abe17fc2644c2da5d630b2614c0c107ce10d4104807b00ee02846058c21027e268a610cdaf1a26175c97740c187ce10d4194882707d60f8c636807b00fa01dc6cb831d0142308417d8acb018236c2610cc29184211cc60e4d979a3a343c2398d1298db1c7c5ebd1a9065219f22ffc56707c605347e742098652209c0028eef19ea08242eec48919dd08262b68571000a159c2af8cf5041246ec67c85d106520a7466f92ef181e177c33e4209800a3bbc2398cf90ba2305c40e90af25da303c03b82091ae20534064829d1d1e337a104c0770ae2157c46e8209099110d619483e719b600147d98bd70bfe10d47778cf519f22e84676848d0ba2305c33e881d055642bc9768fc7181d10d62ee84350b4a207c40e9099215e1c54000803923222eca410c5f9204117766d78dc7177a365c0a385dd08ea20822ffcbd70652209c260866518da36bc5de8bf11b2e17fc6e54c6d886a2b925ebc00518da13043328db91dde2e846768bd70bfe33f26dcc2d317e22fa45c7880b17cd31b619480051b6236e40a3900d19f2371c6368d9aa01b36e40a3800505aa33d467680670fc9) (ReplayFast.packedGroup 6 0xc1c62c86751ddd22de6f586f58cea377a327c25b003e009412c864f05b23b946f38eef00d602fc24b8ef31de23044775464f84b6007c0128df71e163d5405f806b092e3da47b08c111e8110d609986f5027204dc09a825b003e009412c84351dce3b946f38eef017e19d43378ef308ce3bd43278ef6886b0b6412d801f004a096418380bf05590c1e12d846718b210d47858f691eaa175c183866f1ee110d633a86691e0e3d4c21a8f568deb100c200928704b6007c01282591cce39a416c82d31cee39ac33a866910f239d47398e79017e175c68f81311cde124c738436b970a037c1d9825b04be1a24099825917122e3c0d2820317260ea4352836b0dea1afc45b46f59152086412d825d20021da43b688670dea192493388ad17160c9a1b5c36d06d63a725c9cb8f034a22a410c81330802400494388ad0ed2042c15a871d06da397a5c7c8a9076604cc12d825f04b243ec94388ad02160ad4733836b1b9d2e2e01292ac9713096412d83b305592e161d98b8501a60ecc12d825f0d1204cc012825900560de45c38de7026a04a47334b8784b6097c2c091c7046e080c1e983a6970b034c2df85cb24721a8c12d825f04b23be416c82d31ee63c8c2c091c70cea08dc7ac83d302860e9c1018dfa96df0fe45a9c3f320712a3644480df111d29261af92808dff197c37f499394924b145f58c251c15243e64b900091ab101c88c48558a8a21162688598904f101c09082448eeb163465b46618d761984966474b880e1dd2208c32b082114c6381853082931d2c0a4442f823210ba3f6c3f30af638043f69004901b092c7ca85708d9313cc0e785368d8f1b2436383949003151c2ca47eda5ca01445ec42dd81be0b7492147e5a3ee10523e8c0df1b0208b2393c72724051d163a286508f8b35bc3d947a3996a104a3cbc75f202a47023c9c513178e143a3c8d01120011e1e2c486f68eeb161c88c842f04911c5e83b90008dcb1d7c80a9003205e1ba2354c0b7042914c62bd921e816702cc0538030848717540728eea80bb0174121850b095204aa172c5d105ca211413f8ec51df60e0403c816d03c61dec2988eec8d1700ec24080650f2d038e16b80e280a30324028842e8ae7092c1e9823683cf01842b9400983ce0022343c083211d19b68c390cd218d18fe345850b0d4504f67ad8e7d027a37f2315c70b0d01110e22180fb0989181604d917b180510be21790188c0710bc93f45ff885e437a2fbc42f213517b62178d508bcb10bc94d45cf885e4a722e6c42f19f50fa621783e88a9310bc2a44571885e2ee22b0c42f0ac115b62178b9e8a5710bc42a4521885e18fa28fc42f184d13f62178c2e895f10bc9304455885e41ca228c42f24dd10de217907487cf10bc86d43a5885e43421cac42f0b9900c62178030871717ec03280390716464c1ca83b701350e562eb90f4871717ec2eb919e8413423c297852b095d055e032906d003504462c486bd0ded039603e91b0818304f485f406d828e3eea02fcc19184a37ba010c4e52411001601091250009002601c92dc800b10bc1ca83e702ae008412d8cc30012001437385710dca159c2af856d018246ec2fc80e5022218442e6880d0b9e08248818059103a42bc7418b9508aa31bc5d0805f00da43941d2816d0406303c67d907c822315b42b880050ace157c8dd80e519ce1b9436e85eb1f421a8c61f84f703ee264c2a940e5800a146428f85211a02044463740c1885e330c2eb80090042055c37286e704b60f9c07285eb0b9a3e843088395018211442ff8d5a818303046b440e5885e002401083e704b61b9c37280e50bce18142e640e5801203946b083791bad03960048cc30bae00841ca83e702ae0e2c10485f92206016440f881d104a4264857873704ce3a0c653842f04b60de43e28bfd191e2f14042816d040600c407280be872b0f9c004800519de35741bb8c571f420e521f3c1570042330c1f38d75224a001467785d70c06364a1f3c1570042330c0048cdb086e3f8465683e71ab617e42eb84fd2206468c5d5881f103a312422990af0bd90f9e2eb837907ce18ac27e8da10bee1792315c5d71766180e881881f0bef41845f943e787ce32ca2f2c81f17c21b3c6d243e786ee0de42eb86e50bf2440c40f881d20c242bc38b8e8309ee17dc63186cf0d460a6c2f283e68bef31ac229c16d0406012c1124437a24a00821f3cc5d188a31942fb85da82af0024661802102ae1a5400283e7072a33ba1f3c1570d2a001423b912507ce33b20abc25b086e35746098d670906055c2f58d56886f10dc23b8005224a114c6d08ced1f4217fe1bb8c50886f370c21b912508a510de0028cef1f420ddc62b402180120014156855f0ae2336c2ff86770ce60d341ac862b0012330c21b802109920f6c2af8049200a4402010c0210c0518ae66d8cc30bfe10dc336862a8c9f1744183462b800a326464e8ccb086a302a21bc677086d180e6358c9d194e0b9466345ff80123e622eec7bd08bf0ed420940218096080c01043e7872a11dc1c543959aba0de46e1427384e6329a1c5cda106f2356a199c3b9195509ce1bc8cce841300141048ce719fe0dec61f4209a1720de41be8c4883b329cc8238b6e81830014680837718c9008603c8359017d002666181d900420ca40028009011a0aaa00dc06525bd00260ec80210012)) (q (ReplayFast.packedGroup 6 0xf2462c400384ba097c1f88bed00060fba172c25b003e009412c83cd05c91b2e0c48888897f1c3c25f46a987e20d443238bec8c9f21bc0ed88808b93060445a459b8e1631822afc01f005a067c2df85cb0d46225448981851a51145e38584bf89b2168202fc05f180d11963af9015224e4a3a21cc3b506d50ec612d825f22410ebe1e686a8854f02dc15343a78766096c12f83b510f640040d283a7075a101435286f1110d0dae1c890f2860f02d410842f3a02a1d7c89391111f510b9605f82aa83af096c12f840303ae1b141d841db83b6480a156c5770b3509ee0d6871684f3072c28b422585a60b620edc85d026b1ef472541298652316204fc5892505009e09a809f0d2a0f0c0138133003e00b412c802b025202f413c81010b02076c12183d3044a067c21f918c8487096c12f86c50751076e099801f0056096401383c3013e09e4080802d004a04d409480bd0486076c1838403043e1a540128259005604ac652856720721b841178c590cee02d41bc837d1d45090e09983c3013e096412d825f074e43ec201824284f338bc1bc8e34825304d41e1813304b6007c012825f005602fc34481290786097c12d809f026a04cc00f8025017e1a2413c825d04b610041a0831c84f309640998243a50e090c460810b11dd090e73683791ccd04d61e18878813f0f0c12d8259055a027c1c0802707860dac09a813307a616fc00f80250b9602fc121820f1f420bcc3514243813e04cc00f8025017e009c1e1813507a6096410182251c6a38a41bb8e2e844b007c0158ed30201027e099813508020f0c1c0840318b221e405e8467250e096c12c809f1e023b947848e6906ee169474f881d048642bc24992ed1e09027e099813508020f0c1c0840310f2119c943809f0926089425f8f4a844b17ec2d2881d203e450c8c9806b1ce1027e1c083c3026a100c200813309ba21e405e8467250e027c2fd85a5103a407c8c9806b20a239ba04fc01f005a09641c08f311ebe3bcc73a8f3f0abe01ac112877d013e09e47b6810b0d8a2324466424388ce0ebc0358243093219d413d82e4875f096c00f802d04b23b947848f03044a44fa121c5c504b217ec8c9901f103a186c810824285e7096c00f8025005602fc11a8203020238b47188e3b1c6e01bc6088e3c84f701ac13d42e584b609647748ee51de6399c77a806b05c904d61b583c3004e04cc12d801f04be00ac1d38135020238d412c8e2f003e21e41bb8e29040643e209ac25b0786097c1d383a9004e04cc2df825d0b960e0410f86c50d7e316443c832908720fbc351846505e604d41d742f384b609642af82f31e023b941bb8e9e8abf3cc477983771d550ebe046825b04be0e9c0d283a90d4a04cc00f8025017e0ebc344855f0e3e133c0a587470e9240443dc8415200222ea2b7d001119d157e48d92d911f90bce2fd84f708ce10fc2af909505e5157e7948eeb06ee3a92232c4f704b6007c012822f040614347188e3b1c7a02fc71b85fb08ce4254608443984b6007c01282590abe0f6c64c8c9d198640142eb85fb040602fc233827f20a24c3c2498cac86d70f0c0138133003e097412f8259005638fc6668f33199e3be4080813508723c8c232825b1e1e100c200928706d639ea21cc02b003e0f0c09980271c7e040466782591df23ccc666825d04be0e041a08439080611961f7822f06ee3aba21cc25b1e1e096477c92871cf601ac7b585d70bf6475430c436b90ee0bec47542d9911e06044554135843e2dba013c43911de1194013843906d6037c0998259065a15bc722813505b2042c46042d981a60b6473582a50de904d6722840501a6096c012802d04be0ea41d38e6d0d9604d408581db1bda2e1c454456f804a00ac095446588720dac06f802701a604cc232823b250e17241e9856f02160f0c736456f8ade22b22e4c4390266119411d928706d6009c1e18e6d0216037c456821f0c9e17242af8b5288cb10e41b580df004e034c099802b08ca230465285591162193e06990570b93240c198892b04b6097c20787b310be475c378446587a6100c2b788a888730d04200836b004e034c12d825d04b210e418f866707863c5216cce6705b239da1b5c3c3004e04cc18388d306d6100c45c9287021639b21b5c25b004e3c0412c8ee904be0e041d483a706d61dc484c901f103e450c795917908ce413c798436b807e1c54798430786823162013c8e10766034c00f802d04b20dac01384650b920b6426a84c7087e0c1c0cd8a8d1d7a3a722e4c0d3003e00b426a84c7087e0c1c0cd8a8d1d5a07dc7b044658266007c01280bf10f110e621a8ef505a63c7a21ac2d905ae3b9a183c01f005a1604427402787020dac18384350266007c01280bf076617242e285bf0b9609640158c59068219a433984650872009c733446582660094015812b1ce910e623381330bae193c40f906108720de41bb84648c9f186c2fa8f7a88cb16fc00f802d0b9611940cf86a31d5d1196012802b087e04ac737443586d60ecc21a825b04be0e9c3278143099e0ea406985c5004a09646f38de9198219a46fc8df50bae04c42328dee8c9f0ecc43c80dd0266007c01280bf08ce0ecc12d8025005a096462c86751e0e3bbc7a985d70bf63aec79d877b09263d1a183c3b301a604cc00f802504b2040c09c8137026a193c31a88b7017e) (ReplayFast.packedGroup 6 0x176e02385db1eb630547b645db82ce37f42ed8e4100d600fc7a7842f1ef23e743be90990e8612ec7ba45db8bc60976169813701860972170c42f1ef1059e7b681671e86178c01c80650bf6121c2ed884d05c2181e7ba8f790517199c7ad41678072019401f8f4f1eda175c0b38f9d230e3de473e85df08ce12441708f5a82cf00e43be909902a33ef43a1807f9c8213047ba403f80e63db42eb815102ce37f401c82e1007e01fc7ad41679eda054437d8f5b05163ef40b3877082a305447b6428b9eda01fc0a8c4771ec901fe720860700e61c1c6fe80390e2e407c14582511cfa0bd40a880c9025601fc7678843225e026a38bc5d7103a186a383c5d70f9e1bfe80f8f8d230e39f237dc607227a39f47b685d7182e238c40e8f8d1c81081e03e832904c209c42498f6d017e175c42682a9040e01bc76741f583ea3d9237ac5d5054a0a8414d8f351df63c4496383771fa23b3c36dceb108a6207a36ac1f503de3ac40288ece86cf1ae41b383aa8963087c2c484eb09622ffa364c4eb24d51b1e19d903686970d2c8fa45c58b8a46e2354c18900411a2e32d90a68d131c046a483c50d7e195c32d85ff0db507ae3d987b520221d7c80081eb200519d626d92e08c8315f438b44438b02110a139c2731fc117862e8915a87430f741d045cb80ca45fa2e4c3b723f116fe2fa8c9284bf0d4c12f458586ae1bd213cc3c504f115be2c586c88abf102437f4095840a02522a4c47325d90ec61ef83b088cb0f6c6bf443d8c823152217c4952355094e1298720883f088c20f4393876a0e4a01fc03f216d0fae2c68f1a87d30d5c87143cf878a0f3a1d8c3eb07d10e9e380854886d7162436386fa860f1ecc725430387fe1c1419242f3a21a10bc72242e9857a312a12fc0f71b51000e12f86a90005007e19487471d2e0bec7ed40038006097c12c832905d22fb417683f51206034c19488b1003e3a5410b80d304b60964116875d0eca2174374836f06f21ea417b8ee4803f145c4588259003d0ba6481863505d1007e4788439003e23a2174c3291159000e174890304be096c6ed800305e635da174c25f065222ac174832904b20daa179c66519b50ba619488b107ea0b465f6863520690896112841284bf0ca48ef825e854f090417f86f284bf009446d425d807e2ec48554243993630f20ebc719082a04e466241298662037c6dd400387f60ce4001402d871e39a200fc8b1003e00b409481e5077606040cc83c31d4504a60eb82e91162096412e824304be11943da812884bf13ac00f802d07660f1420988810332222c45287b30d2a405c2ac8bca8487027c20281a50396090c44583b3121d09760eb825b04be097435f8405255e0f141d4425d83ae22c490e825d114a233c1e282d10826105489383290ed220141208597054e04fc1d342d1919e09643d987b50f7640443af90150fe215bc12090032222165c0d2810302f2133c183425d9162075c90e82e9042e096c12e825f04b21bc437986a502521ecc3da90110ebe40548939003045a444437486eb02f20dd406985850f520f1416883a9075a0ec41798f7f07a60694691830320022a1a094c413082a0ecc09441d785d222c400f802d0abe100c0eb8199087a16142df86a524ca229490e86f08b8b1d7c40288008b7f096c12f8e27075116163da87bb0ebe1fc48dc822d1142034c2ca85970a8a133c8a08894887b1afc2e542f18a8a1652174c8b105d200b400f81a1208e0bc421e455f84b6097c949443da4ca2272178d04704b6097c1e682f1224e0ed43b4880511f209e4344892f118a16542a29001106e244a178c41304b211943da42e98a2e22c4823893285cb0bc433a82e885b3161438342258f66404442f887a80571c2c5cd4025804a0f3462c402584b6007c012802d04b200ac172843d18b204040cc82250daa1b4c43c82ab017e119c16c8eaf1d563a747588e290bc220447cf42d985b20cc4437818110e50896016801f0332096477e8f271d660894721443d85ca096c00f802d04b204cc0cc855f1dfa3c4c7938eb305b2172402182d305aa13dc7218f77097613047ae8f450bc61a2c21e8dff0f82053480f8f6f230e39fa2afc2e5005a007c0cc85bf04b6096436a8c5905560ecc1e180bb0e0217142e4844d0abe3aac75284831d5117162e2802509b615f480b84630e3e245c44a891b23f223ca43cc8791e451b5636a8c5890f30b94016801f03323a8412c837d1dcd1f263af91b88c9f0b3c3e442e585ca193c2bf888718b20ecc81a863510f1221e4438517124d221e454888f110e22b6375885d0f7a104c455c3b318b122a612d825907760aac05d8413206a1eec3f8888711ba22262a88594910f096407a86a3886a38bc16a8e328c9f0b9462c83b3078600b400f819f0d46332432746a38d461a740ed8f230662223a351c25911f223945c6835f066240d43d98c9f1dce0b3c3d441b586be06d22e5c25b04be10148e842e598b216fc2e586a30daa221c172846709ee10fc12d82591dfa3c4c7b78ed91e89221e07a85bf0b961a8c27b825922ae143477e8e431ede3c9c7b38f4505a6259a440d02b082521ee12090b30de521e612d801f004a096415580bf0e2e10fc96b4877a4921322365c54d0b2917262e486cb113917260c285c88f731c3490d47478c92377417f82fd1d211c5e26a8c748deb))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe6c5f282911d16092a021c03709223d6c7b2825b08ce00240fc806d1e4a0a4c77d83791efa19a47ba85bd0b4a39044128737102e3b3c0b68fc2806f00dc1d980091f421b7201bc0091f423df42e98f35006e3bec12c8fad09ee0a7c15182951eca3c946fe8f11091e01947e9884d103a208c4128f79203e424439b91870b9639f472085df00a21b543c08552806f3cd40218f11053a37f401c82991e4a00dc0048f6500ba3b3c03181ef20d21dcc03f405d84b601640b68bdf040a02141cd81df0062162c02e8509224a14ca02ec059180a4102021cf35006e00247d08f7d0ba633442fd803f1e4a0a946fe803900ca3d947e9827f103e20744129099203e1cdc38a827d01360dcc15a81ef1d6d00de01b8f11007e3c9415281f51bf900de14e8dfd08f60392004c0091e4a017479a80431eda0024792805d1e6a01847b280371bfa123c75885d701224664788409180123c9402e807385323cd2030c5fb05323c4202eceb100ba0ddc77d405d9eda3d9401b8dfd091e00247928eb105263c4476e84cc80870a7c77d4037806e010c77d405ba24a3c42021c0091e4a3ac415283771e6900de00482a11e4900267b680431e9e17e400485191eca11dc30f90b08013010c7a7803700123bec0308e7d1eda3d9423b805b05460a5c79a8f11107a1694767881d01760a5c05e8eb51e21016e0218f4f1eda3d9423b85f9006e002477d85ef04b2018473e8eb119a2334c66a8fad09ee15f402d851305461a5479a81f709f63b3c14b8f1100e6211c7bc809100ba27d417b836d10a5017603b80b700ba070c09640918d3e147a02dc0091df63eb401b850721c1010e01b80091df617bc0308e7d1eda3ac46698cd50e7e124c29d8f7900863d6c7b2848923863d9427b851905463cd40fb90930121010e2f7853b092601dc02d815509560a8c05f91c3041e14bc275850b22d500de0308e7d1eda3ac46fe8037008604ec7a781f51e2237f47b6814701c602743058f78828f37f47888065028e3db209dcdfd00863c440328f6d1d6200dc23d813b028f3d6c0a38fb882773db423d813b1d6200dc7b68fa71ec904ee7b68eb1006e010c788809d1ef217443338f74813b17ec03282fd109a14042e8807e80873db4758809d1eea174409d8f790bea010c7a7847b00ce186c412873723163d92021cf6d02763de42fa809d1eea17440048efb00c239f4758861302ae038c30d8f5b104a1cdc021413b813a3dd47b680091df6018473e8eb10c1a0a5479a81f31f823d3c0ab813b01c7124487e409d9eda027439b8825096a3f2c7ad409d9eda002477d8eb1029e010e2468147013a07cc14a8f348013018473e8f6d1d62010c07180091eea179c0a8881f21323ef42608e4082a337f47b681e702a23d3a0f3c03f1e223db413083290c26055c10486130102096c745831b0c5a0ac41cc906b0cc619941b540099bfa00fc7888f6d0086098419487430eee426439b881f02a23d3c3098157204200242fa8ecf1ef23394745415788ce43f20a8c47b1041038e01f8f111eda054484c881f01c6081c7a740e381023b7a030cf6d01c63bec2eb815700c237f424984971e9e3d6c2a49129182d01860ab846701c63bec7b6806120d2079c03f42099ef217d4810415781c63bec01f8f111d62010c0ab8f750e86426440f8f6d01ca081e2eb85f90c31079e7b680e31df63ac402187430eee1cdc0f381f5891e3d920abc0e31df63db42eb84c104ba3902072d1251e9d038e0818f6d1d62038c01e80371c8237f414b8f1105f6461c3c1901f0fa620740728f4f0a9212dc7ad40e382ae37f414b81571bfa040c7b68f1105f6461c3be8783203e1cf43e9881d01ca3d3c2a48f5b096a12dc7ba8e41026e030c07140e59eda0ca46698cd501ca01f4249860b1ef20c8415181f50b7e08247ba41f59e6a3c447588ecf075a07a41c1820f13e5055e7b68eb103ea025e0ab8467012e059e7a78491027701b47ad409782ae119c8638731215e04ec0bd80970a92181a0abd0c70e6242bc3368f11027644947a7817b0a923dd40a7c4b51eb5030623a80c08263055c72081311bfa176c03b803f1e4a053c02a85fb0bae186c40e901f1f1a3d3c24980bf054a3cd41bb8f8902cd04c60ab8e41007e3c940a784c11eea175c0818cd10072123461185a7103e207417a9099203e1c54167872d02623d3c04190ea82af040c01f8cd1040e37f4032848d0286311c0ab42078bae00fc792807702a6081c7a7847305a63d9405e82a51e6a20f41bb8ecf1d6205b43bd42d3809e00fc79280bf054a3cd47b2883d06ee059a103c04f007e3c940a980770bae124c05f82a51e6a3d942448377258e059e75882031d9d00fe01f8f4f02ce37f41698f431eda0cd473e873f1ef20bf41038133029a3024720420785a63d0c0b38dfd007e3d3c19a8e7d0e7e3de42178f5b1eda013c10385db89123d9219ac2d31e863db42178f5b05f6461c7d2813f0efe39043ca84c1066a0b547ba442f9eda17ec2eb842f25e239f2217c1671bfa00fc7a782d31e86013c249807d06520984138815518e60aa2169c42f05a63d6a217c5db1cfa00fc7a7842f1ef2177c2338f6d0bf63afa217c601085e3afc7b6442f88fe3db2169c04702ce37f401f8f4f085e3db47bc82d30e2a426440f91810977120c7b242d385aa0b4c7ba84bb1c81) (ReplayFast.packedGroup 6 0x3b32078c00301e104f600186028277000c2ff4131800617da092c0030bd9039600185e481c7000c2e740c380061732060c003074d02a60018570813b000c2b0409b800615b204cc0030a41025e001851e812b000c27e4091800612ba044c00308a90216001845080ff000c21b4073800614aa038c003072900c6001803080db01bc8a2406b8c6a35aa033c6410ad641ba013c23104660f4c2ac8248804b1af4638400380ce000c013802518b20fd41d982d080cf16144814003804e477c4588903004e096400184150f6a0e4401380248007009c00182c90049009e1ac802680cb3c5c8098ffc8057160c015402786ae009a031d1e1240500e61af871c804f240c1a6834110fe009c03182591dfa096c789832900ce3cdc03282a511a6235c6ff8f6f04ea00e42eb927c80cf0de4825406580c6096477e826504b63c4c194824f082e1ed480a8f6f0dd21bac2fd86190d3218dc40f886b229d018e28b892712060ca438c887f0e020ca412d824f04b2134403280271256105482587e50f66176442f80630de218dc47a886b1ba232fc784864f1de5019643f84d10e020ca412782c90fca105482587b31256018e42f85d90de61bc42fe862322b61a14414882b2036207c215842d0c2e32fc3ed40618b0e48a202ed01110be40048fd86f080b717fc023c57f086e405a022c6810c5a1a0a021c70b22c501060928123006217dc5d1403f868200ee97b82ae801b05a40348712801301a406191c480033db40048f43097600046fe80091e8600ec021800c806b3134124400d8b4a3db2000cf6d00123d0c02d8f111eca3f4401a80011eb612547a78f6d00b63c442fd80471e4a00247a1881d008a1bfc0208e40800300047ba80471e4a016c788803f1df63db42fd80091e8633dc00640019eda016c78885fb008e3c9401a80091e86175430d92ef103e207473e906100ee1ffc7208f8d029a03247a784951eb6421c00091590151016e7b680091e86169440f9061052e2fcc77d404580123d0c7b685d5103e418421d84f7103a42bc01a84951eca3d3c0228e831d623b3c101845302da1de477d40479eda00247a186f51ec9010e1f68f6c806b00247a180351bfa00ec7b683ed00123d0c7b685d5220618747a78f6d0bf6016a01acf6d00863d3c01a8f1100123d0c14b829d1df63cd402383d906ee1b6a023cecf00e23db40048c0d1e85010e01a805a806f0d949124035806e3dd47b680091e86175401a8efb05423c940218f4f17523de41458f6d0bf600247a185d5182e207467b86ff1c81010e01a8efb05423c9402380431cf9011e0048f431eda175460a806b1eb621341704043806a3bec1508f251eda17ec0048f430baa177c7bc884d00023aea01bc0351df609647b685fb00123d0c2ea861b103e2074830901f0ffe390415082a31e4a3cd48c387851cfa3b3c0288eb10f7e3d9201acf6d006e207c01a40379eda00247a18047070900d600487cd1e85003632a8e4080133db40218efb001a37f401b84971eb63d9423380351e9e17e4004805d103a42bc74185491d9e39f40988f1104b60a6c0288f2511c6390202ec0431df6175c01b8467006a440c7a74043806e00346fe800900863df42868b91201202f40ce4043806e119c01a8f4f0bf23d940218ecf10363a0a021c00d1bfa010c14b8f10808700346fe8037001205b410180431efa174c03c8467006a1dec7a740438a1a1de201ac00d1bfa124c01b8f6c801b00347b6401b811a127a006c01b1e2200347a7803708ce023401a8f5b00863bec03082950102021479a8e7d027a3b3c2a490bd1d0d010e00d8f11001a3d3c2fc8039018239f4040804310163c9201ac03708ce002425b84b51eca39047ba80351df616f40f28066806b12cc25b8037087e006c788808d00120164030829500460214109884f0335006e01b8467001217ec01a801b0e661cc484c90af087e017424884b7096a3d947a78e411eea3a0c1338ecf012a3bea02ec037087e006c398901f04a20bd401a808d0012016402e8efb053e2f3c79290090696461c0d092bd234a39f202ec01b0e6e20942fd803708ce408200dc065006e119c046800900ba3bec01c801b013607940318f6500cf07bc767816d00b210fc25b84b3109e4102031cf5b026204f202ec035006e119c14f8f250b96390412c8009006a19547ba85d1006e119c14f8f2525de39f40288ecf1846207485785fb1eca1b547418166806b00dc2338f3500ba0e2c7928efb00c600d41378e4080c717ec01b846700121cc439b901f104a1e148ee8ecf1efa05b45c8900905c500d601a84670f863d9202ecf35011a0ca402e8e41055e00d401b8467001a3d3c03390691df6018404080851cfa3b3c0f6809680bb018c02e800d81120032031c329011a0aba030c0431e4a00347a780670bf200dc233800900ba390401a814102f602647ba8737104a47747be8647172101760468037096e127a021c00d1e9e3d9403981f905ce0a4c77d400d84b600dc233800909223d947ad80431ef217d402e8f2505263bec01c9021104a1cdc4258e7d05323cd40fc8817001a3b3c0288e4080bb00dc2488f5b00863d943098467065201b412d800900b207e40f78f351d9e05b45ef839b00620a4483f85cd24b5010e01b84911eb63d9430984670012010c79a82991e4a01b40f78ecf17be)) (q (ReplayFast.packedGroup 6 0xc0c38288a319ae0b7c8e68251111a22443b48c3c85370c7c15040cb884e0a6c16888a70196228c2a282a5112d0b4621385510a8e0a840658919054b1c0406084451e89032e2c680cb0d7a13ac1718532854324740658938853710b4215829b11a2229c150890a85370a6c216842b05a208643ed82510f661da415288a3200230f429188910d7e0002168c88d0a8e232a152c5471c96242214dc09f034a09fc46141578b2e04ae20a813f0481009e2058156802b0c9c0038427085a009c00a89370a960a6c48e4015804e04ac216842b002a0a944988545122a0b4442887db0e02335a168c4270dd61ba431a86950e0213547a286790dae110432b809c854b10b42158d07118e08643eb87db0f6a214435e84130dd21c041d9913a802b109c216854b0a7e005448c829b8d3a480c42b87ef0a0a05e40a7c3cd1ffd0056013812b0a7e152c2d985ad1a0e1af400086b1109245bc0f28427085a10a4215800f117e480c42887db195e32a4249829a801f0054007842d085608643ed827f0f6606dc1c38412825704ac0a78d07085a10ac1818907117a08643ed83fe829f04ac48589370b024a7c82c854b239603ac48e818b01660f2c91880308257053c6af89390a7e24da013cbd1046a48e41ed8027121612c44848545041223fa013c193085a10ac013821904fe1f6c0d287b31c4e083a013c23507a6009c92982e111a1009e0c98027046a0f4c91c929f01d610fc224812b119624e42c68125049104ae2a2891d018222fa013c427085a10ac65482d10a29001e19380271246151429f8547084e0a94003843b086e227c4498897087e1c347a240079246151c29f8545054a10bc8048427025632a4003843f0736225a003c427195210a4657800f000e220c48a88e70662124c96c904b197e18145cc439ba012109c6548bcf192a064c21f8c3b10fa237c1bb837d066247f2095c42d08561f6c09587b3073621f41f6820989aa0822152c923054a15142a38427082e0fac45f888d01ea2f4421f8875117a32a409542a5885a10ac10c9189054910ee82c91c7120e064c449443781d603ec2c08125086e24540a791cb0796062c0598212886f2f4411a819311fe0f4c7c7906e885f3e4c1e980f5061e227c44b82d309ae437478e430f999203d42c0830e882f0fac91c888c861f4a7c0c5830e87db221429f888287d7232c29f88c6829f242429f8906825710b42d685a90b6210ac3ed87d70f662144431841518be1bac37983310ca238ac8ad4027829e10b42158027046a07841e9869524a60fac3744027829e24841f681c524a6495401383d3080e105c041812b019208dc2ad91070d4a1bc463e886288330ed44404417885a10a421585390d4a1bc44318caf0fad0fae1f5885087db0fb41ffc85124050fb6216842b07d71f6c10c88c28537109c21692030d3a215c3f7850502f20f3410a4027804e49540c8818b0709053e193889b0aa21534490814f053609fc0d5890507e6485447b414f87d6053c46143eb89d615fc1f587b30f6a217c80a86f10dd21a9434a8513032e230c275858b24ea0f8c60f809087d70fac0658e4b11fd032e2c584eb0afe087c1f69017200a144411986a107a60f6c223863f0492032c04843ed8b1613ac0c7819707c6307c048803108b209d21f1c58b09d615fc10f8247049615cc04883e323090fae72588bc87b30fd48f34027838a494c92a802707ba0f4c08e9005190605021d3c33109fd0e6e72588708733014412442f787fe1c2417b43958e021b420a7c58b029d0e4632d8110871702dc105430f846e0f4c1c282450ae607041878124870b047408c803086db064c11a929f06d90de61e286dc86db48e41ea80eb1a8a049401883d31b4609121b5c407018609121a5c28100b907d619a84030afe091412581cd0aca05040fa831a866b0474928432785e610b42158cb91cc90c7e2c6814e863701fc8ab430f8aca07d2169c11d05a5053e1f983fd029d0bf61f983fd07d10bde1ad906485e7145c49442d18d2a0b42173c4a700e1045e08b900285c31b8c17042e39c8a177c1f542e1896248e2169c11900fe3322168c7db21950b3e2c19122854f0224018844b0a210a968a3827e854308643ec87bb1c950a6e1dd829a82a30fd437e80e9200a03e40a8429da20e14d436090fc85370864216842b245e104a149c44724b90a4631a8678840f10fc103869518724b5c31a8b9d1e390a2e34a86eb0c6a30e2030c57900c109fe10c842d0856155c3b7900081c302ec070427d8a464b6213ac58b23d109be14083c3080244ac187832684cf030c1264265856a1062130c40105020c7c11283e5076608fa12ec25d1fde11bc7fb425d890e11ec7f3425ba022217c153425987e20fa2128c42b085a1f5a127c4012465082621f857d032648d481384ef01d602cc25042078afa34e4374817910b61ca4813420589aa12820fcd20310b61fc436541f58282210406841f3826209220f7c1c324ae082c08c811d011107b6197871882a70c7c0a9832683cf0fd411b41df86be484a0cdc7031be505ee35787c682db05b44e08189143105b60c0818514e105a63428e4e80b71a4c2ad856b0991000e001805a808f000c0234041800601020b3c0030d11055e00182f280a3000c02840b3800602ca0a8c0030e95053e001880c828f000c3f641418006) (ReplayFast.packedGroup 6 0x4fe1e6917d0dc204fc36f44bb8c221b3221bc43709990a0e14180a5251110e61e6922685d70dcc0068329028a0f3438586df22fa0bac304809909b20192175c4d90c550a561e686df0dc245f490c8ec6828b00341b98145065247920a2c29505d60dcc4d58b79156e05144a6822d14ed0bae1b989ab08720ba417544939ab21baa175c37305d626aa14ac373001a26ac25d82eb052a10e62498b56852b101c1948b570fee14045418b83243a411c3798b7f0c92412466c907b24d209c40918b4b01121e7421c81a5052e0a54108450194ee2dec27ecd7b0c92397474644fb900a313c40744cd959a0cbc56f42eb85d62d5a262c175092112ee1b989ab09760cc45ab44bb801a12ec57684bd880e0af41fa83a3006a0dac06181251f2e092a01ac1bb031600d225dc373135610dc5ab832f20122b3225ac3fd0e1a1e7a259c6351b0912c61f88de286e7145c258840d06e506560ca820e89632de45ab89ab0fca412c31a86950e32133c2688b6918721a745b943a387ea0e8a257c4cf0991121e243915a892f0d148f244518e9a114219ec3f3067912461a6928a86e700349108b5682a3064407c92e880cb1c2c341400d943e0544006814700ca125c16c8aed13560cc420a87b3092219248088ab704820dcc0819240892f018403244958ca220cc229449386622bb2248c85f0de62dea0a8c14702a2019400682d906760af455b84910f6637345bd8337167d1246808837316f610040dc4151801a051c032815124ca29da0a8c57b02a100360a38065163a26ac030800c890f20b4229400d9daa2ada003c00700190026003800888f7001c8d04253800e094a237c0070e35005e003801688cf001c3914455800e1c4a009c0070025114e00387dc88a3001c3f44447800e453a21dc0070b690fae00387de84b3001c80d4147943e051c5ab806504b20d141f58a7723721d748088ab706e60efc88b44178d0618d404d841684b3019453b83eb13562adc12c82410f921da2216c56322d50fa61a8842c84a30fc412843739e2e2cfa0a3c14716ae019455b83f30e1e47340ee8e471da109660858b1c828f01940a38b5680cb01945bc41358c8e340a032ca1f04b226ac0328135099e13441b98b6905d22bb419883e908290ba619d82e886e726ac26884cf06e60cc458e8b6918be0fa682587e50f761a5431a87f10d9630e45b9437389a22bb458e8b6918be191c07f87bb1a061fc43658b7285d70cbc58e406580ca2d5a16dc0c321850a46198871884b3287c0328a7724ca2d5a032cb79143e09640328291068a2442148c9ab0e1a0d1417584d114ee2da48238b7309aa10fc340865d18f50966032825907fa3efc382817507d20fc41e48357083a1b8212cc065143e0a441fe825885230ff414883f307d10a4638689ab16f60bac26784d114ee085c14892431a6a33a406f924f0eba1d8434a86350a9a1e2c16d8b1718722c8a16dc32d056a1ea41b982da85d7165c402875f237229da148cae705221b2c1038af28523200c402885f202a1bcc3758649052104fe20e861105021b32032cb79236e26ac21d813f156e111c50f865f00ca0cec65d8103048240443d98dcd05d50196576833100ca0bae32f8d49167d05a61948310827f287c4d591b708762adc223816906762dec15e89ab026a133c2288103027e37843f284150c6a1ecc808885f037221ec1e9829705d511461209011060d04d62cb8135101d05a65bd82f506661144095859515da0cc474987e520961ecc31b901110be400437886f30bfa194441a81688257200c40790110f7a04aa228c7190ece3bfc194833102061924190828115a5111e8db8b5685170a2c3744445800e165c77f8803100a217c80a86f10dd21bac34285fd0bb218dc409443b956e26ac5ab8ed51639075e76b81d7028b04dc0a28766886f0cc4961442fa08a2012216c6471e1910ae1f9841a8853101c46a82490376030a213c7690ed61c743d29298882f44ec37643ed9ca63c5a1f5c57909b2167a1edcdbf00d63b221cdc12d1cfd0e3610c901110be0e343d443998eba2144193cd790dd50c4600384150f66217c37986f10bfa412c3f286990d3620c2179c18f20dd09461a8841a845715f4078844b204d045e3078310800f0bcc0038217085a10ac08b85570fb209443b2885b100a1ba41158920822f001c10b842d08561f6442d8117240e0c9a1cac1a5013d0c9e1938007042e10ac21687d910b647aa193c00705e610ac21682170aae1d9411680d3233609444028597099e429208bc179022d0c468358311010612f218fc6c10d6e01c2171c2c30261045e0038217085a10ac08b42df88960662168c1b3121d0a961fe858b073220ea150c0b106320a4e0528030845f08bc0cb83e300a202a40418274849b162c048824c84ff47dc72540078a2e001c49440fb887e0812003c0071165032e07580fb0061005621f84d725ae1312007c57f03aa024403f8292800f0c9c00380150196003c13f854d0a8e24dc181893084ff229c44f83030a7e228a007c0cb0b6616b413f88a71126227c29f88a30d7a0a6c44680010d621d54007429b8d7a0e5213fc54d0a8e24dc48389310d7a09fc1ca88c684ff10b421582190fb609fc3d981f10825032e06583f3054215442a3829b125a0c0c38288cb19ae473412888fb0ed23c5a150c3f3114e))) (q (q (ReplayFast.packedGroup 6 0x1a040228662883327dc08589d6879f108c1e4800a871f45f4633438393f2152c4fa43498692002a1bdc03101f203421b4c2bf0a010b961e68490858f123c2418e0c853b04ec019429582da39fa133c4d11699060e365905d030505b60b68aa6847713ac2998087224500ce35e85d0801740240198959001603f4804803312b2076682389a880670764019800b201203f453241d9a01200cc5aa808da08e2992019c00b201200cc267808d03b228d40ab828b0447480c53a408d899e0234267823b099e088a11dd0470536191c5bb8d7b24ca48743248a1d0de210f40e286a50a72156c883924908ae13c4261844100e10236111808d14e9088e323858b044213ac61c843f0afa167c925813a811b1a740fc84192096270c52d832f038a1b146b18a4c8067002c8048033011a07660eb9047156a03f684f8bb52159023651a815724061ba40ec8a748067002c046851901fa3bfc38c8597065e200c402880f10be40543de86f108be00ca07ec0fd09d649ac14d8b430832076634a909e81fb0a6c8238b76811b402414d92d114f5002e005899b2012002c4ac9265011a117c4a485cb131d02363da875f220a26a4017c57d0f2d002e0059009005e13445a68aaf03ae29ba017c02f2012002c031808d16b613ac2cb8803100a1d7c80a80fd179629942ac91c081fb40543af8a3101db15f48e0408d80c64b442cb84fb14f5018e27585890d7a027c3808787205a14ca017d009005e402400582c90a32018c0f2808d01fa191c07685e516aa152c14e40ed853a088c07681d881fb07947a880fd04ce192477f823a84cf0cec746423b867607641418e8d23521c7a07ec64701fa17942a58b5481fb03f4111c49b0a9615b455a40fd83b2152c1bd408d8b121af4380855f1e321bdc7ae866f0529018e804800b0592146432380fd011a088c964806316a9088e14e85e3093505b60858b08811b06747a8808d1d4e178c0b640fd833a162435e87010abe175c37b8f671d6619bc964816d1e4e15442a585ce814b068493a400b801613ac2c58221014a101c19d824b0ae214cc2be859f03410296275858b044200142be86470b3e15d42548ca507a60f7c0d092750122112c07e80a50a22015c17241a18d821612052c44b01fa131a005d009001600be2688a6f208e2d9a005d009001608ec01780a5079e0682017c1c50c8e162c203833b200e01b401782c701fa099a0d0c34d052903b62a58b76814b0714323858b000a19dc07680a5058d03b60e2858b220e14d436086d3226a423495e8210814b12b407680fd0972088c01881a1079a0294108423b8016191c80482c904764b2414ecf671ec219ac7af8f630bc220ac40f85be847749640ce829d1ece3acc0b6823b0aa2152c40785dd14050a7692c8647053619dc14e92010a750b1e6c482ec853b17b411d880f0f7a4b442b0423b8b3215442a58a1c8017002c297408da592176a005c29b20120a7400584031f5e1cd41b492c08017402414d829d24aa316c03684f30206402414d838f038a079411d82c7034217042a58ee3079a08440468149065e002c35285c30f8e0e0c58245c18c8e4b441bd438f838a076438c8eff0b2e0ca419786491006203c42f87bd0de2104c3528539224a09e41c7840720910e3e1da8afa853b06742ed8ea702da152c2a892d1144d01b60e2858b0539002e77185191ff614e41c7912500163f643a9878300d90da6892827921fa1704360856f06d1175e0ce8f5d0bae3aca2f6c5970e322014197875f13ea46e4525449b8bda411c24d8a328bdb29c40eb8ab08bcb2d3c8238a6286f707642688b2715020cbc684904b06f60df474a8eef01a628fa2eac5d51365178e268854b0aa2289c2b689d88bb706747548f510baf13440b645d5a08e2572111c223210115e62bc80ed0061022e045895b0302252a1c1cfd907063f8a1c7cee30a723fec1c791251fb1174e1fa803101f2064411c45d18e021b5a2e7c32f13f117361da84248b974b0489282788b7b200c6aa880e8b6b0ca48ce89828b67480c4ce455b8ab63e0a2bcc579006116c6254807e8b5b129c2654149829216622d4c3bb076a28222d3c4d116d916969018a268ac3392c2b04267880e099a12ec25d1b05167e317843c8b0b13ac09d831f08924b522bcc3e7237d15c689285df2091126e901815790a2216c42e90110fe21ef40ab41c98392126a07cc0e901f100ce2fe86e90dd61a14019456d9dfe165c3b38803100a203c08390150f7a217c378901120021ba437584130d0a17644868012836b2d0c0da8b768ac327ec5138a09065e4aa22aec3bb0a9a10922a4c3df1f2a0f9a29dc58b080e092c12481cf018514be2cb88050a5740549018b548a431a74825451f876a1a74440450b839247b2097c65f025d126e0df803088b3116424d4509837e062c1074507806202cc918450587ea15fc0f3822f2009140607480d10aba079a0dac3b7036910de1d19255038a14e42b791070106156c01880c903cd10263958cb080471a946d683208033008c00c819e86e728ac2a68b8086e30a041e08eb88437086c1b08264813b027496642f38f120ad41b8926681f303e401842eb8ea2005a0a2c4ef05e504fe0c281fc81332f0432f84090e02310437c86b5013100361b98329001a26ac0a282eb240a0ca421b82d90e1604fa266c4010f61) (ReplayFast.packedGroup 6 0x7540e7824d01e21dca25dc4bb0dbd1dde4f1916d13e11d4e3a98a1487732ce41dc8a168eeb099c4cc4773858646fa366c5bb0b6e1b323b8c7431395106620c894881df07740778ed08edf274c61e89fc826b03dc09a476b8b2a203c3de855f1c362bc23b3c3df07a62fec2cf47638abe2a3a3b0c0d30e511d6666e82408d2f165492392451b7e1f1c76488050b7a01a431c901500261a5c37441b1a022243480082411d2a1e8c0d8803d00111cfe3cb88048e3744e47228119024a02ac0dd858d08163e5418784db01e205941ad873e804f136c013454981520b4c0c782451db605720b7c22107460fd401a8f21210a152411883ef0e3605ba01dc2a900764ad2040c08124a112ce11686eb01a612ca3aac53f16a90a962c091cb054a08da3a9d16d13f90b7619682dc8297024c268814a8e9703f44d144e987d6114c27487af1cc91d1e2a3853f144d1d0e2a38545040e286a23ec4d12499009e07a8cc9004e012c02c816508fa19d239fc7010e760fdc066473d9d16176a39dc4db01ee48fa39bc11d02323514044822b07091cd607b8647147e097a399c28b149501ae375806b0de51cc626b82068e5b136c06087010c861bda395ca770a7e29d2394c32b1f991c8e3028a768e4314fc2a289c50516270238fc20715c910ce89c81bb1c8a341c2c686e3044216041b68775019e15d4219871b8b76030216ec2b505b91ab635c90d4884f081c4d342fba06a104c4408d9d0bb21ecc311885f0de21a14356849485f31544422423d843206ac213823d05f60be490b471789b6191c37b40cd84421b8c2058f4d0da2391406691388e2b34f46c646d989b603d40b0465b8e021afc6a486d90cae196c09d47138e021c3e32f86808e0f136c07a923e8dff07ac81a91ad1d290a9e2be82a68df708643798d8b10c60b3438e430b8f1a0c2a263c1bd23e50f8e16983e283e7100c0f942e7898e429422482e68cd30b1c37d417787aa473a093c3d502ed0336066812688fb19a43398f4c858f11f4163848488fb11f4244848b1c211bf670f8e3908ee385237dce0f1c39028e05780a30061001e003873a8df3137c0b146f786b21a0a37ac365031a47ba376d22d08251b6e2508bcf05611ac626d86b080a70a041ac8121066a209c39281cd058600c4056805302b50a36808885f0482400408181a5248236cc14646d581e21a32358c403066a091435881608d8302dc81246b789d61e4a358c1cd01e11a4e32780708d2302ec26b815e8ccf07040dd80f10ccd1a3626384c9089612a40184389856a0e22344c28f00e119e61dd879b03590a36200828c80db01b492a43c1868e02dc93942f38656085c114c75f05e608a20f7c0b7078207ba337c3591b3d15ee19f857a8cdb07141094667816e0cfc0ad457b878246d212bc25504ae1ea2021c57b008517d61ac85f48ccb1c0483840918b160242327c40105020f0c04a8eb88c7f01044eb462f8c8a1a0a22ec75d0ebe096c6be431b86361172316c32b076a0d7c132462b876a26f2168c3b505a10e861e183a0890b3fac7fc84851c3d0c6e343831a864326fc0c48a0e8637182c892832083371af40cd41f5a43a1bcc93b84150ed2261a0bdc54702f506b61dd840e81df06bc0d68a9a81530cd40fa811901520c6c03f83d501de050409891ee8a071a74281424f87861924127461f8bfe003230ec55116d1186e2c6840b1a22391230cc7010fee321a30bc16d1a550ef61df8d0c869f0fc41a7870507790ee62a383b90849184e2e28a7a8bf317e4375461186520ecc12742e38a8e15ca020c3c306820a0401f80410e4a0b8c8da460fa1de47cc0cf460d900a181e3af822c85db0fcc38691cd131d0afe1a2911e84d30bbc17683e5057e09a409883aa80470cfc14080232255180e201824b048a15643014605a2da296a301c33503ea07340a0884f02b6012c11946019a8e2a9a2ffc5471ecd17ee1ad911e8a2314442ca43998f660b343d441eb8f660e6420a41e983d6165421281e9248917e631a867c8bef0d0433d413f876e04fa2fac4df017605921d0c281246e0ea40d28ca1074117be08d811f00610a3614091670e4907de1e1833f050202ec15741f183f22d5201bc4010afe404442f81b910f60f5c161828d00fe00dc11c41eb83ee07ac209875d03e21e420fbd00303d607dc20945ed8aa229ca2f5c2170ec6490a2f2c6c50bc1178e3868e7e8bc30efc6e945dd9ea219dc7b345db8caa19f22ebc551155d174651185cf8aa22db21f3c1f915690e0e1c185510a9a2c520f4c1e910d90dee1f3837a802b15f400a429d87220a721b8c40106e10a0e1a0828288730d3421c43e98e1a0fa22e0c5431b6d167e005800c87231c041c845858bd618fa180c3b5060115ce1dd84248ae3153496943db89fe0ca41ed44b9897240d22b6c70102220e4432b829c806f00dc0a045618e023c622afc32b082914be22f8a468a231f24402450189be1a0a048c09104910f8e2bf858b07c603bc2b944f18d3a0edc1af818506fd12e60358d9c895b07548d4434983f22522005c3490e1a002a00fc01f1bb9126e3ac8fe8878f0f1c15744918ab244ca22bc2ef0cfa0b0498241d189d6013c0e880be809f013c025851083a301e403e91e8806f074401b444185564b9c83f43cf80520074942824c8693002c1a483ce88471a3434886dc808b)) (q (ReplayFast.packedGroup 6 0x1a40d2813309a61f84417874103ca004408a80b9018a0e3432940b990be1bcc1868a5514a2292c37187010d7a162405c8205064a1b5c924855b07c21612186c4db068e1c4c539920b01722f3c10242cb89b6200c402880f061a217c80a87bd082a0ca405b82cb02be0c2618486f286bb411c575423f847e0f94392401180d2134c3f087410e9e00421abc077064e411c55a432780ee28d2187c0b90df10c36402880f202a1ef422f855f240629749068a4e8613192416dc5db24150b2e9018a80854f449c40242799b0e08b2131c0d3016e0d640af424d878a4adc20084c7006101de036807701821c041e6910e819315f42ba84a9054d01b603b80c900da00340e2c57d0442162c0e284eb0a6a448c052821d8dce129c29441ef86be0ed443240c980ee0db403b80c903de087412684cf09a21c7a126c21d0192165c40290150ebe200c10b81ef00ee15f411680d50dd61ba437285d909c6189210eca4103df48840f7420f8a8a1b843be859083df03240f7820f0fa2133c03b8215840e099a107ca6500ee13442678e930f6a40541458a6e83df0324926829114c9063626a828a819303240368976824f1c64165841281934884036899b00ee01b4064812712b2133c03683c7243a1bc4352898f0386100c1e28367049a0eb41448084824f165c401880510be1d7c80a916d024e255c4c590030dd23c840bc86950859049e2cb8805202a1d7c38c832712b103262be895d019203ae2cb82f1099e109a064c80501921b944cb85631e410326401880f10be1ef48b6845f134102ae1b5818d041d01b603691391c8a046409280ab081616347ca8077079a04f2036c07703de049c0368b3f01920c3c03b81ef024e01b45bd922315da03ac10b862d16ad03ae3918a6901d621a2064c07700da049c3338b1c80db01b426b80c8824f01dc0f7830f024e0854911821d04ca098c5684265817203ea131ca5b1672085c28c85450f22094e19584fe843b136c911835f22da218c80a86eb0dd21a5434d8699043a290410b8be30e3a0aec31d882904b217cc3c484c2843b45b443192b9042e1e945324215824e01dc33381ef24462bf41e38b08824f01dc0f78127042a488c10e8b3715ae0cac39884ff0a8a2cea10ecb5b042e0ed43168731084a15145744215861e29ea0e0c3b50dfd049e3338b208193494c92a83dd0e6d01b6275806c80ef032406f807681d71ef420840df861e00d42194077824e03242c080eb00ee037c0e0800d179a4954929925902060f4c59e8aeb16aa2c6c11b835f076a0cb43f2904b01a6099410d8d150c6e18e434c86330417087413182528383070409380c901d601dc25a8aeb16aa2c6c196904b0f3e4b6434a8b3d0d4a0de20e0c07716ed049e03b80df135103ae01a80c880ef037c0648581006a03ac92a9253250a0f4c11b80cb00ee0f3433640eb8192037c00684e50a7e070401a929f0b02471c80280eb07a604941228f8b00ee0f341054035a53e00d40dd82db024900d6203836b0492062c01a8563024d07060bc920881bf0c3c064c35d04f212440648add0e0a0d5c8f140c983820d7413c8491061a102c2c6830901be2d541e587050492092c72180c9020201440248214861b25e44ad899d042e346c4c8835f06190d7618482790922125c1cb835d15d6037c58d82b5065a0f2c3868e811e6d0d765b08b0b15ba0ad492185eb0eba0d741af885f16621bc40e18403078a43da24bc49104f2125c5aa4491861209e41cb87d115d50e5e13c81c113510c2653a8279a08e09e40e08a65179a0e5a13cc491081a07044ac8a3b0c1a13fc20a853f0f6629dc5268a4104f21e347d782b506111836206895914764aa452d449198b607041cbc7950e4d0c5692b812303860a84812420d94da45b452b41c18e361b0418a81c1072e488c2488b55041a0ed459e420da4a60f740e292550f4605e491287b1041912465aa821709222d14579862d164512465bb8b3d078f45b4805845e872f0c5453a41c1862a316c05b882702423a140d281c103760e5c1e3834302c6056c26780d30c1a165a1e3c0f102ba056c26783290b2e200c42f871916c2124459843979502297453e835f0d5e21941cb83b504e2299c1a183c6862b411c18a47b181560e1218ad22306291ebe29f8726862b199c18a925914ee4b6c4078a410f7a29342af8a64862b199c18a47a586561e7e1da901c8d5314fc354431594820c543cdcc7d0f690c565328a4d0822296a186ce4502061c148f18f4d06520c54324830d130903361fb870101991e5629f800c8d83070c36040218a7e0082208c3b508211e465978b5725723b823c4cbcf24151e1e1da8a5a8ccf209c0908666892345b45ab424d8492093424847858d2a30e2394cdbf0c72039a0a7c14f12e918ce2af8c2b0e51095638086328363075c0d8825507191e0e892887a8c4b1f6c312863b0f5620a23bfc45124bd0026800800904811df634a905a8ef7135450d477993b615144ea43738e8e0dca229ce93219e0bea073c2190b2a200c80888051d921f1c120900117c6188c2fe86a70a4a114c73280c70f5d0346161811b0952039c06844f589ae3c72276c3b1010a025c27a44c38afa4b5496b84c309da02123b9c43f09ae1262142c285055d11d623a8ff48923091412491011ae509366b980550921075609084071f6e) (ReplayFast.packedGroup 6 0x1c03b80890236047c2688ab504122aba08fc0230522022208dc3310a41022603b896880471c1c003c089029e04a401180070206266c3ac8ada8113053c01182050236022413c8ada8237008c094814f040a098c044c0070252053c102857d09b6040c08d811f011209043b4875f045a034c8ca844b006213bc3724205829e008c09480070206085c120876920221d7c80a822d220a2b748ed900f0dd507ae8238b6083631d7c8828b54829f008c16d412980462992035c0b72555008e003810300d604a4120901103d601ac09480070206090480887b308260ecc3b4875f200605e440181d70046117c4b98fb50362053a094c023000e01dc096807702522a3a0d8c2f1001904a6011806b000e01dc9589101025225a2011c06b000e040c01182410ed240443d99276804701dc547807700d6008c26d81b10f6a1d7c801822d220a05e40698205156906c603b855f152d008e0358077151e06c401187b4840b1e248ca40238ebe400c80a8217224e008c37441bd837a1bd20d8c45f00ee136c82381b1040e02dc33783c12416449454e8bcf132506c61e08aa080d7001c081806b064e0904808876d0f66219c0d8895108be105451e83291476049c9068a4483633a4c2af84150826254c19483b512aa049c906895c80d7001c081832704821da480890150f66136c0358413082a0ecc194810d08be06c41958a3d0e02105a0d8c52f02ce480c527406b89b6040c120876d10ce40443d98769202a06c4520855f082a2954194806a8363040c08d811f048240443d9845f08260ecc26d8769202a06c48de86a5040a022452d8401098e08ac1264205878207669018a5c83630f0453041278de61924130410d8e02136c1a3870e802f218c3b4880522aa1652003c007021a005c00381270362075c0ec8977042e059c0e0898e83b3075c0ec41b1824e005c03b8007036206ce3e88a8e836301dc4af904712d6085c0b381c112c5049e00b8007064e256476a8a41149a3a4c3d987b520224054800822302ce04bc52d81b30019005e0038017021b29944cd8adb249a133c1339047040e2d5200bc077000e005c0868a8f03ae25da086c017000e04340eb89af018a133c0eb8229131e0f1409389a9040e268c2e581b71355049e0eb910503121d7422e85b51a11043600b87d100ee001c4b4402386ea1bfa00bca41064e005c1988ed514f622bc188401792b2001e0d88127040a008c00b8133021a0994031827915be08440034279843209940b3806316122cbc5ab82b506be0f4461e410d840a043400b4205836201dc00b8023040a2a9c131c2650afa2d6c5848adb169a0ad40db8b570b962cbc1c6875d10a24702102c023002e049c0d88adb068e15f41328b5b169a06dc5ab879710c61da46cc41b78a8a1ca20d8c02314c9049e03b8023154d04361a38323058a027632f82550e02158c2ac809d24da19ea062c597100a203c3de875f045a400c10b81268047005c01180c504ca04340d8806302ce0adc0db8b6905a22ce20dbc2190a8a2c7459f862d15d906c6537806302ce06c42a28a7683631e1c212410d80ee28d410b807702ce0432062c4db036e008e00b8023018a081413284db0afa09e40d8845d04c608b20d8c1b1054e2c742e58afc854f0a9c56482b7243a07ac378901125410a9e2a282b684f32c843b58b6d0a8a2bc45bd82cb0abd08160628023002e09945378a7b0432081453b85cb149a29043168a5a840b151470d8a4c818b01dc0118017064e085c13280c5156e172c086ca8f152e18b454f40c5955e00f62a282f1054e1092011c017021a081413284db007a1d7c402875d202240043da82792022090442f82f50266079422f80230b962b440628b4280472dec0118b3e84f3165442f82f10a461bc45b64205868e0c3c00b810d09b6081413c8a770b96086417a8a4114f622bc52d831108be0d7c1da87b50e3a0b3481a42798a8a29cc1e383c114b108169228595034a200c40787bd040904361a384db00ee0c9c01e875d0ebe217c3da880504ca043455b845f0b962a7a086c2f115661bc48b686a522562a7201ec34704f1001e2ca88050ebe2364563822d200600f49239245021a001a108c54515b1002612b8008838f0f140e3821085b701dc55342cb8f2e1ed215cc90f0a461bb205cc6490d4a1842046c077151d005e00b8b55011a005e1ab80b9002e0d720dbc3470e25005e00b80b8821f483459e4017856e005c0db82290432157c195845d0f663424116901110be095c0c3817f01b2400412086f10a46043c175852c836f005c1149047056e06dc57f81eb09b6404442f90010de61bc429186491646172c1ac82db0d2108a610c862d036106de17a813303ca48740f586f1202240041208523018906c622f81b10f65005e15b9047043204cc0f282b91636157c19587b30f6a1c6468490110452061c0bf900104820364087891f08f6005c3f3875109a615140e081b68573136c1a38713043207041e08b4883830d7c0e042b7884a49142ca83b3034a20143af900302f20e2a062c85f00d2086437986f10bfa0adc3d480c5071a0d8c8a842b7856e0ae43a24205868e217c22f80b70af6057c1848a608173290453a80b907fd00468008011048102e616585950a96165c96d90112002090405c81158f36157a062c219071a1ea41b081b68173)))) (q (q (q (ReplayFast.packedGroup 6 0xaf407b825f018a05943188649052e054a08dc7af0a32090c4db89d909f6165439887788093090c010811b0f5e09f402489f9144e00444f540498486046c26d804913e2272c4fd874304a50126010811b04fa136c0f18049002204c208dc353023504c612184fb05e21cc44f34049848626e42af832b0f6a13fc80a80488237090c26d85191d1a192408d8a151d9215145ae81351415046e12184db018a272c3d780cd89f6289c3a18594818b136c76486f310c640546bd804984861c82010c4db0042012205ac34702421b62024c24309b614640628d6d068e04845fb882702c6058435885590aca069402480d301ee09e41539097016a046c58088630f6a0b5420a8752818b03140988353019904c606284db05220332062c35909b61464121813102ba031450a89fb1396094c3a18372818b031406cc24314190316098815d048604cc4e180c503c6157c12987b30f6a151442f82f309a61bc437980d90fc6146c32587ad24bd078e12189f682bb090c4f441318486136c07b864704be48047c0816502c235cc31880bb070a3eb412481cd034a0a9c146859505e21d0c50583c713fd00867c983d707a633240bc80f50a32090c01082b7237e09140ae81e3009604c215bc2d314390a9e4df89cb03de26f2152c18914390a46380862f01810a36402880f0f7a270c93b8a0c84fb090c4eb427993e227b44f281ef13c501e608e902900f2058a132d047161506c60d8880484c7411c59342618e021c5a121c73b000d08ae5a6854516ad08a6267828a844715f4346421b8afa1b52108c4db0e6908262dd864e840b0fcc15241bf8592001a0b6d03708ad053e195821a8253133c2cb88050ebe405425986e4823f0f5c0dc411b8ebe405411684350dd5014691f80511fe1043e0c4809c800f488400340c98192041e72c82d71c9903267e28c311fb902764368594811b0ecc384835480ef0d04146402383924aaa009c7af12d500462af8e1b22ee1eca003c01115b60234008800700ee008c17080130b122d54553866504aa480c5978b0902da214419683888047001c04e801100460034064820901ce21545a640e785e22662064c0c90019027604680110046001c03b8803100a404480a80e7020e02741708cb10b1209549018b0a813b02742d94107a4061ba46a08aa881cf008c00688032022041c03b8011011a201480a800701ce32c42c0810f241a2c22087cc3d19622be437487af0d2a2cc40c987d504a9041e003808d100a405400880770f5e1ba45548695032608243808515154a2f3c2a28fc906fa3b0a073c9650b6630f40b3898a811b01dc0088023000e266c046810701ce01dc00380230022266c0468aa70b2e165426784d104322d6c5a68b5524061a74428901110be32c412090010de21bcc5848103020a069435285fd2186492404484430fb6093427c8b2f121a47c2073c077000e008c008899b011a041c01180e70019041e10482670b2d039e003801100ee008c04680c9a5b62d52046c99b10062014808885f202a2d6c5538cb104821bc437981050bfa0224295808d013b481c0f0408d90be404480086f10432003429287d6811318a4328874d1071004e00880231335004604480070022004c064808d0022027400980231006404480081a5013e003461e816715a10236009808c813b027404480070022004c064c2090b2e1344572409d901e1ef440290151006217c80880890022004c011800700ee317c04e86e90dd61a542ec81e1001a2bc48aa80e6813b203c3de880310be2a4c543845f0de21bcc209841501722a22044c023002625da008c01300ee0044547815700d3480c57540118026008c03b81e512be25e4008897d19124b6c00685610a3e25ca008c97900d2165496d85970a96480c4288d59175a404400840699006203c2de901110be1ef44b982410de6104c20a83b305fe0d2c4b840138112008c00380691d260cc476a87b30f6a1eec80890150fe240040d280130e321f9426784d10c6a027404f828b001a30f40b38b38813b40040d28581013a00342c486bd0a6e492427984c9019636549018b66813b30f496d810f1635004e04480690662008c00381e5013a0034825869503c2032419887e50c72086474987b304ae412c8088241020e400442f8ed50de21bcc22986850025032634e8b76813b02240348e930f66404480087b5202a0cc404e871909fe133c13e80c78516169a04ec08900d23a4c3dd87f125b61ecc8089001066213fc13e8b7680d3001c10f80690dc602742c486bd018e027c275823b037e0322063c069013a008c2b0812f023e0cac063851f12fd0276044802300d201dc00687af1352059c08d8329065602744b0897f20221ecc22f409d813a0b1431e411b8486263a063c70106520cac4c2865f0ad219ec35a86bb010901a60448023000e01a400680c70236064c85681e10b961a5482586e906520cac4288d592022217c646878312fd046e08f83291352079434b854b025213541e6811a8253172c4c68d592405047e825869d1351046e05e86da818f008c4d740698112008c0038581135e36440348209018e0ca419592d1099e263c1e281bd036e26041418281019600ec34640c7882a1ecc808885f22aa13fa034c9a904324b6c29f84e51006491c3b592451d921f6c03480c70c5210c425240898046) (ReplayFast.packedGroup 6 0x1ebc2cf406980d20b5458d81f913ed01a60a4815d043232c43b4901505aa059c0b7859f001a3b545aa80692572179459e416f821646f43528cb10eda219c8b68ed51a8e283c2f08a0282cf32c463e876882bb000c0ae8b270f5e07e42cf800713f505760018cb12022200c16a8b7700061b2c511414985aa0d244d441118b2e3bfc39c88050c9a192c353875f202a1b9411686e909c6035434d877e8213000c55d40ef87f21c52031c7af149d009e0018b20804b000c53d401b800626ba007c6a70d56192c37486eb0d36121a001c701001e000c086812f0c3d000e00d800f24ca003c0fc87010006335c00d82e3004a1c5c53b85610ada2974527862d14850096001800d0ada29d200dc701001e0794162801b021a04bc3fb920d01de003200dc00f0e02079416280250e2e006c14d85610ada0572012c701001e0794162861905b5005684484a722c2182c88a400f801e000c16280150e020a6c72a861900221c5c50889c7140a27b410b81c0802b003c00380c11caa1fdc0ba82e4801f003c00a824300221c0438b800319ae287c2b081111386280432b904703820a744f540158e02003c0018025059604bc04c920d001a0054166402580061c04003859f004a1ebc51a8ab51ece13ec2a28597099e081c557402580061c040038099025a39fc2cf82d10f5e00940eb826b021100960a48a4f02ce291a00ac2d1137a075c4a1400f858a0364162870105b602640038a0c80070094007801100c60eec01380030029009e03181f9001e009400880270b0203d401986bd013e2ad2031c0250022090c031800f004a090c01380110e02136c2c080f5143e1af42b0832514020f4c1da8d0b206a006483e863510ed045e1dd801581ea392c21287b50aa240543748695002a2da204fc3bb0826243c13f87bb034a18d43f89249095e165a031c003143d00ce1dd84250a9a2dca012c025001e0a6c00682e3004a0a6c006800f02de030472a87010f5e045c50e82b70c8611242f8826d18fe09741dc40258e0200948048033056e018c00685ff059900ce8048007004a003c04f817102ae3b5437486950066003416889f7241a28020b8c007127e0adc031894709fe491419590a9241a2502084c59f05a2263a04fc3bb1aca243c1ca800c804b00942c486bd0016001c2c08701064a0f4c3fe900521de067c0b88536804b00340079009000e1ebc55a8d651439003e0078025013e000e35e8589043e1b8c27590890a66129c254823b000601fc3058e511a15027e162800f03e20362012c00f00370b140088b56801f087c37182910b1a006c35e80250212422404f84a922c2003c256410985220b140b78b5503f2283200dc29102de0b1400682950b1a1c0433282b70da2045c352801b128a262c08480e6852b003416287af16a905be205858d0dc6001c25e816e85230b1416b82950e020a4214ac2c5025a1c0414a42d785ae0b7e83c800685af0b1416b8701025e0b6e096829485af0b142c7800d05aa3b2c2ca880320220b5c380920d01de1dba16bc2c50c2e0b4a16ad009000d0b4e3d7899c852b0a544cd40a389ea12a40514145800e279492789be814742b421f81450146116403f414982162562084c80306be0edc0d7872e811f023c0848148859b001c4eb42cb88320e6a162c7090b450ae62a3849b10a9068e92c800c81cb0f2437086df22fa1a84072809703450ade26a80fb087e051424c807d01963c742d89140854f490c8828af48137026c36f42a5873e4aea14bc57f218107fe9108618803700345068b2f035e0edc2a38a490f4e1fc43ad859303fe133c00d8266852315a490686a5141a2cbc1f68aa684f315a432f86610bee1ad4042426b878a3432129c3fd0f1d06de0c082a482db0cfc1d0415d82ba2834597857116a905764e98a9515162aa454d82b50a9a13c20adc3d51f45054e2a389c28107423c6f280830489045e08b86d0826b470c847808302b504c626d80f501f610fc78e877300fa16c48ca40e187861b7a024c2431439004628c80110a8e17042ca880f0f7a038402487991a8e392c55340499c96012208dc5470b2a203c3de85c51a8e392c51840e18022151c070870d1ecd038600885470b2a203c3de85c5019b392c53240c5814603ea024c79909b6090c5aa80219f260f4c66480f50a9100463dc8243141a090c00887010e2e043401084db009203d43d780c505a2280450e87011a92199435f868b0cae35cc09d8e570109031628c8243139e27644e6855f06561ed427f901505161de2024c0110e020434010824309b61c5c1fb87af02360b445008a1d0afa1c0437184051a9219943458657083e158c09d84c305be144a008c243141a00841218049002203144ef82d100b62822062c34709b60f1c06280cd0e5245dc3d988510826105437586e90c6a0dbc6b586fa819b0f1c174824300b6278a062c24313a2016e174834705020f0c154803b179e19d2008c24314461ebc121827d143a0f1c26d824300b603145d68e1b00220a2c2a289e6818b090c4f081b701c227d202dc0f50486136c1a9864704be3e046a683f5189604d413586310a1a0f941608e8d07b605b402d83a50a8a47444ff40498042136c12180490f5e031406689ca818b046c062813109f648742ca915525220ae2098c3c7048626e44de81b703ee2702062c34709b6)) (q (ReplayFast.packedGroup 6 0xc5b092651501006e001801b0f3226ba077c3e309b6008200dc0eb0006007c00b80271c961eec3f8880100360f8c5bd40eb803e031e0fc807580062dda034c00312ba49944d0401f8292005c00384b1003e000c013807518be07b43da84cf202a031c197904b0d361a6462f87b50ebe090c003859f09fe1f943de87b303da1ebc0df8003126a01a454040758486001c2cf80030baa257427d80ea80d3085c684822d030e05fc1ba80d5028604e43d482bb0c7620a422a82590f5609dc22785570a3a01d2019c0170962001a00fc01f05be052200fc01700060b5451387af240628ac42e82050f7a28542af900913e1005e00f801701de01a401984db146a46e43af8765100a21742ca828b0bad03be00b80f50f3201a4019801f154e15cc13f85510c6a340c55740698066007c1f34033802e09f400fc017003e078c6a380690066060404e8b1d0aa2027e07e8b128067007c5268017003e00cc034857d03c61e6407a80ef0146136c08b8e4b0f8a027a08bc4eb160e15446df85950c6a067c40140ef802e1e6400f806903c6351c08b8b0c80d3078c0fc8b1a808b2c8c2ae8b0c803f005c0198045003e01a40f48219237206043ae90c9013a404442f81ab0aa20904379873116720c140778b4c80d3089c1218171033a0d6c8dc81810eba096c3868ec0803f090c8238a1d0afa004450f80fd0f2e218c3b487b50de21bcc800824103ea1a9432481a50206283429c835b0e1a449400f40458066005c03484db02de04c40228a65175a386c0d8c28b0307154453740459a8e29dc26d800306b61c340228a6f0aa23b2492382ff1fbd011621f924b008904c600b80f50f3200cc034816f09b604c405184eb0306392c13f87b30c6a067e6b98bca83072d342a887c7248a36fc35281a50c6a492485241318f32351c5ab81310c3a386a0b7c16f02eb07e453a416f9a8e1e6407a858103f22dcc5aa8333013e1b1459e40698486270c3cc80f50b0228345d686e90dd6480c26d80110d2a18d450e8a1f202e19d48528d73031e1124253821b063e08ea019c01709b600cc0ae816f000646e40c08765013a21742a8828b16d900ce00b800302ba00cc53d80f500d2000c2b9827f0aa218d46818b6c8067005c0ae8011000607e454080170b0203d43cc800303f22d84199800303f200cc04f86c5169105c60f48b5503621b2a0b7c00303062dda06cc79901b1028e07a84d70145059e0018b7a82bb090c0a4c003144501a63cc802780062d6a00bc017152e46dc013403d800625bc4ef91b903f217143af8abf1586201407e82f91565009e0138017007a05740b380690b3e0522034c0b300d1059e49e926512c9057600189df24ca2ab201ec03d002e28d20a4c1b3154d01a62e289d2804f00f400b80070b3e01a4013864702920fc41a88a3507d20944386842107be0bbc069822d0eba1d7c42f880522da215454e4149946a2a9c059c217065e317c96c84ff0f6a1a9c355851b1af6497c325816680d3001c2cf803d002e000c4b78a3900d22afc0598aad07960fa43868175156502ce001832f20961c64684869509a205e46198ab280d30524003403d802e00f416a80b313ae0adc557855100d2039e7648dbf0e1a192431a8dc08167005c1f389d680d3005c8048595101e1ef43b18aa6807b005c084402792d2005e0348027002e00f405980e70b3e00345268acb01fa11f458940e79a8e27da059c03d004e32c408587690ebe02cc2cf812d1cfe3b54386815c816701a40138017007a02cc658876d10ce1bcc325810b237a17f43b4901504321a9c6f884091a8e146c26787d702ce1c82059ccb10ed215f4059800d09d61b9401240b3800637c42048d47099e1dc201ec027002e01a4059800d0afa256407e87970ed220141208595083215444d14017804e01a4003859f007a039c0b7801702e2405442a8597099e0a2c589416f800e000c0b783e90e1a0f2c58c817589a2083a073c03d000e167c0138069043232c4085876920221db4401886710aa039c6c891bd0de61aac353864b1daa37c428d87d70946059c323864114b209445314167a02a1d7c11686e90dd62f8c0b340e7996240444018855000610242678a7b040e2db201ec027000e167c034801b1b22039c4ac898f1346094401e899a81cf13541038958804f01a407390091306009c15b8acb11da2c4c2688444804f039c01341718432200c402885f22ee095c80a86f30de236fc37486ab0d4e188c34d849481cf01a4073859f025a05c408582b71daa102426885e30ee905c60038219056e006c4bb894913460ad42a88e1b0b2a4b4c4cd8803131e03be1df80ee81cf01a4804800701ce32c4808880310aa05c415b8d47021646f43528d911962404440188550f66001c4f389ff065a10542f08a0a82e3000c15b8d471435039e80480070a3201a415b894701ce351c0038729127d039e0018d47129d02ce6a3894880bb36441fa829701d2064c4c583c5037a03e40e380b300f6039c02e880282df000c52a81d716210576532924315b501a6034815d02de05c40ba8a4f03ae09940cf8007033a27e40e0c1810e1a3aca0cfc59f07e20d446c8841b15fd05d60ba859f000e07e482389ba82eb1aa403141718006098c52a416f82ba32c43b48c7d1daa46dc5aa416781aa1764228415d9352052400383488293) (ReplayFast.packedGroup 6 0x5400b801b09a21ebc50e82b7142d006e00787190e723bfc19486a5049d005e0078017068a10aa00bc2d51419005616a81488027003c0098243003600544eb8e13143d005600780130486005400b82e904320bd44f488990622016c500845f09260d7c1cc401b8022004a00bc0d9002500560ae80139292003c0038dd5001e001c25e8017002a0b7c00f8013003e0f1c003800f0f5e0cdc4c84017802a003c00384bd003e0b4c02e8964802b007c0078007097a0af41fa800312de1ebc4d9857f17a2064c14b89a101d20b4419d8997080206f42e98f9b038d003e007801b002a04cc00b85c5237200343af880503f20be404f808e802b0054386921b00c5005e059801705fa005600d800f002a01b41dd8e4b0f6a1eec3af90150fe246e43658a4f084a165c2a884cf0e65005600d81e5002e01b4062801509b6008403680c5002a006c00b8f9307a600cc0f2800f00ce01146028383012202bc93140c58036392c3dd87f10d96003c17c808f056e2c4a047c00f1635005600d83bb001e00542128551056e2602033c067003500ce00d800f0a8e15cc584401b801e006c4fb801f800e090c2cf401b8036003c01989f68037007c00d8011001e01b404780b309f6165c42a84cf040e2c4a059c00f1499023e007895309f6165c17884cf040e2602036c00f1611018e0078982803f006c00780630d522c6a00dc00f00360b7c4fb401b801e1ebc58d4015801e07e44c2400f802e006c00a81e5003e04cc00783fd011e02cc2a3854d0aa2167c00683cf018a15f4275806d10c61bc435292750f261a540668a6f1a6a2b92066d06f21ce03ea062ca7515d6085c8dc85e5056a1d748b28b3c8167003c073801a811f005c17e800f803e005400780cd01de0be42ca85470222392c3da806d8ebe40548dc818d14dd003e00d801f0266005400b822100da003c2a38551001a162c03c8e4b065e1ecc42f86f10d4a08ec15b80052112412c25480478d2a011a03cc2b71699003e036801b003e04cc00a8017001e00342c585730266003c2cf800d0b02079456d832d056e2d3413381d10126381c71186771c39003e2b989011b7e165476487c710062024007864d0c961a9c15b8749065a18e45a682670876052c04780dd01ae119c1b084e702fa06a40b5406d8036007c099801500da151c2a685510b3e2d5448f8aeb16ce0eec725832f09aa36740a787b304fe47f4324864d0c96217c31a85d90d2a1a64378867d07d6111c35287f9103e1b7414c829f0d662f843168cf104163462036c01500cf03ac2ca404f900a203c3af87bd2372392c0fc8a66803f04c400a80170036019c059801f06b6136c036857d00f2004406291b90b2a1d743b2855110be217437886a5027213ac41d856f070a03c4027816482730a2c5b440c58262005c00a80670166007c036801114ee094c41d8595039e04642a880c514dd04c600a801700ce02cc00f806d0afa00440f288050ebe40548dc8a770dd2094c27581178d2a1e4a036c06d0d9607940ce81c114e901b6402875f237205d200fc01f00da20042ca89ab0aa21d2c4ac406d900a1d7c8dc8958803f007c8dc875f100a01b2059c01500ce005c00d82050f3226ac2e482ec80cf005403380b309b603bc08b8e4b0f6a1d7c80a91b9036215ca08bc0ef019a00442ca855102232d5c53280fd169903be06686cb16aa499453a40cd900a203c3af87bd23720332059c067002a266c932895880cf00540f28017016603bc059801500ce16542a882b7134502ce00a81e5002e02cc0088f93199230141e980eb0d9616542a88b7316ce0244025926281d7203c3de8e4b03e102ce033806d8d9626a2033c80f0f7a392c4cd401f83f2256a00ac01b00da00540338133003e270c8238a1d01d627a4059859e81d70b74926847d1a6a18d42678785142d02ce44c82c907d2003c42a8a1680cf005400f87b91291007e00380150962005a00ac06d002a007c50689c3065e1f4438c8d0913d213440bc81b70c8e019c50b401f803604cc003859f003e0cbc62f87b50f7640543f8885525b602cc38c8a75045229ba00fc133000e167c53289010d522d542be8111099e085200ac06d0036005c08b8131003e252400880151386085c50f89e909d649ac3168a00802b005c0018011051a165c267822101ee191c3b383531ae6429423284a70cfa19243318d7b0c1200544e3401f80da045c098801f01d6084407b85f4803f01b400b81170262007c49d86a9129504c600382430b3e1ebc4d4895909f60bc42cb84cf040e268a08bca0d0486266a007c803100a217c80a86f3001e1bc208ac1c30c4101b600b82fd00da0b54506832f18be1ed480a9203143a1ba437587190d2a18d426784d11872285a036c1150f3201b208ac01700da090c80484db141a03ac010c3e3004103ae50e811513d101b600b801f0f5e26a416f8948803f167c001806d1291006e001801f03f2006c09980eb022e003403a8025237203f43af8805026103ae00b82fd0036000c00f80eb004e392c3dd87f1056e04c617c8b6c80d3000c0f2895d0b8a46e40a3875f01fa201444489a6803701a400d8017003e07e400181e516ee15f40988025030234e434a81670d6e094a098c01f0036045e001861280d3006c00f81f9000601a408b84db004e392c93287b5202a15cc14585ec822f))) (q (q (ReplayFast.packedGroup 6 0x1ef4401885f0026000c03c9127084a05143a9859e804f00cc00d803700ce13dc009800f008a36fc2ca8635100a201c80a83130dd21a5434d869900b6167c00684eb213e15f480b92d50f2605e45e78059033200a408080690116009c03f83b70f8e0804352809324ea2aba03fc07f1479022e009800f12a201fe1a280c880d3004c4e1405b806e00cc2ca880310be004c302404580ce004c00780030b2a200c402880f10be40543de86e90d2a011452b820d137e4b4c0068a3109d614ec22592d4808b004c03d84128067006c01b80670026000c022840d00b6011c019800d09d603f42be86e5100a166451185a700d1016e0338013001e000c4e58a6112ba0edc02d800d00db1c34072405b8006004c40081af100a201c15c9015062629cc3748c5303f9011600d803700ce000c036808b0b3e003402284eb0b52016c2be86e521ae1ed472589f080db004c00189cb0ae629b2033c0670b2a201489383cd1e5d019e00f800f000e0af4009806700da0fec19c83f10b2a200c42f81b922da40fc517406d80ce007c00980030b2a200c402885f202a08343748425259e1f1a033c01f000e004c007800314c21654401880f10be1ef422f8dd50419011e047800e806f011c01b406398d2003a023c2bf001d00de0078037008e018c0338595100a1d7c8dc8a0c80c700dc036805c808f001c01b8063001d00f60ca80aa806f011c03f80370116167c006804524b2075c01e408b800617142ca84fb142900de001894f134200dc2e281a280ff011c2ca8805078a449c79740478026000c536807f1396011c009800f0b3e010408d407f801e1004003828124d2206417286590d2501e64a2845f1285016e0019265129d00de001894f03d225ba019c0030b8a253c92789f0804b004c012401b801e016c00d859510062014407885f0ebe1ef40198079237208b4882916d01a6280c0038dbf224e18d42098c79166100ce009801b0b2a203c3de8805202a200c42f805b03b2117c8b68ec9003e19240198dbf0c6a1c346e040338026013c4df401b80b6000c03f801b006600dc3b2885d036a028a00dc07f0006007c04f801b03d5016e009800f0b2a2014407875f0f7a02bc8dc822d20064414069805b011636fc89392430c6a104c4f58c790641016e02d800f00c6001a057c05b0026003c0368727057e299a02dc013001e000c2ea807f00b6007c04f86a903d6075c0208abe80b701fc0018033006e1d9442e805b0147000c2d2409f80fe003c003808f86720fc4217859480ff004c0018a8103f21ebc00f89ca80f70eec31540798b3e007c0098595100a1d7c8dc9003220a022c92789ea80db003c033c7c7084a3b2405c84fe80c74a5c764405d8026299200dc5cd0035011e001895d074e2912019c0030b8a00ca022c013000629b44d0924f15c500de2cf801f000646e4153894e80671aa4513401b8026000c53086a91691004e0078013006600dc05a805d0036087c171800d0b160adc00290891c96129c3da81a1202a011a019c01b00260eec0078033068e136c25c804480670174019801b0026392c3dd87f100c60be415b8aae80c700cc4b4405d801e004c00d83bb05ea031c7258d9d0f661ed43dd885f202a1fc437886cb0bfa40d437486230bb21a6448f849480b707e45bb40458066042201bc123218500ce00d80130776003c20992bf0f66040c8618033006e03d41a384db02be0114112807b00fe342c1e9811e806f00cc007801300360eec20987b31aca086417a800d006e095c15b8c8d224a05a411240458066004c00d83bb121e06941998d65000600dc0b38b43014603d42c086c522d244940bb8236806f004c00d83bb121e06941998d65000600345a18e25001d00ce00d80130776104c3d9885f00661bc43528d9d0c921eec3f886cb257e040c199800f04de2cf2019c01300360eec20987bb0fe21b2c48781a506663594001800f169238945c040278b2a200c42f90110432090480086f30de2095c08281a70bfa188c274401b8036004c013855100f207c2013c0330266003c009858103ca087c2ca8805202a1ba434a81f1056e001401b8267004e003427590170b164b540cb818f045e42240e880c30956396a013c013004e003c01b85c900822cba01bc013001e0ba401981f11b7e165440290150dd21a5415b869b026600dc00684eb04ce3d9c7a885dd25aa19ac5e784b71ec63d7c083868f0b7d00de30080128067009c00981f9001e00cc2a38551008a03441a380b516aa0adc5a88aa500b618d43758851202200dc78b8b2c80b713ac26d80f50b0219d42648d730892129c5e5831f10a2011e11d80470dd101164ce82b7133100ce00782e9004e16546df8803100a18d4808885f202a1ba434a8033133603d41a3801109b602d433a8d03214a35cc2248bcf0ad6129c022805b01922a2a02dc013001e3c5c800887b0de22ccc0d2912520a9011600780b5068e02545538e570d1221ea019c1f10025009e013801b8aaa003a00ac40102d9004e00a82d50026006c00782f5140222641da82fa8037003c16a85551419005e2cb8803001e0bd410c8257088a27a2009c01505aa004c099800f0702005c00d8033001a1b1431f84d1001e0bd40ab812b0dd21bac901859500021a6c34c85530fea1fcc415883f0d6616ac2d7863b06620c42019c01305aa) (ReplayFast.packedGroup 6 0xc4cf897b06562622011c015001a008c1e585091baa05445e6850b006204b41b44023802a00340218015001a008c1d183f5006e038c36380e9004d00de1e68015001a008c1d18049057a0fd411a8509009e03a40f382310ab605e4101803706761b1c94a8cc10ce20e3a01bc003133e26541da8036809f072401885070a72084c22d846080930e8c1fa86c5039609342ad80e9046d008e1e68015001a008c02480e324a60f7c92a928507ea4a9407c834d05dd01261d1812d06d2009e1e68015001a072428482930425008e00a800d086e04b400a800d07460da40e485390ab649241fa9005004e01f40114037800626540ef89b080470e8c00a800d06d2008a013c19103160dea00dc00319622c7a00ac01b0a62005428c870b006e009c022c341079a4b2c20e917d097500de00d8015050601ca01ac5870851006e00a833d0006009c0038015006e00d4174801b15462a441da8331206247f480e8abd0d2a2b140c9916b0ac6095200dc003000e009c00d40378006009c0038015132a0d7c1da803512da4a9c01489b4804f005417480268067000c42e87bd1d262bba014c70104f1009e2c083c506820a0c18c828124e6032c154803b05422f3c86180cf0995007e934828105ca025a00dc2d11681005600a859b00062c7c001801b004e002c197801f000600cc5be401b8066009c005832f002a070c79083c50ab200dc1b680290d4a000c5ba80032062480c428885910be1e2c3788af700360112014cf210ab20f1492b81c3080600a2023c00316e9011600184e524064824428854110be084c37880bd16e100de790855924ae4a141e281c303ce469c07c403381be0052017c00315dd009e0018027002900a608a83ab01020f548758236804f12d45ac402580062d0200fc79f1681005628b8015002d006e0bc83770ec208ca00bc0031571005628b8003163e005428b8ed50015005628b8013a36e001a008c00302162c7a007c003163d002e00189ac8013000c5be400780062d62002c6c519d5000e0078009000a001c1a384db001615f43988003002615448dc818124ca1d743b28d392022217c42e86950dd618d400884eb1b32144c287805903aa43b4552401180222da2009c7310afa003c1a3801309d61b9443187691b32090c0078e1313ad004e008801480070014003800900161cc400185cf02b9002e00390470012002c2a88b670016001c93291b90eca21743758635001e0014823834716aa1c34280400b800e411c0248004800f002400280070aa215342a38013004e00945378013001e135c21f828b10a221743de8e4b0066427c9258a650d421a7c1fd83431c260ec40dc8a34800f00a4002c0090026003c00380050016005c2cf800d003615f407e8797100a165c2688ae50fa201b4088401ba08e003c50e8551237249943b281f110ba0d1438686eb0c6a3c345b34017a08e151c2a28a1d005e285a005c0050012001c823800f001600344a48551237249943af8765100a21742cb86eb099e18d44d180fd133a0d14876400b8a32151c4a3802f1295001600580070012004c00d801f0b3e003401b8183000a004c4e0854b09a227142cb80170afa13ac40289b7202a08842c586e921121a542538793014900de00784d500d21534013843f213e492c350869f09da04ea013c01314e9007e00981528017001c0048003004a411c005800d00ea03f42e8400b8006151c2a287470ef61d0a003c00700160f2c031400b804e00dc007800700160cec27e8009003e00bc115401f8eaa007a01bc0270012007c2a28003006e2db4017c57d005d00de004801f0a7e01d2017c43f0252081a013c009003e151401780070016004c007802714dd00be003800b00261caa013c43f067603ec26a80a71d1a044c24c401b8026256200ac243143d0026007801b002a00240138037042e165440188050ebe46e40228343008e0d7c76487a90c920acc724802e808f090c4e880111c262812022c595100a1d7c88291b9202a090c8938011084a283c0768a10806f009c00d800f006e0d0c6df8ec90c6a192402340378036090c00a80270012011401b83b700ba003c203817b00b604847db80130b2a201402790150afa13ac08b86e880bb004c2128a3080b7004c2128a68806f004c01b89be808b004c52b803780f61092019c01314ed002600a801b006604cc00480370089011e26d89a4808b04cc00482430026003c4de85951d92491c40185bd0c92040c1c689bf056645d2004c219001e0bd404e8595030e05fc40188050012181a01bc01325a6296a019c0150036090c00980030066043c04e85950302201451380110afa1e5c51540338006272c9698a60802b006c00a85950bf600ca017c00f1b7e18d401782cc8067003c17a8133042e200c402875f045a400c0c3817f001246e412180330022369c27d8a10806713ec4e94009a022002200ac01b0bf60052017c0f718f1005600d800f002600cc00a8da714ed005600d802f004e004c02e8e4b0f6628d442f86f10d4a003c80880148067004400d402f803600a61218068804f006c01280270a2215f41218003002228ac39f8594804f009400d85110486000c0878a268037006c01b80670066009c2ca8803100a217c3af91b90052011c022802f00190116001916d0eee490c4a140298b2a20143af91b9101e)) (q (ReplayFast.packedGroup 6 0x19203cc08900c202aa034cf471e7603947a9406580ca288a033c22107ee043a032d17300d9018604483b701b1013e027805a805b0bbc16083c3012a00b2027d265000d011601280ed06be08f2014c0070022005a00fd18300fd00060008143000d00060228007066200a4027800100660ca400f8a4101164874093404f803e019a022c0070066016c0008017004a0ed422f8e950f6604dc670403d812e133200ac015001900d6260806480471954155400180c20ca48f280010266009c1e680231caa1314060402380460cbc0034023800204cc013802300e601e4034921d208e032403983cd038a00341e386f10de6037c3528649022a1b7421e828902750006000840724a600d48e9832901620b6438583cd050a46ca000c32923ca00cc2038221062a0a0c1e68001049609142b381a5037600f409583f708460fbc1618125007e02c4138813d0f3a044201ec283087215e2000c3cd062a316c0998329001a1fdc203812300020af421c809f024a084c01e804f017a1b340814001879a0ca48f28315026600cc62d800d0fee04ac1fb80450202000436e86af0d2a01f469a806682030f3418a87f718b6101c36686cf04e604049388213007a02f40418103889a00aa080c123079a101c110812502e60c5c01f40f5804a0ed400340dda3861a1c0b1402b80563d2c7af80dd1e7d00ae08080f500563ce2080cf4901ca3cf2015c483005503f623f802a81eb11dc01540e788e600aa072c46d00550376235802a818711a401540b9891a00aa051c4890055027e845809e800b10040024043881a010a010c8150041028692b860280c70d340314033826600ca047c5c70411021e38283bc805b100c13440198032066c38186bd22c602842ad808709ba46a200cc56d0536023c06186bd000202e4005858907221c0412a8665064a04b409c83d30146037400c907d20fe00b473140dd9da60372051c0b30022028a06ec19d0006397a05ac0e724ca02d2047c12f011d02261dd808881af484415840d1806e0092047c2610606001c14d800f0186034404580e5006e158404740d18186003c068829b0ada01b41af832b01ea035c34e81850cf103462b0802481870f34380923a81730c0c00340a78a9e00aa027c04f188502862c181168127024c015406580ca177c3404031815a0284018404980921284015409fa32e460c18e409d822619f204dc0ab1d2a0272044c3b5014501fe24f81070055014e3dc805300a2209c0d28e13024239148af809b22be07940908827034a384c72283470db201fc044809b8156027c05181ef014d0226932806b81720424035407f80fe01f406e81ef0185019624e89930055017e02f802a806f0d7c1dd80fc805700ac25f803680572d3401b917316da051c4d1806500561bc443487bd1d262b92032c14b155e05242068037028e019453780330d4a086476a809b1d261ecc3da8a171626404442f81450666090480086f30b062ce40818105034a19242fe903d0112449429e84e30fad026e0158ae480cb052401587d115c900ae04d8149081a00dc0a3803314de00ac59c83c50e16040489387b5082a0ca403280368057051c01b83c70056003204dc14b013629bc0a781db155e051c01b80d116cd053e0a489d505d23b544fa409b829600dc932814f13aa136404d414fa4ca411c50c414b80c200da068ce4b0f66217c1dd8d650de203444874149828e268a04dc0370e1615dc15685630dca218c3b487b50de61bc48008415082619241c3832907662ce404d867e828f138401b41458e222da2068c1a50d4a0b3c006406589b2191c0324003800602740c480d080ef1b0c32e828f0c2900460088145241a0c1c03b8008828b392c3d990111e2e0092008c011028633140d64143865e003a09cc011002d04c6198802e82570364198808e8253137c05d85f502c61a043418121023a1954220411f8b1604746e4410f854a0fba085c0031d3104262e480d8820f041c0858109021e385a08dc2ab05620e742e141178f961672088c07f208e0332087c10b08e63882085c107021212242388e18821312342458474820f1bf471c848f08f23fca080d05f110103f611e80f481f7487437885fd20961f9434d862304b220a431d40818102499407240f98ade0e12077c54301dd03de28b802e81eb06ac18040ef8776061413d401f803e1ae41b840ed804a0edc03640eb8bce1a0a001c00314fd03a60018cf281cf000c4ee40e5800627ba071c0031531037e0018b0281bb000c52f40d980062cd206bc003157903460018a24819f000c5a340cd80062d7a064c0031649031e0018b78818b000c56040c380062a0a05cc00316c502d60018a368167000c55140af80062aaa055c0031425029e0018a288147000c503409f800628b204ec0031391023e0018ad48117000c548408180062b8203fc00314d501f60018a8480f7000c49240798006294a03ac003165101ce0018b0e80db000c510406b80062d92034c0031655019e0018af680c71914946405d80fa118a011c1330045016e0018a7880a3136c1d7805100d5013e3c085270001010e00189ad00670054006804300062d6400a800d0086008c00a800d009e07840018b590d2a00cc374404f8066000c95140498cd20b1c024848509023fb2024c48d1fc9009e0138003159d00de0018b6a804f) (ReplayFast.packedGroup 6 0x280030e160002002c4d90001000e2d080018002002c1ac800700220f0c00181f7011e0a04002831b055201dc2f4803c8007001c3238013000e18d43f28013001a004c0018009001e001a006c00d01160cac071400380220f0c000800b0cb6000a008c00100160144009840d0021001e000800b09b61bdc3868007001a005400b40058d8a0f0c1ac8005050244ac1b2803f0bdd0056000800b09b61bdc38080510e1a0d6433e86490012363c004800d002e00540188d9c802b005400c400f8c6a003c5d686ea80331924000800b06b2003c5d685f8802b005400c801b0002002c1ac82810449006e000800b002a0d641d9823e8033003400b4015803e0046036801d001b000400584db002a0d64006801102c60594157873d056100460068001001646dc26d8015017602dc03c8f311e5a028c797400d8002002c006811f0b16136c1ac8011048e05840e780f080230004005800d002a004400c80ad0232053404883d31f26006a00cc4db06b2058c0b28019006a1bda00cc35902c61b4c2b7804900320e12008c4db06b204a405d85f510c21b4c07c8162801b000400584db002a014c1ac800d017617d40b1811d00fe02748338022801b000400591b709b60054006801f00f2004200fc00100c900467988f2d0172039c6f691c31e5500360088001001646dc00a800d09b60d641d983cd01ba01a400c844d0042016c00d80d301363a54035401b8002002c00a805b042e46dc1e683b309b6014c1ac81650546097c07b86a3206a01cc06c82b524f202aa00cc359015a009a008c5b70002002c26d8359002202ec00f8162802300040058015001a16e42db84db00a60d6400885e721fd0046015805d0091003626d83590e020064060812901ba03ac0154001a36e001c006805b000249940364001801a016c0038011002a1f4410b8001079a10543f2904b0f661ed42ec86950f42095c3af86dd045a1a9406d80d5004a1d7c801821702fe00e41c987fb0c4e01bc31d882d08dd0046003800d002200041e684150f66404400b801b005e03d461a401180da004405a400d800e04cc021806d0022005c0998033001a141409980070086003403683bb08261edc18980330afe00dc8fe8695202e05e4016400d802a00a43808133000e010c03683bb08261ecc42f800d001245b40124029800e00ec01481330c320054036806108261ecc0048d310d4a1b5c34a8880807b0ec401e4029807600a4036403ba5961a54000904b000d00de0988006805b15fc11082b7012607ec0d280a524ea087413a402780aa059200ec007004a0ccc00b40159caa46bc020801d002a00b400380470016009c20a87b50096016c15b8037012601b201bc015005a011c00e80070016009c20a87b50096016c15b83c30d5a1b24201804501c200dc02681d3039a032c02786730075013e1118de50cee0ac45e78058809b0f0c2be86ad075a0eac0ad8289050e0d9404280cb04720b9c0cb867701ad01160168007008e009c3528044806f0f0c15b857d006e0eb40ad82871f0a056201bc3c3056e15f435681d31f223e1405f8239089601341ea80370c8617c2025c75f2486020201dc085051200ea023c007003a02a40174037880639841d483ab051207340388085019616b2016c0370c8e0fd407f834d00c600b2022d2d90011005600e86c10d92005401bc02f000d00c61dd806c803b46bc003802f07860bf401983590142046419a801d039a00c403d401d85fa00cc19a84030492158c2ac801d046647240a0401d85fa00cc201824906b2028492c801d015a05340aa80bb026a01a48ff8d72803b011417e8033006e0d6405080530806011c00e860f06b2046c5e792b50ce9011e17e8033080609242ac833506b202840298141070a08dc02b811b02b501168d78051006500de1ac80a1023203cc5ee83d90ab2012a019c007008e00cc0ed806c8067002c019805b208e011a001c0030e0e00dc00182f70032017c022840500da1afc9068d490c92001c023804f01160314071832b0a860eec0c285030d3a0ad43f5837f07860c2a027c0ef018d0116036800305ee00dc00c805f021a011476580af019a34bc06c4045808a034404580c501660ad455a854309e1011603a80c901de038a001c01900be013c3849153000606741e48044809f006402f804f00a201f2022c08701d207740468e9a806f0144033917100f2020c02f8019013201440369171001e019c074803701120114003408980da03a406280b30a061d5c09f4045a00240443d98045081d00de8b8805100da026402f8067156a033401b80c88107017c033809922e2014403680191d96020c079800f01122ad401bc037019d02262fa80a68107006402f807d80da0774074819d0215019e332834f0ab22f74027405f8e5a186402f872d001600cc027858d08161b8c38087f701821b4430d8d2700c6019a03dc35909b603c40b2405f8e5a07fa02cce031c0a0394704404b86b2100c92c81f3009601640b284d50106017a034c06900f63cfc0618f4a80f703f40738f38805f01ec017805b0fa2002c932805100d901ee02d926500da0194027800900b64994036807b0592000420a904b0f6a1a6489380fb1b390196028800a809f013c72a8701241a0144005812d027239fa027c6ef009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30070 : (runProg 6 (evenMask 217) (s30070,get4 s30070 0) p30070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6425 := (m.poolC false [18, 51] [12] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  intro h16 h26 h31 h39 h46 h47 h56 h62 h64 h80 h84 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u90 := (R u26 Z1307 26)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u26 Z1507 26) 29) 62)
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s30070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z591 u16 16),(R (R Z4994 u39 39) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1590 93),Z6096,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2588 49),Z6809,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z126 65),Z4022,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z967 84),Z5177,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1831,Z6260,Z1831,Z1831⟩,⟨(R u120 (R Z2891 u116 116) 120),Z7082,(R u120 (R Z2891 u116 116) 120),(R u120 (R Z2891 u116 116) 120)⟩⟩,⟨⟨Z294,(R (R Z4521 u39 39) u103 103),Z294,Z294⟩,⟨Z1160,Z5526,Z1160,Z1160⟩,⟨Z2156,Z6396,Z2156,Z2156⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7412 u16 16) u80 80),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u26 Z471 26),Z4816,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1360,Z5842,Z1360,Z1360⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6558,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3503,Z7491,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3795,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5031 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1656 u80 80),Z6140,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z6863 u108 108) u116 116),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u84 Z173 84),Z4098,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1027 84),Z5251,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z6302 u16 16) u80 80),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u124 Z2986 124),(R (R Z7190 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z334,(R (R Z4623 u39 39) u103 103),Z334,Z334⟩,⟨Z1197,(R (R Z5565 u39 39) u103 103),Z1197,Z1197⟩,⟨Z2198,Z6432,Z2198,Z2198⟩,⟨Z3325,(R (R Z7430 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z510 u90 90),Z4858,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1400,Z5976,Z1400,Z1400⟩,⟨(R (R Z2486 u80 80) u108 108),Z6592,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3572,(R Z7516 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3852,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z5094 u39 39) u103 103),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u102 Z1750 102),Z6182,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u102 Z2770 102),(R (R Z6944 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z194,(R (R Z4222 u39 39) u103 103),Z194,Z194⟩,⟨(R u93 Z1077 93),Z5298,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1969 102),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 Z3033 124),(R Z7237 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z365,Z4737,Z365,Z365⟩,⟨(R u120 (R u84 Z1234 84) 120),(R (R Z5682 u39 39) u103 103),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z2244,(R Z6470 u116 116),Z2244,Z2244⟩,⟨Z3382,(R (R Z7448 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z543,Z4911,Z543,Z543⟩,⟨(R u84 Z1447 84),Z6014,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u113 Z2512 113),(R Z6640 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3632,(R Z7538 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z883,Z5137,Z883,Z883⟩,⟨(R Z1814 u103 103),Z6220,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2831,Z7039,Z2831,Z2831⟩⟩,⟨⟨Z268,(R (R Z4338 u39 39) u103 103),Z268,Z268⟩,⟨Z1133,Z5459,Z1133,Z1133⟩,⟨(R u120 Z2076 120),Z6354,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 (R (R Z3104 u108 108) u116 116) 124),Z7323,(R u124 (R (R Z3104 u108 108) u116 116) 124),(R u124 (R (R Z3104 u108 108) u116 116) 124)⟩⟩,⟨⟨(R Z403 u80 80),Z4770,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u29 (R u26 Z1260 26) 29),Z5737,(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,⟨(R u109 Z2317 109),Z6516,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3455,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3455,Z3455⟩⟩,⟨⟨Z563,Z4952,Z563,Z563⟩,⟨(R u93 Z1491 93),Z6062,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2531 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3689,(R Z7684 u64 64),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z605,Z5001,Z605,Z605⟩,⟨(R u93 Z1594 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2612 113),(R Z6823 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z130 65),Z4050,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z971 84),Z5210,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1835,(R Z6272 u116 116),Z1835,Z1835⟩,⟨(R u113 Z2921 113),(R Z7088 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z306,Z4531,Z306,Z306⟩,⟨(R Z1169 u31 31),(R (R Z5534 u39 39) u103 103),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2171,Z6410,Z2171,Z2171⟩,⟨(R u120 Z3299 120),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u26 Z478 26),Z4821,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1374,Z5942,Z1374,Z1374⟩,⟨(R u109 Z2420 109),(R Z6566 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3528,Z7498,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z5042,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6148 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2693 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u84 Z177 84),Z4122,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u84 Z1037 84) u116 116),Z5261,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z6309 u16 16) u80 80),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z3012,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4631 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1201,Z5572,Z1201,Z1201⟩,⟨Z2229,Z6440,Z2229,Z2229⟩,⟨Z3337,(R (R Z7434 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z516,(R (R Z4876 u39 39) u103 103),Z516,Z516⟩,⟨Z1408,Z5986,Z1408,Z1408⟩,⟨(R u49 Z2493 49),(R Z6602 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3589,(R Z7521 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3857,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z773 u80 80),Z5104,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u102 Z1755 102),Z6192,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2787,Z6949,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),Z4230,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,Z5421,Z1095,Z1095⟩,⟨(R u102 Z1974 102),(R (R Z6334 u16 16) u80 80),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z3042,(R (R Z7295 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4743 u39 39) u103 103),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u84 Z1238 84),Z5692,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2251,Z6478,Z2251,Z2251⟩,⟨Z3395,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z547,Z4916,Z547,Z547⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6024,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u113 Z2517 113),(R Z6658 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3641,(R (R Z7551 u64 64) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z921 84),Z5142,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1819,(R (R Z6234 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u120 Z2870 120),(R (R Z7069 u16 16) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z281,Z4374,Z281,Z281⟩,⟨Z1142,Z5472,Z1142,Z1142⟩,⟨Z2107,Z6362,Z2107,Z2107⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7400 u16 16) u80 80),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4776 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1304 u90 90),(R (R Z5762 u39 39) u103 103),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 Z2321 109),Z6528,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3462,(R (R (R Z7474 u16 16) u80 80) u116 116),Z3462,Z3462⟩⟩,⟨⟨Z568,(R (R Z4958 u39 39) u103 103),Z568,Z568⟩,⟨(R u93 Z1496 93),Z6072,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2555 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3703,(R Z7741 u108 108),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z615 u108 108),Z5006,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R (R Z1628 u30 30) u31 31) u64 64),Z6118,(R (R (R Z1628 u30 30) u31 31) u64 64),(R (R (R Z1628 u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2616 113),(R Z6842 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z148,Z4075,Z148,Z148⟩,⟨Z988,Z5217,Z988,Z988⟩,⟨Z1845,Z6288,Z1845,Z1845⟩,⟨(R u113 Z2934 113),(R Z7106 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z321,(R (R Z4560 u39 39) u103 103),Z321,Z321⟩,⟨Z1180,Z5541,Z1180,Z1180⟩,⟨(R Z2184 u108 108),Z6418,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u120 Z3310 120),(R (R Z7421 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z496,Z4842,Z496,Z496⟩,⟨(R Z1381 u31 31),Z5958,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R Z6574 u108 108),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,⟨Z3545,Z7503,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3820,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z718 u80 80),Z5062,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6156,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2720 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4158 u39 39) u103 103),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1041 84) u116 116),Z5270,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u102 Z1957 102),(R (R Z6314 u16 16) u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3020 u60 60),(R (R Z7200 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4651,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1215,Z5656,Z1215,Z1215⟩,⟨Z2235,Z6454,Z2235,Z2235⟩,⟨Z3351,(R (R (R Z7438 u16 16) u80 80) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z524,Z4884,Z524,Z524⟩,⟨Z1412,Z5994,Z1412,Z1412⟩,⟨(R u49 Z2500 49),Z6612,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3613,Z7528,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5109,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1786 u39 39),Z6200,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6954,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z244,Z4251,Z244,Z244⟩,⟨Z1105,(R (R Z5446 u39 39) u103 103),Z1105,Z1105⟩,⟨Z2048,(R (R Z6341 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u124 Z3082 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z383,Z4753,Z383,Z383⟩,⟨(R u120 Z1242 120),Z5711,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2260,Z6486,Z2260,Z2260⟩,⟨Z3427,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z554,Z4925,Z554,Z554⟩,⟨(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),(R (R Z6042 u16 16) u80 80),(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61)⟩,⟨(R u49 Z2523 49),(R Z6666 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3647,Z7558,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3975,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z936,Z5150,Z936,Z936⟩,⟨Z1823,Z6242,Z1823,Z1823⟩,⟨(R u120 Z2880 120),(R (R Z7073 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u102 Z286 102),Z4402,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1146,(R (R Z5487 u39 39) u103 103),Z1146,Z1146⟩,⟨(R u109 Z2121 109),(R Z6377 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R Z7404 u16 16) u80 80) u108 108),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4799,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1315 26),Z5782,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 Z2325 109),Z6540,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3488,(R (R Z7479 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z575,Z4965,Z575,Z575⟩,⟨(R u93 Z1528 93),(R Z6080 u116 116),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2574 u116 116),(R (R Z6785 u16 16) u80 80),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3713,(R Z7769 u108 108),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z5014,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1650,Z6132,Z1650,Z1650⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6850 u116 116),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z4089 u39 39) u103 103),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1020 84),Z5230,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6296 u16 16) u80 80),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R (R Z7173 u16 16) u80 80),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z328,Z4567,Z328,Z328⟩,⟨Z1190,Z5550,Z1190,Z1190⟩,⟨Z2189,(R Z6425 u116 116),Z2189,Z2189⟩,⟨Z3320,(R (R Z7425 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z506 u90 90),Z4849,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1391,(R (R Z5969 u16 16) u80 80),Z1391,Z1391⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6582,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3563,(R Z7511 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z722,Z5072,Z722,Z722⟩,⟨(R Z1735 u38 38),Z6170,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u62 Z2752 62),(R (R Z6938 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z185,Z4194,Z185,Z185⟩,⟨(R u29 Z1051 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u102 Z1965 102),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u124 Z3029 124),Z7204,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z357,Z4691,Z357,Z357⟩,⟨Z1229,(R (R Z5664 u39 39) u103 103),Z1229,Z1229⟩,⟨(R Z2239 u108 108),Z6462,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3359,(R (R Z7444 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z537,Z4906,Z537,Z537⟩,⟨Z1419,(R Z6002 u108 108),Z1419,Z1419⟩,⟨(R u113 Z2507 113),Z6624,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3617,(R Z7533 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5128,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1800,(R Z6210 u116 116),Z1800,Z1800⟩,⟨(R u120 Z2817 120),(R Z6975 u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z255,Z4325,Z255,Z255⟩,⟨Z1114,Z5454,Z1114,Z1114⟩,⟨(R u120 (R u102 Z2070 102) 120),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u124 (R Z3100 u116 116) 124),Z7310,(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z392,(R (R Z4760 u39 39) u103 103),Z392,Z392⟩,⟨(R u120 (R u84 Z1246 84) 120),(R (R Z5727 u39 39) u103 103),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u109 Z2313 109),Z6498,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,(R (R Z7465 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z559,Z4930,Z559,Z559⟩,⟨(R u93 Z1487 93),Z6050,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2527 49),Z6692,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3663,(R Z7605 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3994,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z957 u20 20),(R (R Z5167 u39 39) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1827,Z6252,Z1827,Z1827⟩,⟨(R u120 (R Z2887 u116 116) 120),(R (R Z7078 u16 16) u80 80),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z290,Z4486,Z290,Z290⟩,⟨Z1151,Z5521,Z1151,Z1151⟩,⟨Z2140,Z6384,Z2140,Z2140⟩,⟨Z3259,(R (R Z7408 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z459,Z4806,Z459,Z459⟩,⟨(R u26 Z1322 26),(R (R Z5823 u39 39) u103 103),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6548 u116 116),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3496,(R (R Z7484 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨Z585,Z4972,Z585,Z585⟩,⟨(R u93 Z1580 93),Z6088,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2578 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3733,(R (R Z7797 u108 108) u116 116),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z593,Z4995,Z593,Z593⟩,⟨(R u93 Z1591 93),Z6102,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2589 49),Z6819,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z127 65),Z4023,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z968 84),Z5178,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1832,(R Z6266 u108 108),Z1832,Z1832⟩,⟨(R u120 (R Z2892 u116 116) 120),Z7084,(R u120 (R Z2892 u116 116) 120),(R u120 (R Z2892 u116 116) 120)⟩⟩,⟨⟨Z300,(R (R Z4522 u39 39) u103 103),Z300,Z300⟩,⟨Z1161,Z5527,Z1161,Z1161⟩,⟨(R Z2159 u46 46),Z6402,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3296 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z472,(R (R Z4818 u39 39) u103 103),Z472,Z472⟩,⟨Z1368,Z5856,Z1368,Z1368⟩,⟨(R u109 Z2409 109),Z6560,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3505,Z7492,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3797,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5035 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1657 u80 80),(R Z6142 u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2682 49),(R (R Z6868 u64 64) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z174,Z4099,Z174,Z174⟩,⟨(R u84 Z1029 84),Z5253,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1871,(R (R Z6304 u16 16) u80 80),Z1871,Z1871⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7191 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z340,(R (R Z4627 u39 39) u103 103),Z340,Z340⟩,⟨Z1198,Z5566,Z1198,Z1198⟩,⟨Z2199,Z6434,Z2199,Z2199⟩,⟨Z3327,(R (R Z7431 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z511 u90 90),(R (R Z4860 u39 39) u103 103),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1402,Z5978,Z1402,Z1402⟩,⟨(R (R Z2487 u80 80) u108 108),Z6594,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3574,Z7517,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3853,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z768,Z5095,Z768,Z768⟩,⟨(R u102 Z1751 102),Z6184,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u120 (R u102 Z2772 102) 120),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4223 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),Z5302,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1971 102),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u124 Z3034 124),(R (R Z7277 u64 64) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z366,Z4739,Z366,Z366⟩,⟨Z1235,(R (R Z5686 u39 39) u103 103),Z1235,Z1235⟩,⟨Z2246,(R Z6472 u116 116),Z2246,Z2246⟩,⟨Z3385,(R (R Z7451 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z544,(R (R Z4913 u39 39) u103 103),Z544,Z544⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6016,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u113 Z2513 113),(R Z6644 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3633,(R (R Z7546 u108 108) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u26 Z900 26),Z5138,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1815,Z6224,Z1815,Z1815⟩,⟨(R Z2839 u103 103),(R (R Z7053 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4340 u39 39) u103 103),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1134,Z5463,Z1134,Z1134⟩,⟨Z2083,Z6356,Z2083,Z2083⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7370 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z404 u80 80),Z4772,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 (R u26 Z1261 26) 29),Z5738,(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨(R u109 Z2318 109),Z6518,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3456,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z564,Z4954,Z564,Z564⟩,⟨(R u93 Z1492 93),Z6064,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2532 49),Z6766,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3690,(R Z7705 u108 108),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z612 u80 80),Z5002,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1595 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2613 113),Z6839,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z139,Z4054,Z139,Z139⟩,⟨(R u84 Z972 84),Z5211,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1836,Z6276,Z1836,Z1836⟩,⟨(R u113 Z2927 113),(R Z7089 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z308,Z4551,Z308,Z308⟩,⟨(R Z1170 u31 31),Z5535,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2179,Z6412,Z2179,Z2179⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7418 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z486,Z4838,Z486,Z486⟩,⟨Z1375,Z5946,Z1375,Z1375⟩,⟨(R u109 Z2421 109),(R Z6568 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3531,Z7499,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z5046,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6150,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2694 49),Z6903,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z178,Z4130,Z178,Z178⟩,⟨(R (R u84 Z1038 84) u116 116),Z5263,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u102 Z1951 102),(R (R Z6310 u16 16) u80 80),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3016,(R (R (R Z7196 u16 16) u80 80) u116 116),Z3016,Z3016⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4646 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1203,Z5580,Z1203,Z1203⟩,⟨Z2230,Z6442,Z2230,Z2230⟩,⟨Z3339,(R (R Z7435 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z518,(R (R Z4877 u39 39) u103 103),Z518,Z518⟩,⟨Z1409,Z5988,Z1409,Z1409⟩,⟨(R u49 Z2495 49),(R Z6604 u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3591,Z7522,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z774 u80 80),Z5105,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u102 Z1756 102),Z6194,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2802,Z6950,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z227 65),Z4231,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1098,(R (R Z5423 u39 39) u103 103),Z1098,Z1098⟩,⟨(R u102 Z1975 102),(R (R Z6336 u16 16) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3044,(R (R Z7298 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R Z379 u16 16),Z4744,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u84 Z1239 84),Z5693,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2253,Z6480,Z2253,Z2253⟩,⟨Z3399,(R (R (R Z7455 u16 16) u80 80) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z548,Z4920,Z548,Z548⟩,⟨(R u124 Z1458 124),Z6030,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2519 113),(R Z6660 u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3642,(R Z7554 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3943 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z922 84),Z5143,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1820,(R (R Z6236 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u120 Z2874 120),(R (R Z7070 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u102 Z282 102),Z4378,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1143,(R (R Z5481 u39 39) u103 103),Z1143,Z1143⟩,⟨(R u109 Z2110 109),Z6366,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R Z7401 u16 16) u80 80),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z429,Z4777,Z429,Z429⟩,⟨(R u26 Z1309 26),(R (R Z5763 u39 39) u103 103),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 Z2322 109),Z6534,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,(R (R (R Z7476 u16 16) u80 80) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z569,Z4959,Z569,Z569⟩,⟨(R u93 Z1497 93),(R Z6074 u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2556 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3707,(R Z7742 u116 116),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3767,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z616 u80 80) u108 108),Z5007,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z6120,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2617 113),(R Z6847 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z159,Z4079,Z159,Z159⟩,⟨(R u84 Z1016 84),Z5221,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1848,(R Z6292 u64 64),Z1848,Z1848⟩,⟨Z2942,(R Z7117 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z322 u39 39),Z4562,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1181,(R (R Z5543 u39 39) u103 103),Z1181,Z1181⟩,⟨(R Z2185 u108 108),Z6420,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3317,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z498,Z4843,Z498,Z498⟩,⟨(R Z1382 u31 31),Z5960,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),(R Z6576 u108 108),(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3546,(R Z7505 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3821,Z35,Z35⟩,⟨(R Z719 u80 80),Z5063,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6158,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2731,(R (R Z6934 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z182,(R (R Z4159 u39 39) u103 103),Z182,Z182⟩,⟨Z1042,Z5276,Z1042,Z1042⟩,⟨(R u102 Z1961 102),(R (R Z6316 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z3023 u60 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z353,Z4654,Z353,Z353⟩,⟨(R (R Z1223 u20 20) u56 56),Z5657,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R Z2236 u108 108),Z6456,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3352,(R (R Z7441 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z531,Z4888,Z531,Z531⟩,⟨Z1413,Z5996,Z1413,Z1413⟩,⟨(R u49 Z2502 49),Z6614,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3614,Z7529,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5110,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1788 u39 39),Z6202,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2811 u39 39) u56 56),Z6955,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z247,Z4314,Z247,Z247⟩,⟨Z1107,Z5448,Z1107,Z1107⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R Z6342 u16 16) u80 80),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R u124 Z3085 124),Z7307,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z385,Z4754,Z385,Z385⟩,⟨(R u120 Z1243 120),Z5716,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R Z2266 u60 60),Z6488,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3428,(R (R (R Z7462 u16 16) u80 80) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z555,Z4926,Z555,Z555⟩,⟨(R u93 Z1484 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2524 49),(R Z6668 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3649,Z7559,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z953,Z5156,Z953,Z953⟩,⟨Z1824,Z6244,Z1824,Z1824⟩,⟨(R u120 Z2881 120),(R (R Z7074 u16 16) u80 80),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨Z287,Z4474,Z287,Z287⟩,⟨Z1147,Z5488,Z1147,Z1147⟩,⟨(R u109 Z2122 109),(R Z6378 u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R Z7405 u16 16) u80 80) u116 116),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4801,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1316 26),(R (R Z5817 u39 39) u103 103),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 Z2326 109),(R Z6542 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3489,(R (R Z7480 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z579,Z4967,Z579,Z579⟩,⟨(R u93 Z1529 93),Z6082,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2575,(R (R (R Z6786 u16 16) u80 80) u108 108),Z2575,Z2575⟩,⟨Z3725,(R Z7770 u116 116),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z5020,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1653 u80 80),Z6134,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6855 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4091 u39 39) u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1021 84),Z5247,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1866 u108 108),(R (R Z6298 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 (R u26 Z2964 26) 62),Z7177,(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z329,Z4586,Z329,Z329⟩,⟨Z1193,(R (R Z5559 u39 39) u103 103),Z1193,Z1193⟩,⟨Z2192,(R Z6426 u116 116),Z2192,Z2192⟩,⟨Z3321,(R (R Z7426 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z507,(R (R Z4851 u39 39) u103 103),Z507,Z507⟩,⟨Z1394,(R (R Z5970 u16 16) u80 80),Z1394,Z1394⟩,⟨(R Z2482 u108 108),Z6584,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3564,Z7512,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z724,Z5088,Z724,Z724⟩,⟨Z1736,(R (R Z6173 u16 16) u80 80),Z1736,Z1736⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R (R Z6939 u16 16) u80 80) u108 108),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u84 Z186 84),Z4210,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u29 Z1057 29),(R (R Z5291 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u102 Z1966 102),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u124 Z3030 124),Z7206,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z359,Z4733,Z359,Z359⟩,⟨(R u120 Z1231 120),Z5671,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2240 u108 108),Z6464,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3372,(R (R Z7445 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z539,Z4907,Z539,Z539⟩,⟨(R u26 Z1425 26),(R Z6004 u108 108),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u113 Z2508 113),(R (R Z6630 u108 108) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3618,Z7534,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5130 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1811,(R Z6212 u116 116),Z1811,Z1811⟩,⟨(R u120 Z2818 120),(R Z7009 u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z258,Z4326,Z258,Z258⟩,⟨(R Z1116 u30 30),(R (R Z5456 u39 39) u103 103),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u120 (R u102 Z2072 102) 120),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7311,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4761,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u120 Z1247 120),(R (R Z5731 u39 39) u103 103),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 Z2314 109),Z6500,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3437,(R (R Z7466 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z560,Z4931,Z560,Z560⟩,⟨(R u93 Z1488 93),Z6052,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2528 49),Z6696,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3665,(R Z7629 u64 64),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z958 u20 20),(R (R Z5171 u39 39) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1828,Z6254,Z1828,Z1828⟩,⟨(R u120 (R Z2888 u116 116) 120),(R (R Z7079 u16 16) u80 80),(R u120 (R Z2888 u116 116) 120),(R u120 (R Z2888 u116 116) 120)⟩⟩,⟨⟨(R u102 Z291 102),Z4491,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1154,Z5522,Z1154,Z1154⟩,⟨Z2150,Z6386,Z2150,Z2150⟩,⟨Z3260,(R (R Z7409 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z460,Z4808,Z460,Z460⟩,⟨(R u26 Z1323 26),(R (R Z5827 u39 39) u103 103),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 Z2359 109),Z6550,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3498,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R Z586 u16 16),Z4978,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1581 93),Z6090,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3735,(R Z7801 u108 108),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z594,Z4996,Z594,Z594⟩,⟨(R u93 Z1592 93),Z6106,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),Z6820,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z128 65),Z4027,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z969 84),Z5186,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1833,(R Z6268 u108 108),Z1833,Z1833⟩,⟨(R u49 Z2895 49),Z7085,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z302,(R (R Z4523 u39 39) u103 103),Z302,Z302⟩,⟨Z1164,Z5531,Z1164,Z1164⟩,⟨(R Z2161 u46 46),Z6404,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3297 124),(R (R Z7414 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4819,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1369,Z5874,Z1369,Z1369⟩,⟨(R u109 Z2411 109),Z6562,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3506,(R Z7494 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5037,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1658 u80 80),(R Z6144 u108 108),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2687 49),(R (R Z6873 u64 64) u116 116),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u84 Z175 84),Z4118,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1032 84),Z5258,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z6306 u16 16) u80 80),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2999,(R (R Z7192 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z343,(R (R Z4629 u39 39) u103 103),Z343,Z343⟩,⟨Z1199,Z5567,Z1199,Z1199⟩,⟨Z2205,Z6436,Z2205,Z2205⟩,⟨Z3328,(R (R Z7432 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z512,Z4862,Z512,Z512⟩,⟨Z1406,Z5980,Z1406,Z1406⟩,⟨(R u49 Z2490 49),Z6596,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3575,Z7519,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z771 u80 80),Z5101,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1752,Z6188,Z1752,Z1752⟩,⟨(R u120 Z2773 120),Z6946,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4226,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1083 93),Z5306,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1972 102),(R (R Z6330 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u124 Z3035 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z369,Z4740,Z369,Z369⟩,⟨(R u120 Z1236 120),Z5687,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2247,Z6474,Z2247,Z2247⟩,⟨Z3390,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3390,Z3390⟩⟩,⟨⟨Z545,Z4914,Z545,Z545⟩,⟨(R u124 Z1449 124),Z6020,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2514 113),(R Z6648 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3635,(R Z7547 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z901 26),(R (R Z5140 u39 39) u103 103),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R Z1817 u103 103),Z6228,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2868 120),Z7054,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z275,Z4342,Z275,Z275⟩,⟨Z1135,(R (R Z5465 u39 39) u103 103),Z1135,Z1135⟩,⟨(R u45 Z2084 45),Z6358,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7398 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z405 u80 80),Z4773,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1292 93),Z5746,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2319 109),Z6520,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3458,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z565,Z4955,Z565,Z565⟩,⟨(R u93 Z1493 93),Z6066,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2553 113),Z6770,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3691,(R Z7734 u108 108),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z5004 u39 39) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1606,Z6114,Z1606,Z1606⟩,⟨(R u113 Z2614 113),Z6840,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z141,Z4055,Z141,Z141⟩,⟨Z979,Z5212,Z979,Z979⟩,⟨Z1837,Z6280,Z1837,Z1837⟩,⟨(R u113 Z2928 113),Z7093,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z314,(R (R Z4558 u39 39) u103 103),Z314,Z314⟩,⟨(R Z1172 u31 31),Z5536,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2182,Z6414,Z2182,Z2182⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7419 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z489,Z4839,Z489,Z489⟩,⟨Z1376,Z5954,Z1376,Z1376⟩,⟨(R u109 Z2424 109),Z6570,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3536,(R Z7500 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z5050,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6152,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2708 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z179 84),Z4134,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1039 84) u116 116),Z5267,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R u102 Z1954 102),(R (R Z6312 u16 16) u80 80),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3017,(R (R Z7197 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4647 u39 39) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1204,Z5653,Z1204,Z1204⟩,⟨Z2232,Z6444,Z2232,Z2232⟩,⟨Z3340,(R (R Z7436 u16 16) u80 80),Z3340,Z3340⟩⟩,⟨⟨Z519,(R (R Z4878 u39 39) u103 103),Z519,Z519⟩,⟨Z1410,Z5990,Z1410,Z1410⟩,⟨(R u49 Z2497 49),(R Z6606 u116 116),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3594,(R Z7524 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z776,(R (R Z5107 u39 39) u103 103),Z776,Z776⟩,⟨Z1762,Z6196,Z1762,Z1762⟩,⟨Z2805,(R Z6952 u108 108),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z232 65),Z4234,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1099,Z5425,Z1099,Z1099⟩,⟨(R u102 Z1976 102),(R (R Z6338 u16 16) u80 80),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z3051,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z380,Z4745,Z380,Z380⟩,⟨(R u120 (R u84 Z1240 84) 120),(R (R Z5709 u39 39) u103 103),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2255,Z6482,Z2255,Z2255⟩,⟨Z3401,(R (R Z7456 u16 16) u80 80),Z3401,Z3401⟩⟩,⟨⟨Z550,Z4922,Z550,Z550⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6034,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u113 Z2521 113),(R Z6662 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3644,(R Z7555 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3973,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z925 84),Z5147,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1821,Z6238,Z1821,Z1821⟩,⟨(R u120 Z2875 120),(R (R Z7071 u16 16) u80 80),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4389 u39 39) u103 103),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1144,(R (R Z5482 u39 39) u103 103),Z1144,Z1144⟩,⟨(R u109 Z2115 109),Z6368,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R (R Z7402 u16 16) u80 80),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4779,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1310 26),(R (R Z5767 u39 39) u103 103),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 Z2323 109),Z6536,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3465,(R (R (R Z7477 u16 16) u80 80) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z573,Z4960,Z573,Z573⟩,⟨(R u93 Z1498 93),(R Z6076 u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2557 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3708,(R (R Z7748 u108 108) u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3769,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z5011,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),Z6122,(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R Z2626 u116 116),Z6848,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z162 u20 20),Z4082,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1017 84),Z5224,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1851,(R (R Z6293 u16 16) u80 80),Z1851,Z1851⟩,⟨Z2946,(R Z7145 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z323 u39 39),Z4563,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1184,Z5544,Z1184,Z1184⟩,⟨(R Z2186 u108 108),(R Z6422 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3318,(R (R Z7423 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z500,Z4844,Z500,Z500⟩,⟨(R Z1383 u31 31),Z5962,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R Z6578 u116 116),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3547,(R Z7506 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3822,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z720 u80 80),(R (R Z5065 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨Z2734,(R (R Z6935 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u84 Z183 84),Z4162,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u29 Z1044 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1962 102),(R (R Z6318 u16 16) u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 Z3026 124),Z7202,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z354,Z4669,Z354,Z354⟩,⟨(R (R Z1224 u20 20) u56 56),Z5658,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z2237 u108 108),Z6458,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3353,(R (R Z7442 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z535,Z4897,Z535,Z535⟩,⟨(R u26 Z1414 26),Z5998,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u49 Z2505 49),Z6616,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3615,(R Z7530 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5114,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,(R Z6206 u108 108),Z1789,Z1789⟩,⟨(R (R Z2812 u39 39) u56 56),Z6956,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z249,Z4315,Z249,Z249⟩,⟨Z1108,Z5449,Z1108,Z1108⟩,⟨(R u120 (R u102 Z2068 102) 120),(R (R Z6344 u16 16) u80 80),(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R u124 Z3091 124),Z7308,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z386,Z4756,Z386,Z386⟩,⟨(R u84 Z1244 84),(R (R Z5725 u39 39) u103 103),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u45 Z2308 45),Z6494,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3430,(R (R Z7463 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z556,Z4927,Z556,Z556⟩,⟨(R u93 Z1485 93),Z6046,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2525 49),Z6676,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3651,(R Z7560 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z113,Z3983,Z113,Z113⟩,⟨Z954,(R (R Z5165 u39 39) u103 103),Z954,Z954⟩,⟨Z1825,Z6246,Z1825,Z1825⟩,⟨(R u120 Z2882 120),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4482 u39 39) u103 103),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1148,Z5493,Z1148,Z1148⟩,⟨Z2133,(R Z6380 u116 116),Z2133,Z2133⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R Z7406 u16 16) u80 80),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R u65 Z447 65),Z4803,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1317 26),(R (R Z5818 u39 39) u103 103),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 Z2328 109),(R Z6544 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3491,(R (R Z7481 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z580,Z4969,Z580,Z580⟩,⟨(R u93 Z1534 93),Z6084,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2576 49),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3726,(R (R Z7776 u108 108) u116 116),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z5029 u39 39) u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1654,Z6136,Z1654,Z1654⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6856 u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z166 u20 20),Z4094,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1023 84),Z5248,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1867 u116 116),(R (R Z6300 u16 16) u80 80),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R (R Z7188 u16 16) u80 80),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z331,Z4587,Z331,Z331⟩,⟨Z1195,(R (R Z5560 u39 39) u103 103),Z1195,Z1195⟩,⟨Z2193,(R Z6428 u116 116),Z2193,Z2193⟩,⟨Z3323,(R (R (R Z7428 u16 16) u80 80) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z508 u90 90),Z4852,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1395,(R (R Z5972 u16 16) u80 80),Z1395,Z1395⟩,⟨(R (R Z2484 u80 80) u108 108),Z6586,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3566,Z7513,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z746 u16 16) u47 47),Z5090,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1737 u38 38),Z6178,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 (R u102 Z2763 102) 120),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨(R u84 Z187 84),Z4211,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1070 93),Z5293,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1967 102),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u124 Z3031 124),(R Z7209 u116 116),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z360,Z4734,Z360,Z360⟩,⟨(R u84 Z1232 84),(R (R Z5680 u39 39) u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2241,(R Z6466 u108 108),Z2241,Z2241⟩,⟨Z3373,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z541,Z4909,Z541,Z541⟩,⟨(R u84 Z1444 84),(R Z6008 u116 116),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2509 113),(R (R Z6632 u108 108) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3619,Z7536,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z87,Z3879,Z87,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),Z5131,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1812 u103 103),Z6216,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2820 120),(R Z7017 u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z259,Z4330,Z259,Z259⟩,⟨(R Z1119 u30 30),Z5457,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u120 Z2073 120),Z6350,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u124 (R (R Z3102 u108 108) u116 116) 124),(R Z7314 u116 116),(R u124 (R (R Z3102 u108 108) u116 116) 124),(R u124 (R (R Z3102 u108 108) u116 116) 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4767,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1254,Z5732,Z1254,Z1254⟩,⟨(R u109 Z2315 109),(R Z6508 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3451,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z561,Z4932,Z561,Z561⟩,⟨(R u93 Z1489 93),Z6054,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2529 49),Z6704,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3668,(R Z7668 u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4011,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z959 u20 20),Z5172,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1829,Z6256,Z1829,Z1829⟩,⟨(R u120 (R Z2889 u116 116) 120),(R (R Z7080 u16 16) u80 80),(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩⟩,⟨⟨(R u102 Z292 102),Z4514,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1155,(R (R Z5524 u39 39) u103 103),Z1155,Z1155⟩,⟨Z2151,Z6388,Z2151,Z2151⟩,⟨Z3261,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R u26 Z462 26),Z4812,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1327 26),(R (R Z5831 u39 39) u103 103),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6554,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3500,(R (R Z7486 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z588 u16 16),Z4991,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1582 93),Z6092,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2586 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z599,Z4997,Z599,Z599⟩,⟨(R u93 Z1593 93),Z6108,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),(R Z6822 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z129 65),Z4046,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z970 84),Z5208,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1834,(R Z6270 u116 116),Z1834,Z1834⟩,⟨(R u49 Z2908 49),Z7086,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z305,Z4527,Z305,Z305⟩,⟨Z1167,Z5532,Z1167,Z1167⟩,⟨Z2170,Z6408,Z2170,Z2170⟩,⟨(R u120 Z3298 120),(R (R Z7415 u16 16) u80 80),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u26 Z476 26),Z4820,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1370,Z5938,Z1370,Z1370⟩,⟨(R u109 Z2412 109),Z6564,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3527,(R Z7495 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z671,Z5041,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6146 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2688 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z176,Z4119,Z176,Z176⟩,⟨(R u84 Z1036 84),(R (R Z5260 u39 39) u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z6308 u16 16) u80 80),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z3011,(R (R Z7194 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z347,(R (R Z4630 u39 39) u103 103),Z347,Z347⟩,⟨Z1200,Z5571,Z1200,Z1200⟩,⟨Z2209,Z6438,Z2209,Z2209⟩,⟨Z3331,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z513,Z4867,Z513,Z513⟩,⟨Z1407,Z5984,Z1407,Z1407⟩,⟨(R u49 Z2492 49),(R Z6600 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3578,Z7520,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3855,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z772 u80 80),Z5103,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1753,Z6190,Z1753,Z1753⟩,⟨(R u120 (R u102 Z2776 102) 120),Z6948,(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4227,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1091,Z5420,Z1091,Z1091⟩,⟨(R u102 Z1973 102),(R (R Z6332 u16 16) u80 80),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z3037,(R (R Z7294 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z372,Z4741,Z372,Z372⟩,⟨(R u120 Z1237 120),Z5688,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2249,Z6476,Z2249,Z2249⟩,⟨Z3392,(R (R Z7453 u16 16) u80 80),Z3392,Z3392⟩⟩,⟨⟨Z546,Z4915,Z546,Z546⟩,⟨(R u84 Z1456 84),Z6022,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u113 Z2515 113),(R Z6656 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3639,(R Z7550 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z906 u20 20),Z5141,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1818,(R Z6232 u64 64),Z1818,Z1818⟩,⟨(R u120 Z2869 120),(R (R Z7068 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u102 Z277 102),Z4343,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1140,Z5467,Z1140,Z1140⟩,⟨(R u45 Z2096 45),Z6360,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7399 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z406,Z4774,Z406,Z406⟩,⟨(R u93 Z1293 93),(R (R Z5761 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2320 109),Z6524,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3460,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z3460,Z3460⟩⟩,⟨⟨Z567,Z4956,Z567,Z567⟩,⟨(R u93 Z1495 93),Z6068,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2554 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3696,(R Z7740 u64 64),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3764,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z614 u80 80) u108 108),Z5005,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R (R (R Z1627 u16 16) u30 30) u31 31),Z6116,(R (R (R Z1627 u16 16) u30 30) u31 31),(R (R (R Z1627 u16 16) u30 30) u31 31)⟩,⟨(R u113 Z2615 113),(R Z6841 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z146,Z4062,Z146,Z146⟩,⟨Z980,(R (R Z5214 u39 39) u103 103),Z980,Z980⟩,⟨Z1838,Z6284,Z1838,Z1838⟩,⟨(R u113 Z2933 113),(R Z7094 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z317,(R (R Z4559 u39 39) u103 103),Z317,Z317⟩,⟨Z1175,Z5537,Z1175,Z1175⟩,⟨(R Z2183 u108 108),Z6416,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3309 124),(R (R Z7420 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z492,(R (R Z4841 u39 39) u103 103),Z492,Z492⟩,⟨Z1380,Z5956,Z1380,Z1380⟩,⟨Z2435,Z6572,Z2435,Z2435⟩,⟨Z3540,Z7502,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z714,Z5061,Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6154,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2719 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z180,(R (R Z4157 u39 39) u103 103),Z180,Z180⟩,⟨(R (R u84 Z1040 84) u116 116),(R (R Z5269 u39 39) u103 103),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R u102 Z1956 102),(R (R Z6313 u16 16) u80 80),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z3018,(R (R Z7199 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z351 u103 103),Z4650,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1209,(R (R Z5655 u39 39) u103 103),Z1209,Z1209⟩,⟨Z2233,Z6452,Z2233,Z2233⟩,⟨Z3341,(R (R (R Z7437 u16 16) u80 80) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z522,(R (R Z4882 u39 39) u103 103),Z522,Z522⟩,⟨Z1411,Z5992,Z1411,Z1411⟩,⟨(R u49 Z2498 49),(R Z6608 u116 116),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3595,(R Z7525 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z830,Z5108,Z830,Z830⟩,⟨Z1785,Z6198,Z1785,Z1785⟩,⟨(R Z2809 u56 56),(R Z6953 u116 116),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4250,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1102,Z5426,Z1102,Z1102⟩,⟨Z2030,(R (R Z6340 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u124 Z3079 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z382,Z4750,Z382,Z382⟩,⟨Z1241,Z5710,Z1241,Z1241⟩,⟨Z2257,Z6484,Z2257,Z2257⟩,⟨Z3422,(R (R Z7459 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z551,Z4923,Z551,Z551⟩,⟨(R u29 Z1477 29),Z6038,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2522,(R Z6664 u116 116),Z2522,Z2522⟩,⟨Z3645,(R (R Z7556 u64 64) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3974,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z934 u90 90),(R (R Z5149 u39 39) u103 103),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1822,Z6240,Z1822,Z1822⟩,⟨(R u120 Z2876 120),(R (R Z7072 u16 16) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z284,(R (R Z4390 u39 39) u103 103),Z284,Z284⟩,⟨Z1145,(R (R Z5483 u39 39) u103 103),Z1145,Z1145⟩,⟨(R u109 Z2116 109),(R Z6376 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3211,(R (R Z7403 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z440 65),Z4783,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1311 26),Z5773,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 Z2324 109),Z6538,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3467,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z3467,Z3467⟩⟩,⟨⟨Z574,Z4961,Z574,Z574⟩,⟨(R u93 Z1499 93),(R Z6078 u116 116),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2558 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3710,(R (R Z7758 u64 64) u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3771,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z5013 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z6130,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6849 u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z163,Z4083,Z163,Z163⟩,⟨(R u84 Z1018 84),(R (R Z5227 u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1857,(R (R Z6294 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u62 Z2952 62),(R Z7169 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z325 u39 39),Z4566,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1186,Z5545,Z1186,Z1186⟩,⟨(R Z2188 u108 108),(R Z6424 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3319,(R (R Z7424 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z503,Z4848,Z503,Z503⟩,⟨(R Z1386 u31 31),Z5968,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R Z6580 u116 116),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3550,Z7510,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z721 u80 80),Z5068,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1733 u38 38),Z6164,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u62 Z2743 62),(R (R Z6936 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u84 Z184 84),Z4186,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u29 Z1050 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u102 Z1963 102),(R (R Z6320 u16 16) u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z3028 124),Z7203,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z356,Z4671,Z356,Z356⟩,⟨(R u84 Z1228 84),Z5662,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2238 u108 108),Z6460,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3357,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z536,Z4904,Z536,Z536⟩,⟨(R u26 Z1416 26),Z6000,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u113 Z2506 113),Z6620,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3616,(R Z7532 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5127,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1799,(R Z6208 u108 108),Z1799,Z1799⟩,⟨(R u120 Z2815 120),Z6957,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z250,Z4322,Z250,Z250⟩,⟨Z1111,Z5453,Z1111,Z1111⟩,⟨(R u102 Z2069 102),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u124 (R (R Z3099 u108 108) u116 116) 124),Z7309,(R u124 (R (R Z3099 u108 108) u116 116) 124),(R u124 (R (R Z3099 u108 108) u116 116) 124)⟩⟩,⟨⟨Z389,Z4757,Z389,Z389⟩,⟨(R u120 (R u84 Z1245 84) 120),(R (R Z5726 u39 39) u103 103),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z6496,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3433,(R (R Z7464 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z557,(R (R Z4929 u39 39) u103 103),Z557,Z557⟩,⟨(R u93 Z1486 93),Z6048,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2526 49),Z6680,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3661,(R Z7577 u64 64),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3990,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z955,(R (R Z5166 u39 39) u103 103),Z955,Z955⟩,⟨Z1826,Z6248,Z1826,Z1826⟩,⟨(R u120 Z2886 120),(R (R Z7077 u16 16) u80 80),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4483 u39 39) u103 103),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1149,Z5502,Z1149,Z1149⟩,⟨Z2136,Z6382,Z2136,Z2136⟩,⟨Z3258,(R (R Z7407 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z455,(R (R Z4805 u39 39) u103 103),Z455,Z455⟩,⟨(R u26 Z1321 26),(R (R Z5822 u39 39) u103 103),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 Z2356 109),(R Z6546 u116 116),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z581,(R (R Z4971 u39 39) u103 103),Z581,Z581⟩,⟨(R (R Z1552 u90 90) u126 126),Z6086,(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u49 Z2577 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3729,(R (R Z7786 u64 64) u116 116),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z5030 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1655 u80 80),Z6138,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6857 u116 116),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z167 u20 20),Z4095,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1026 84),(R (R Z5250 u39 39) u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z6301 u16 16) u80 80),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u124 Z2975 124),(R (R Z7189 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z332,(R (R Z4621 u39 39) u103 103),Z332,Z332⟩,⟨Z1196,(R (R Z5561 u39 39) u103 103),Z1196,Z1196⟩,⟨Z2197,Z6430,Z2197,Z2197⟩,⟨Z3324,(R (R Z7429 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R Z509 u90 90),Z4854,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1396,Z5974,Z1396,Z1396⟩,⟨(R Z2485 u80 80),Z6588,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3569,(R Z7515 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3850,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z5091,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u102 Z1749 102),Z6180,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u120 Z2764 120),(R (R Z6943 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z189,Z4215,Z189,Z189⟩,⟨(R u93 Z1076 93),Z5297,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1968 102),(R (R (R Z6325 u16 16) u80 80) u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u124 Z3032 124),Z7213,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z363,Z4736,Z363,Z363⟩,⟨(R u84 Z1233 84),(R (R Z5681 u39 39) u103 103),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2243,(R Z6468 u108 108),Z2243,Z2243⟩,⟨Z3375,(R (R (R Z7447 u16 16) u80 80) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z542,Z4910,Z542,Z542⟩,⟨(R u124 Z1446 124),Z6012,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2510 113),(R Z6636 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3620,Z7537,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),Z5133,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1813 u103 103),Z6218,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2822 120),(R (R Z7038 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z261,Z4331,Z261,Z261⟩,⟨Z1124,Z5458,Z1124,Z1124⟩,⟨(R u120 Z2075 120),Z6352,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u124 (R (R Z3103 u108 108) u116 116) 124),Z7318,(R u124 (R (R Z3103 u108 108) u116 116) 124),(R u124 (R (R Z3103 u108 108) u116 116) 124)⟩⟩,⟨⟨Z402,Z4769,Z402,Z402⟩,⟨(R u29 (R u26 Z1255 26) 29),Z5733,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u109 Z2316 109),(R Z6512 u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3452,(R (R (R (R Z7468 u16 16) u80 80) u108 108) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z562,Z4936,Z562,Z562⟩,⟨(R u93 Z1490 93),Z6058,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2530 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3670,(R (R Z7672 u64 64) u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4018 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z960 u20 20),Z5173,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1830,Z6258,Z1830,Z1830⟩,⟨(R u120 Z2890 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u102 Z293 102),Z4515,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1158,Z5525,Z1158,Z1158⟩,⟨Z2152,Z6392,Z2152,Z2152⟩,⟨Z3263,(R (R Z7411 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u26 Z465 26),Z4814,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R (R u26 Z1330 26) u30 30),Z5838,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u109 Z2362 109),Z6556,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3501,Z7490,Z3501,Z3501⟩⟩,⟨⟨(R Z590 u16 16),Z4992,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1583 93),Z6094,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2587 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30070 ok30070)
