import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s31112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 9076843020541638803512) (lf 57349)) (node (lf 352291) (lf 123154966773776) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 123158187999296) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 1130538762373087342) (lf 1925349) (lf 1925349))) (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168335525) (lf 8264925058224903012382) (lf 101716168335525) (lf 101716168335525)) (node (lf 4899528713) (lf 140747891343368) (lf 4899528713) (lf 4899528713)) (node (lf 15906726059) (lf 91268860657676) (lf 15906726059) (lf 15906726059))) (node (node (lf 6420178585566483398790) (lf 1134999476013858856) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071952929991475342) (lf 6641611587432091074604) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395921) (lf 1071941933398343700) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135041811574325428) (lf 1153055654958497812) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47832447000599) (lf 116559171977294) (lf 47832447000599) (lf 47832447000599)) (node (lf 65425170161703) (lf 1008901980485697582) (lf 65425170161703) (lf 65425170161703)) (node (lf 794649) (lf 1098969578946330662) (lf 794649) (lf 794649)) (node (lf 3482023) (lf 17181769832) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3227975) (lf 1153052362329145452) (lf 1597587)) (node (lf 99517145063557) (lf 7822194189957278826520) (lf 99517145063557) (lf 99517145063557)) (node (lf 532543) (lf 1008918473160114252) (lf 532543) (lf 532543)) (node (lf 860261) (lf 8707538817509052563464) (lf 860261) (lf 860261))) (node (node (lf 756688309946753158) (lf 89619861782544) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3154485291) (lf 116558836432926) (lf 3154485291) (lf 3154485291)) (node (lf 7047028745) (lf 891797947766325260) (lf 7047028745) (lf 7047028745)) (node (lf 1135037413930598572) (lf 1153035863212032012) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44533509398537) (lf 95668450803758) (lf 44533509398537) (lf 44533509398537)) (node (lf 11215908654132681310224) (lf 7822284272944942678060) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14430134419) (lf 1107970730551590934) (lf 14430134419) (lf 14430134419)) (node (lf 974953) (lf 9076870023447705403414) (lf 974953) (lf 974953))) (node (node (lf 963857191877664914) (lf 83572547584016) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3825655849) (lf 1135006070465953844) (lf 3825655849) (lf 3825655849)) (node (lf 1826971) (lf 138005084799024) (lf 1826971) (lf 1826971)) (node (lf 3522835) (lf 891802890870849572) (lf 3522835) (lf 3522835)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 1134990677303017496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047669808) (lf 138552693194836) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7986815079) (lf 747672308155727880) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217707533) (lf 954852741401444376) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055082509) (lf 8264925063722461151272) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 747682759824424974) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877742) (lf 6125057700878335901710) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3422740499) (lf 12080930868) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864341) (lf 1008900880974069804) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667591) (lf 15973179502) (lf 7986667591) (lf 7986667591)) (node (lf 14020088509751603462204) (lf 129753513033766) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 101715094462613) (lf 7822194185559232315408) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532881048) (lf 12885426230) (lf 105565532881048) (lf 105565532881048)) (node (lf 1024093) (lf 1044943975603830854) (lf 1024093) (lf 1024093)) (node (lf 3178789) (lf 1107976775717486630) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061863) (lf 1134990677303214104) (lf 31339370061863) (lf 31339370061863)) (node (lf 1459221259950292996) (lf 137997836484616) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 16577781927) (lf 8560226073697495678984) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891648401540) (lf 774711505823563816) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433647) (lf 954855485617012776) (lf 1433647) (lf 1433647)) (node (lf 61029271330887) (lf 10403086356) (lf 61029271330887) (lf 61029271330887)) (node (lf 8389566517) (lf 90169885884436) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516071190675) (lf 1008911880586788928) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 95662746550318) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 1071946881670430756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249042624) (lf 127555697705016) (lf 17249042624) (lf 17249042624))) (node (node (lf 1279072875734794252) (lf 79169669480464) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1564851) (lf 15033172022) (lf 1564851) (lf 1564851)) (node (lf 778271) (lf 1098992668690514000) (lf 778271) (lf 778271)) (node (lf 3408175) (lf 1107986671322202160) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 8560226107782356140102) (lf 1138821)) (node (lf 1400995) (lf 8264852997332330070040) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 13690830920) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 140754334695542) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869320014209028) (lf 3539325) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128105521160359) (lf 1008893184392478750) (lf 128105521160359) (lf 128105521160359)) (node (lf 7047028807) (lf 1130484879725854732) (lf 7047028807) (lf 7047028807)) (node (lf 68726792429613) (lf 114358605185036) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 783713206245908614) (lf 94568939175980) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 26941189365801) (lf 8264925065921484406828) (lf 26941189365801) (lf 26941189365801)) (node (lf 15034097868) (lf 747682760361295894) (lf 15034097868) (lf 15034097868)) (node (lf 7986667575) (lf 108861718052886) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650327047) (lf 1597518) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104703966975552176150) (lf 116559910174766) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761931) (lf 140748629696550) (lf 761931) (lf 761931)) (node (lf 3178761) (lf 135255903092846) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3375437) (lf 1409359877) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 783709902878392344) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228243487) (lf 117661435084876) (lf 4228243487) (lf 4228243487)) (node (lf 958565) (lf 101164197019656) (lf 958565) (lf 958565))) (node (node (lf 5033287691) (lf 918813493921341456) (lf 5033287691) (lf 5033287691)) (node (lf 11611234443) (lf 138549069316126) (lf 11611234443) (lf 11611234443)) (node (lf 12175328513094859710474) (lf 1130531059214909452) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1135037413527748780) (lf 90169483231246) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 79724190736521) (lf 954858789453594670) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691405331) (lf 918828887084433452) (lf 3691405331) (lf 3691405331)) (node (lf 958549) (lf 11141341222) (lf 958549) (lf 958549)) (node (lf 7852597305) (lf 108862657576996) (lf 7852597305) (lf 7852597305))) (node (node (lf 1253401) (lf 7526983229984559317008) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 12080234548) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 936849887965347896) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 7305739405685070168100) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3539291) (lf 1105927) (lf 1105927)) (node (lf 127004935774343) (lf 7822284261949826400280) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115624304824) (lf 138553498501216) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927719) (lf 891787497708060680) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 756694358199435294) (lf 95117487743115) (lf 95117487743115)) (node (lf 90671650296583557193433100) (lf 8264952085320225423400) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062970472298815690) (lf 891797947900542990) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16443662515) (lf 1153012773601722382) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 10939383862) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 116559775957036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003799) (lf 16510050422) (lf 65426781003799) (lf 65426781003799)) (node (lf 141304224653501) (lf 17181229094) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 84122707067016) (lf 783705504831881232) (lf 84122707067016) (lf 84122707067016)) (node (lf 516157) (lf 1008918473160097846) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 1130534361642156102) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 7674737338654227218470) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 123155503644696) (lf 57728185999399) (lf 57728185999399)) (node (lf 47834058006599) (lf 1130512367248523272) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282128667113555558440) (lf 9076734907762302648328) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43433863553039) (lf 92362600939555) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026184060943) (lf 1134999473396187176) (lf 61026184060943) (lf 61026184060943)) (node (lf 100948774286038799349235726) (lf 747682760227078164) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664576213) (lf 114359142055956) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108257235077) (lf 112163272884296) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 11677384750) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510272585) (lf 1107975678689460260) (lf 6510272585) (lf 6510272585)) (node (lf 141304157438144) (lf 17181376568) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1288081172555022350) (lf 105562780467216) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1466539) (lf 12885491776) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 140754334384208) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 1062963868517138480) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 9076734941847163109446) (lf 1138823)) (node (lf 29140078338053) (lf 7084306412609045069848) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980123837) (lf 963886874261880904) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 6051171642093026263048) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432581) (lf 3441023) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447385737) (lf 105563719991326) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047094345) (lf 738675560435449868) (lf 7047094345) (lf 7047094345)) (node (lf 139104127639757) (lf 738667307924226060) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175854093) (lf 94568939372588) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189333009) (lf 7822230229749414133804) (lf 26941189333009) (lf 26941189333009)) (node (lf 123159329734800) (lf 1130512368188047382) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577872102) (lf 9076536757075279380502) (lf 16577872102) (lf 16577872102))) (node (node (lf 118207768879251) (lf 15033983072) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 9298167915131978907694) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 138001997414448) (lf 1827037) (lf 1827037)) (node (lf 3457291) (lf 17181884534) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 9297942723055982067736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 14227767374) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 130851011411976) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 1134996725959720976) (lf 13624254603) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 774711500119310376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 1130537656284774412) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927727) (lf 108861181181966) (lf 7449927727) (lf 7449927727))) (node (node (lf 79724123619464) (lf 1135002774548742190) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308920467) (lf 11543314476) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319253) (lf 12349300792) (lf 134704470319253) (lf 134704470319253)) (node (lf 2072827) (lf 134151425392676) (lf 2072827) (lf 2072827))) (node (node (lf 1677910025) (lf 756683907470262288) (lf 1677910025) (lf 1677910025)) (node (lf 4362543129) (lf 8265105214304626065460) (lf 4362543129) (lf 4362543129)) (node (lf 6510321741) (lf 1130533261190987832) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 9003056033251550101540) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 10201137176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 698139315229851656) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1098953083654111240) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 89620801306654) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125901) (lf 92363809013800) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097464460) (lf 1130531059349127182) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224480056519836713138) (lf 1153022669206519822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 123158389325878) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 123156845821996) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 1130494776941264932) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513899808129212) (lf 15570108464) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101165338624136) (lf 95667175669776) (lf 101165338624136) (lf 101165338624136)) (node (lf 516139) (lf 123151745400886) (lf 516139) (lf 516139)) (node (lf 6510338127) (lf 1130538759688732742) (lf 6510338127) (lf 6510338127)) (node (lf 3227943) (lf 1153049059096592422) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 6420223629252828135454) (lf 57727649128485) (lf 57727649128485)) (node (lf 127008023044231) (lf 1130531058946473992) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108541542568) (lf 1153049057083326472) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81605370723237347941498886) (lf 107213658587176) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91276186993368266130636814) (lf 11274928168) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712209) (lf 1130504671472320532) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 135249863294996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954846693886673028) (lf 1597512) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638441930791) (lf 105564793733166) (lf 34638441930791) (lf 34638441930791)) (node (lf 712729) (lf 891803996086911014) (lf 712729) (lf 712729)) (node (lf 3219847) (lf 17181491270) (lf 3219847) (lf 3219847))) (node (node (lf 105014031999119) (lf 9664266256) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056363) (lf 954868679756595264) (lf 2056363) (lf 2056363)) (node (lf 123709958095056) (lf 1130537662458789992) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506485) (lf 140753058463792) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1153055658985029712) (lf 1204363)) (node (lf 88255274414894044026257412) (lf 92369177608216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 1008923970718318664) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 9002650693891923230728) (lf 1990819) (lf 1990819))) (node (node (lf 6198790635083801870468) (lf 734170311808974864) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 112160789856286) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7047028745) (lf 85221546786828) (lf 7047028745) (lf 7047028745)) (node (lf 139104127590573) (lf 8781478918390379118604) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44533509398543) (lf 11543085091) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605713) (lf 954857684640120876) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430150867) (lf 1071941933532561430) (lf 14430150867) (lf 14430150867)) (node (lf 135805928259798) (lf 1107967979624464406) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171532435) (lf 6420151563962208682000) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558569) (lf 8265006135112823734324) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810587) (lf 138004547862576) (lf 1810587) (lf 1810587)) (node (lf 3211535) (lf 8560036937906308562980) (lf 3211535) (lf 3211535)))) (node (node (node (lf 303109) (lf 3178833) (lf 303109) (lf 303109)) (node (lf 30239724199943) (lf 918817891968008216) (lf 30239724199943) (lf 30239724199943)) (node (lf 11806208975238779568176) (lf 1135030259721961550) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 7305649318299359805448) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 783715955561054232) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 94569274638376) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 1130485979371716622) (lf 5436448781) (lf 5436448781)) (node (lf 131407344877742) (lf 130851414065166) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114358941221000) (lf 963869287243235380) (lf 114358941221000) (lf 114358941221000)) (node (lf 29140480991253) (lf 8265060173910305767468) (lf 29140480991253) (lf 29140480991253)) (node (lf 134154714497172) (lf 16846028880) (lf 134154714497172) (lf 134154714497172)) (node (lf 1711436585663037532) (lf 101166210285606) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 3825410069) (lf 6641602564839673528336) (lf 3825410069) (lf 3825410069)) (node (lf 101716973658265) (lf 138550545711156) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389369941) (lf 1130538758749208632) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 1153056755543883812) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3195235) (lf 2617434119) (lf 2617434119)) (node (lf 26940786663461) (lf 9298077831044803428376) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167980549) (lf 1130493675550572552) (lf 5167980549) (lf 5167980549)) (node (lf 16577847527) (lf 8560181037701221892104) (lf 16577847527) (lf 16577847527))) (node (node (lf 918813498284261508) (lf 963859941058854942) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062944631225090188) (lf 8265006128515753967656) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028331806735) (lf 1098963530759962638) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727329415253) (lf 9076870019049658892302) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46732801155093) (lf 105564055601216) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447573) (lf 810743595673223214) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 1130512369127571492) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014103650366) (lf 16509747248) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 156134677839884) (lf 810727102998806544) (lf 156134677839884) (lf 156134677839884)) (node (lf 1548467) (lf 14227767350) (lf 1548467) (lf 1548467)) (node (lf 778327) (lf 1130531063778312272) (lf 778327) (lf 778327)) (node (lf 3375405) (lf 1153056755678101542) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061833) (lf 92369580261406) (lf 31339370061833) (lf 31339370061833)) (node (lf 1035945575395639430) (lf 1098963530357309448) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 9076870015751124008968) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 963862690173468712) (lf 96216999387271) (lf 96216999387271)) (node (lf 91277957943850287122137102) (lf 117659019165736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412361) (lf 1130517865612050452) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135041812513980596) (lf 1098959680723877908) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 954862087250813060) (lf 1008918479804039244) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 30239992635415) (lf 1135002771931070510) (lf 30239992635415) (lf 30239992635415)) (node (lf 696393) (lf 1044926383417786406) (lf 696393) (lf 696393)) (node (lf 3293443) (lf 17181573200) (lf 3293443) (lf 3293443))) (node (node (lf 999903581552459918) (lf 9664315408) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575925) (lf 8265096213702441074752) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 1130537662727225452) (lf 843877) (lf 843877)) (node (lf 3506487) (lf 140753998102576) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 8781713129760258621496) (lf 90119)) (node (lf 417827) (lf 138548129792016) (lf 417827) (lf 417827)) (node (lf 499765) (lf 9298167925027583557696) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 140753461534830) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919941079177) (lf 95668115193886) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436416071) (lf 140754333794312) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023324234301610) (lf 9395634188) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 711647915559436422) (lf 783720904101576748) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1071961176664260750) (lf 783720896786710572) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750363153) (lf 1130537656821645332) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 90170020102166) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327059) (lf 117658683621454) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 11677581358) (lf 65424633159703) (lf 65424633159703)) (node (lf 598041) (lf 1130537658029604902) (lf 598041) (lf 598041)) (node (lf 3514795) (lf 130857722298476) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 1153056760509939822) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 8264916047727113371672) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309039) (lf 13690847308) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 90169080578056) (lf 7047258149) (lf 7047258149))) (node (node (lf 756688309946753156) (lf 864780748316999696) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3020251147) (lf 117658348077086) (lf 3020251147) (lf 3020251147)) (node (lf 1663051) (lf 1130512367516958732) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 1153051256375050252) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10035244958226898321416) (lf 107214061240366) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1466419) (lf 7896071249239915102252) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 1130538756467507222) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986815033) (lf 91270471270436) (lf 7986815033) (lf 7986815033))) (node (node (lf 963853893275631750) (lf 9297843639466133225488) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655833) (lf 112162266251316) (lf 3825655833) (lf 3825655833)) (node (lf 1728715) (lf 135250333057072) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 1044925280483147812) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 864774696171208728) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187618913452080) (lf 123159664394326) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047274567) (lf 7674593206973476683784) (lf 7047274567) (lf 7047274567))) (node (node (lf 3020005381) (lf 1008895936929988632) (lf 3020005381) (lf 3020005381)) (node (lf 59926672416805) (lf 95668786282536) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 85221681004558) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986913395) (lf 6789140487533087719438) (lf 7986913395) (lf 7986913395))) (node (node (lf 10109185075051545919507) (lf 1135006073083625524) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 64324987297813) (lf 11543363628) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839052823) (lf 16846274670) (lf 5839052823) (lf 5839052823)) (node (lf 141304224719085) (lf 130853024677926) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715094462601) (lf 94567664025616) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716906541208) (lf 117653516124214) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101305045) (lf 1130531063107223622) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 140748628820006) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663433) (lf 7896161310237346398232) (lf 26940786663433) (lf 26940786663433)) (node (lf 1459221260487163908) (lf 828747552714588168) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 15503777959) (lf 8707800026287440527368) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 878296496611885096) (lf 1171471) (lf 1171471)) (node (lf 26941189349415) (lf 963862685005971496) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104501263) (lf 16845537300) (lf 52232104501263) (lf 52232104501263)) (node (lf 7852564533) (lf 9932505108) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108257235091) (lf 1008913531800387648) (lf 117108257235091) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 954858784151748654) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553853078) (lf 1130534359360454692) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304157438144) (lf 129754720993336) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1302559) (lf 918813493921497104) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 1135030259721961526) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 1130537660848177232) (lf 15101321431) (lf 15101321431)) (node (lf 3457327) (lf 936857579513495600) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 8707800060372300988486) (lf 1204357)) (node (lf 1466531) (lf 86871619387416) (lf 1466531) (lf 1466531)) (node (lf 1024061) (lf 117653516173384) (lf 1024061) (lf 1024061)) (node (lf 1990887) (lf 76974940848136) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432583) (lf 3359103) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402121) (lf 10603642910) (lf 128104447402121) (lf 128104447402121)) (node (lf 4899528713) (lf 698140415009931276) (lf 4899528713) (lf 4899528713)) (node (lf 68726792233005) (lf 129751768203276) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206178758790) (lf 864785697394393132) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416622125) (lf 95669054717996) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027423888) (lf 85222217875478) (lf 14027423888) (lf 14027423888)) (node (lf 7986798679) (lf 127553416003606) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832447049751) (lf 1135023665269669972) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 9298113871936450363438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778315) (lf 101165472088112) (lf 778315) (lf 778315)) (node (lf 3211529) (lf 17181818990) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 783709903281045528) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 516143) (lf 123158993305676) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 108860778528776) (lf 7852564517) (lf 7852564517))) (node (node (lf 9814001136676590682123) (lf 918841536031588368) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 15772000427) (lf 6420241649148895789096) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 1071941932861472780) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 91268994875406) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 1008901984982138926) (lf 114908697059469) (lf 114908697059469)) (node (lf 7717969971) (lf 954857684640268332) (lf 7717969971) (lf 7717969971)) (node (lf 696341) (lf 16845684774) (lf 696341) (lf 696341)) (node (lf 958521) (lf 114360215797796) (lf 958521) (lf 958521))) (node (node (lf 13745439023113) (lf 7822131135164449013776) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639465) (lf 7896161325630509187124) (lf 3825639465) (lf 3825639465)) (node (lf 1663131) (lf 1130517868027969592) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 8560118002699601379364) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 127005338427527) (lf 8265006119719660945432) (lf 127005338427527) (lf 127005338427527)) (node (lf 140750441922748) (lf 698134917183275016) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798663) (lf 936823494652854280) (lf 7986798663) (lf 7986798663))) (node (node (lf 112709673787531) (lf 774708756708950046) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421238059478307651620) (lf 98967321215016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 990906280989769868) (lf 1130512367651176462) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577880275) (lf 891790796242944014) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 116559171977270) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025196665124454420) (lf 8265105209906579554348) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 16846340214) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445872513900345131228) (lf 12348489776) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 101165338640532) (lf 7527055287578597376016) (lf 101165338640532) (lf 101165338640532)) (node (lf 499763) (lf 13690830902) (lf 499763) (lf 499763)) (node (lf 16980353237) (lf 1098987171132375110) (lf 16980353237) (lf 16980353237)) (node (lf 3326245) (lf 8560181054193896308774) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3211631) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 9298167903037351002136) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736546106405347334) (lf 936833943771676680) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15638249700) (lf 1153035862943596552) (lf 15638249700) (lf 15638249700))) (node (node (lf 43433863536651) (lf 92369915920424) (lf 43433863536651) (lf 43433863536651)) (node (lf 61026049810471) (lf 8265060171711282511912) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465358) (lf 1130494775867523092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576181) (lf 127553281785876) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136316053) (lf 10939383880) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 7822284274044454305838) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794711) (lf 1130538757407031332) (lf 794711) (lf 794711)) (node (lf 3162371) (lf 114362497499206) (lf 3162371) (lf 3162371))) (node (node (lf 1288081174635470870) (lf 918813493921644560) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1466523) (lf 918839882334961728) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 1130533264412213352) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375413) (lf 140751447654448) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 9076843028238220197958) (lf 1204359)) (node (lf 55528894341157) (lf 756688305114120216) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 1008922871206674504) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 639585917098639368) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454789) (lf 3473791) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160329) (lf 86866653675550) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436416009) (lf 1130493675819008012) (lf 5436416009) (lf 5436416009)) (node (lf 139104127639725) (lf 9002749775282748817420) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898509) (lf 954857689941966892) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416622097) (lf 8264952087519248678956) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728595) (lf 936833944711200790) (lf 1728595) (lf 1728595)) (node (lf 16577872086) (lf 747680004737122326) (lf 16577872086) (lf 16577872086))) (node (node (lf 87421443301511) (lf 1135030262339436640) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813353) (lf 138550143057966) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810643) (lf 114359611818032) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 747687701318516772) (lf 3195149) (lf 3195149)))) (node (node (node (lf 106501) (lf 3408207) (lf 106501) (lf 106501)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 1008923970718318670) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 134149546344456) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 734173610880778264) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 7822194198753371848744) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1107970729880502284) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 114358739402766) (lf 7449731119) (lf 7449731119))) (node (node (lf 936828446616682632) (lf 98966985687092) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1089970077883973778) (lf 918828887218683948) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134155184283858) (lf 13288824902) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056435) (lf 135250937036836) (lf 2056435) (lf 2056435))) (node (node (lf 3825410071) (lf 7822176171160722800656) (lf 3825410071) (lf 3825410071)) (node (lf 3825541145) (lf 117659824472116) (lf 3825541145) (lf 3825541145)) (node (lf 8389402717) (lf 1071957876786708536) (lf 8389402717) (lf 8389402717)) (node (lf 3522845) (lf 1153049058962374692) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (node (lf 1035920284480454790) (lf 1134990677303164952) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663171) (lf 10402988040) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 140746615554056) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552868493) (lf 918823944785068062) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 963862685005824040) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472298815628) (lf 1130533258372415502) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 2007157) (lf 8560181040999756775438) (lf 2007157) (lf 2007157))) (node (node (lf 3556941843) (lf 1335350) (lf 3556941843) (lf 3556941843)) (node (lf 134702591025331) (lf 9298167914032467279916) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 90170355744804) (lf 118211661586583) (lf 118211661586583)) (node (lf 9335178535360133824700) (lf 15838576688) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302683) (lf 9297942718657935556624) (lf 1302683) (lf 1302683)) (node (lf 417835) (lf 639030) (lf 417835) (lf 417835)) (node (lf 794719) (lf 140750777180230) (lf 794719) (lf 794719)) (node (lf 3260711) (lf 9003083055948826001446) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 756691603649003550) (lf 31338833158153) (lf 31338833158153)) (node (lf 126458200121538) (lf 1130533257969762312) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638249640) (lf 8781713103371979554824) (lf 15638249640) (lf 15638249640))) (node (node (lf 87420906365067) (lf 918826693899681832) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122169894) (lf 8265096200508301541416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523156041) (lf 891797948303196180) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664330421) (lf 17181081620) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087250813074) (lf 138549404860488) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772698647) (lf 918829986596061230) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510256201) (lf 1130512369261789222) (lf 6510256201) (lf 6510256201)) (node (lf 3227907) (lf 127557308317776) (lf 3227907) (lf 3227907))) (node (node (lf 855771350710796430) (lf 1134986279256653840) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056347) (lf 1008911876090347584) (lf 2056347) (lf 2056347)) (node (lf 140752589668572) (lf 1108013062084804712) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359031) (lf 1108016358136594480) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 1153052362060709992) (lf 1335435)) (node (lf 99517413531813) (lf 9297915701458217795608) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 14362001480) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 81372987424776) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 684626317392527492) (lf 756694357259911184) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1044936279962468488) (lf 954849988058923038) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7047094345) (lf 137998104920076) (lf 7047094345) (lf 7047094345)) (node (lf 130307497500845) (lf 7674737324360576057356) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 26939175837705) (lf 11544059948) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416572945) (lf 1008900880973873196) (lf 35737416572945) (lf 35737416572945)) (node (lf 16309199059) (lf 1130534358420930582) (lf 16309199059) (lf 16309199059)) (node (lf 7986913385) (lf 8560181045397803286550) (lf 7986913385) (lf 7986913385))) (node (node (lf 118208171532423) (lf 684626313029550096) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558553) (lf 105565196386356) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 130852286480432) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 9002758795676143108132) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 963853888912801816) (lf 56628540203047) (lf 56628540203047)) (node (lf 11806208975238779568176) (lf 16912449614) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1099008067021611172) (lf 8707601867903835865096) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 3020005387) (lf 810737553325326360) (lf 3020005387) (lf 3020005387)) (node (lf 59926403964965) (lf 783718698971414568) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162573) (lf 10403037198) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 134149948997646) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1204243) (lf 1008905283517022260) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 112161729380396) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653364884) (lf 15570526312) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1711436585663037500) (lf 108862791794726) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3825410057) (lf 774698305577123856) (lf 3825410057) (lf 3825410057)) (node (lf 106115288604825) (lf 954868679756480566) (lf 106115288604825) (lf 106115288604825)) (node (lf 761941) (lf 140754334187576) (lf 761941) (lf 761941)) (node (lf 3473695) (lf 828753594659766310) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3309923) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174565) (lf 954846689524039704) (lf 31338833174565) (lf 31338833174565)) (node (lf 6778691661) (lf 747682759421771784) (lf 6778691661) (lf 6778691661)) (node (lf 16040911047) (lf 8707754990291166740488) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046280383705464964) (lf 1008895937332641822) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062952877763674252) (lf 105564391079976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197556295) (lf 1107970730014720014) (lf 61028197556295) (lf 61028197556295)) (node (lf 64329148440629) (lf 1153052356020912142) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3556941829) (lf 107215269199936) (lf 3556941829) (lf 3556941829)) (node (lf 101716973625493) (lf 7822230230848925761582) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 1044925283906158628) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1720439936224313406) (lf 2097200) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 156136825323532) (lf 7822230214356251344912) (lf 156136825323532) (lf 156136825323532)) (node (lf 1548459) (lf 1008923970718318646) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 1130533262801600592) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 891813885987192880) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728186064937) (lf 8264916051025648255006) (lf 57728186064937) (lf 57728186064937)) (node (lf 5436416071) (lf 1130537656016338952) (lf 5436416071) (lf 5436416071)) (node (lf 7449960523) (lf 1153056753664835592) (lf 7449960523) (lf 7449960523))) (node (node (lf 96217938927759) (lf 1008898686447255592) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 123156577386536) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523123217) (lf 1044920335634071572) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135041812513849524) (lf 7305739396888977145876) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1237015) (lf 13691543628) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 7896125293534955274286) (lf 65424633258023) (lf 65424633258023)) (node (lf 696345) (lf 1130531060959739942) (lf 696345) (lf 696345)) (node (lf 3326211) (lf 130857453863016) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140077751713934) (lf 116557896908816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 116561118134336) (lf 4362575917) (lf 4362575917)) (node (lf 843811) (lf 1099009161364930670) (lf 843811) (lf 843811)) (node (lf 3359035) (lf 1153030368606601272) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3350935) (lf 9076870042139403075640) (lf 9518673074317735018500)) (node (lf 1351843) (lf 711652308840333336) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 138551351017536) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 1130538762775740532) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869319544422404) (lf 3473789) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447402149) (lf 8264952079822667284510) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874311) (lf 698136016963354636) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 101164465455116) (lf 1941613) (lf 1941613))) (node (node (lf 783705509597364358) (lf 878297596391964716) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1071961176664227982) (lf 783720898397323308) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396576851988690042896) (lf 10403102742) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974935) (lf 10066722838) (lf 974935) (lf 974935))) (node (node (lf 47830836371475) (lf 123156241842254) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730989123407855654) (lf 7896161322331974303790) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792315561036808216) (lf 1107976778201088038) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3547567) (lf 134156257230956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 94568200896536) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 8265096220299510841420) (lf 4228309023) (lf 4228309023)) (node (lf 893029) (lf 91268592222216) (lf 893029) (lf 893029))) (node (node (lf 1138699) (lf 89619861930000) (lf 1138699) (lf 1138699)) (node (lf 7181017131) (lf 123155906297886) (lf 7181017131) (lf 7181017131)) (node (lf 5302231115) (lf 936833944040112140) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930401964) (lf 81373390077966) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10035389073414974177288) (lf 95668451000366) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3691421747) (lf 8265006130714777223212) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 11007123492) (lf 1744981) (lf 1744981)) (node (lf 974905) (lf 11006246948) (lf 974905) (lf 974905))) (node (node (lf 963857191877664902) (lf 6198817656675055681552) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 35737953542185) (lf 954862082686828596) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056403) (lf 138005219033136) (lf 2056403) (lf 2056403)) (node (lf 3277079) (lf 1098968476816900132) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196615) (lf 7527136356769936703512) (lf 96218610196615) (lf 96218610196615)) (node (lf 141300197744825) (lf 9298167937122211463254) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 8707610875103090622472) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167751181) (lf 10939990040) (lf 5167751181) (lf 5167751181)) (node (lf 59926672416781) (lf 810740296735686696) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 137998239137806) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 7305649321597894688782) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 105564055535670) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 7896161321232462676012) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7986667543) (lf 16375832692) (lf 7986667543) (lf 7986667543)) (node (lf 141304224719037) (lf 134151559610406) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 101715094446217) (lf 6641611572038928285712) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532782744) (lf 589878) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101305037) (lf 1130533262130511942) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 8560118003799113007142) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128487) (lf 116558433779736) (lf 57727649128487) (lf 57727649128487)) (node (lf 1459221260487196676) (lf 1130504670667014152) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1908841) (lf 8781587002582412951560) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 783718705078321192) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189316623) (lf 1008898681950765096) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197523471) (lf 738675560972320788) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852433461) (lf 101165002326036) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136283283) (lf 12886237248) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 963865983540707374) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1098968479434702884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304157438144) (lf 134152767569976) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 34636696838159) (lf 9664118800) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564827) (lf 16912449590) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 1107999867945271376) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 1044943972181000240) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 8781587036667273412678) (lf 1335429)) (node (lf 1351717) (lf 6641584554839210524696) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 639048) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 7674476113383164837896) (lf 1892547) (lf 1892547))) (node (node (lf 92918464454791) (lf 3383707) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168319113) (lf 1134993975837900830) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 10403020812) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429720636300764741676) (lf 134149814779916) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1187857) (lf 94568939323436) (lf 1187857) (lf 1187857)) (node (lf 26941189365777) (lf 7527082324569524437036) (lf 26941189365777) (lf 26941189365777)) (node (lf 123159329734800) (lf 1130504671606538262) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986667575) (lf 135249997512726) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 15033172003) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 117659421818926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 680011) (lf 138001057775664) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 135256305746036) (lf 3293449) (lf 3293449)))) (node (node (node (lf 73733) (lf 3457357) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 8264925054926368129048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516127) (lf 138552156323916) (lf 516127) (lf 516127)) (node (lf 827429) (lf 114358336749576) (lf 827429) (lf 827429))) (node (node (lf 9597722763) (lf 954852740864573456) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 774711499716657192) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 1130534357749841932) (lf 13758980235) (lf 13758980235)) (node (lf 7449960527) (lf 9529851918) (lf 7449960527) (lf 7449960527))) (node (node (lf 114908697059465) (lf 11678277678) (lf 114908697059465) (lf 114908697059465)) (node (lf 12148170899) (lf 963864884029227052) (lf 12148170899) (lf 12148170899)) (node (lf 7852433429) (lf 1269808) (lf 7852433429) (lf 7852433429)) (node (lf 860217) (lf 127554355527716) (lf 860217) (lf 860217))) (node (node (lf 1677910037) (lf 86871082516496) (lf 1677910037) (lf 1677910037)) (node (lf 3825639449) (lf 8265096207105371308084) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956932425629850) (lf 1044936279022436408) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440925) (lf 9076626836764408348708) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1543577607) (lf 1543577607)) (node (lf 783718705347707014) (lf 105563317338136) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 140750441922744) (lf 1130480481410842632) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798631) (lf 1062924286098276360) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552835723) (lf 783715955963707422) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307651596) (lf 9297969753449839362088) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062963875027697804) (lf 936833944174329870) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577880243) (lf 1107963581577953294) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 117658683621430) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 117659287601196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 2097403) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345131196) (lf 13288128560) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 828746454143238280) (lf 783705505234534416) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 116553870327862) (lf 499755) (lf 499755)) (node (lf 16980353229) (lf 1130537660177088582) (lf 16980353229) (lf 16980353229)) (node (lf 3162407) (lf 1153035864956862502) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3285391) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061861) (lf 138548666662936) (lf 31339370061861) (lf 31339370061861)) (node (lf 12027736550504451858438) (lf 1130517864806744072) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 128108541542568) (lf 9003056017858387312648) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 43433863667727) (lf 864783498371137576) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049810447) (lf 112161460944936) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929432590) (lf 85222083657748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 134706483601589) (lf 129752305074196) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283269) (lf 13086867528) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 7896071250339426730030) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510272537) (lf 91269867372582) (lf 6510272537) (lf 6510272537)) (node (lf 3187075) (lf 127556637229126) (lf 3187075) (lf 3187075))) (node (node (lf 1288081174635470862) (lf 79170072281104) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 2056371) (lf 8265060184905422045248) (lf 2056371) (lf 2056371)) (node (lf 141302345490641) (lf 1071984265065775208) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391797) (lf 1099005860212703280) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1153051260267364422) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 7822176175558769311768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091061) (lf 14227767368) (lf 16980091061) (lf 16980091061)) (node (lf 1925283) (lf 8559928836122088685576) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325701) (lf 3506559) (lf 92919001325701) (lf 92919001325701)) (node (lf 828755251310133384) (lf 10603790366) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 860233) (lf 747682759690207244) (lf 860233) (lf 860233)) (node (lf 130307900154029) (lf 936825693676109836) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854089) (lf 1008900885470511148) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605737) (lf 98967589650476) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 1044920335768289302) (lf 5839167571) (lf 5839167571)) (node (lf 135805928259798) (lf 9076545764274534137878) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171548823) (lf 1135030264486920288) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 1008905279020384308) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810635) (lf 127553751547952) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 6789149506826970382372) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 2483200005) (lf 2483200005)) (node (lf 30239724216359) (lf 864774695634255896) (lf 30239724216359) (lf 30239724216359)) (node (lf 105565935485086) (lf 14362001486) (lf 105565935485086) (lf 105565935485086)) (node (lf 16443613413) (lf 135249057988616) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 756694357796782104) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131685) (lf 7895981175048344272936) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710733) (lf 698139315632504846) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503516619794991923246) (lf 127552879132686) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 114358941237388) (lf 864790095440904244) (lf 114358941237388) (lf 114358941237388)) (node (lf 1482805) (lf 7822338316140471222316) (lf 1482805) (lf 1482805)) (node (lf 120960574963860) (lf 16845946950) (lf 120960574963860) (lf 120960574963860)) (node (lf 2056427) (lf 17181212708) (lf 2056427) (lf 2056427))) (node (node (lf 31337759285257) (lf 92368640737296) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703145) (lf 123157382692916) (lf 106115288703145) (lf 106115288703145)) (node (lf 794717) (lf 1130534360702631992) (lf 794717) (lf 794717)) (node (lf 3359007) (lf 9076870031144286797860) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (node (lf 1035923583015338118) (lf 8265060162915189489688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 16845438984) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1153022668803866632) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 89620801503262) (lf 112711552835717) (lf 112711552835717)) (node (lf 846771849111306380) (lf 1008898681950617640) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806791) (lf 1071941932995690510) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389566579) (lf 8707800029585975410702) (lf 8389566579) (lf 8389566579))) (node (node (lf 3556974613) (lf 1597494) (lf 3556974613) (lf 3556974613)) (node (lf 134702322573477) (lf 138550008840236) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 137999715532836) (lf 135804116164759) (lf 135804116164759)) (node (lf 210014640652350) (lf 15972810800) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1269907) (lf 810727101388193808) (lf 1269907) (lf 1269907)) (node (lf 1414164371881738282) (lf 963886874261880886) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6510338079) (lf 140754334302278) (lf 6510338079) (lf 6510338079)) (node (lf 3309863) (lf 1153052357631524902) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 756691604051656734) (lf 57728185999397) (lf 57728185999397)) (node (lf 117661100425350) (lf 1071941932593037320) (lf 117661100425350) (lf 117661100425350)) (node (lf 15638233256) (lf 9003074032256896827400) (lf 15638233256) (lf 15638233256))) (node (node (lf 96216999387275) (lf 92369916117032) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957880799342247591950) (lf 116559507521576) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 53331750412365) (lf 1130512368053829652) (lf 53331750412365) (lf 53331750412365)) (node (lf 134705544077493) (lf 828743699055116308) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7822230218758660702340) (lf 954875282128011340) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508519) (lf 95662746697774) (lf 65424767508519) (lf 65424767508519)) (node (lf 794709) (lf 936839992360697894) (lf 794709) (lf 794709)) (node (lf 3252619) (lf 130855843250256) (lf 3252619) (lf 3252619))) (node (node (lf 999886538786652302) (lf 112159850332176) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224227824150015983770) (lf 12885540928) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668560) (lf 1130538761970434152) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408183) (lf 140753461166128) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597579) (lf 3162439) (lf 9076897090125446414440) (lf 1597579)) (node (lf 95119098552453) (lf 774702703623634968) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 15033172040) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 8559955857719852957704) (lf 1876069) (lf 1876069))) (node (node (lf 756683911430455428) (lf 774708755769425936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044936279962452104) (lf 1008893184392675358) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5436416009) (lf 828747552983023628) (lf 5436416009) (lf 5436416009)) (node (lf 139104127393965) (lf 9076689873965052117004) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361882121) (lf 1135001675037114412) (lf 44531361882121) (lf 44531361882121)) (node (lf 11215908654132681343016) (lf 11543167020) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14295916691) (lf 1098963531296833558) (lf 14295916691) (lf 14295916691)) (node (lf 974965) (lf 1153035863883120662) (lf 974965) (lf 974965))) (node (node (lf 711652314142883974) (lf 684626313432203280) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362543159) (lf 954862082686779444) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 138004682096688) (lf 1827019) (lf 1827019)) (node (lf 3375377) (lf 1153012775078117412) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 1008889885857595416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441187619047702584) (lf 117661971955796) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 9002749773083725561864) (lf 1892455) (lf 1892455))) (node (node (lf 3020038157) (lf 89620398653464) (lf 3020038157) (lf 3020038157)) (node (lf 59926403964941) (lf 7527055300772736909352) (lf 59926403964941) (lf 59926403964941)) (node (lf 7315496973) (lf 16845488142) (lf 7315496973) (lf 7315496973)) (node (lf 16040935598) (lf 135249460641806) (lf 16040935598) (lf 16040935598))) (node (node (lf 1543675923) (lf 1008913530995081268) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 954857684640317484) (lf 31339638464533) (lf 31339638464533)) (node (lf 134155184283796) (lf 16846225512) (lf 134155184283796) (lf 134155184283796)) (node (lf 1711436585662906428) (lf 114360350015526) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10330428896601853558792) (lf 7527046280379342618640) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864792845361676440) (lf 963875879145439286) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389369933) (lf 936857584546742342) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 1044926379994775590) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 1008889885857792024) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459221260487196744) (lf 1130494775062216712) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 16040911015) (lf 9002902895471056437256) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891648401546) (lf 10940039198) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8707709974640019669132) (lf 918826688061177896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 43435743043599) (lf 1130538755930636302) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389566565) (lf 1153056754067488782) (lf 8389566565) (lf 8389566565))) (node (node (lf 5704687637) (lf 105564055650368) (lf 5704687637) (lf 5704687637)) (node (lf 134702591025317) (lf 8264952088618760306734) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917328870719638) (lf 1130531060825522212) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224555201) (lf 108863999754296) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 156136825651220) (lf 98965710602256) (lf 156136825651220) (lf 156136825651220)) (node (lf 1548443) (lf 14362001462) (lf 1548443) (lf 1548443)) (node (lf 778319) (lf 1071971070926241872) (lf 778319) (lf 778319)) (node (lf 3457325) (lf 1044936275599491120) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128457) (lf 783713201413275678) (lf 57727649128457) (lf 57727649128457)) (node (lf 598087) (lf 1107970729612066824) (lf 598087) (lf 598087)) (node (lf 16040960235) (lf 78074720927756) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911371) (lf 11275624488) (lf 96217938911371) (lf 96217938911371)) (node (lf 855780147877691534) (lf 9298167911833444024360) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412305) (lf 1130531059751780372) (lf 53331750412305) (lf 53331750412305)) (node (lf 1103514964915290292) (lf 8560117993903508357140) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650343447) (lf 13691805772) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633258007) (lf 112161863598126) (lf 65424633258007) (lf 65424633258007)) (node (lf 794697) (lf 1130533259983028262) (lf 794697) (lf 794697)) (node (lf 3350935) (lf 134155988795496) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 9298113855443775946768) (lf 303139) (lf 303139)) (node (lf 532541) (lf 8265105220901695832128) (lf 532541) (lf 532541)) (node (lf 13060808272824844976162) (lf 1130537662861443182) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3391803) (lf 1153035866164822072) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 1106053) (lf 3375425) (lf 9076897063737167347768) (lf 1106053)) (node (lf 1368227) (lf 7526983234382605828120) (lf 1368227) (lf 1368227)) (node (lf 499757) (lf 112155421147208) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 140753998405750) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869320014209030) (lf 3506557) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 101716168335497) (lf 98966650126366) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453641) (lf 698139315498287116) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478765) (lf 108861046964236) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 783713206245908618) (lf 810742501865848876) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8781505959233624260750) (lf 7895990184446622285868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556881) (lf 738675561106538518) (lf 123709085556881) (lf 123709085556881)) (node (lf 974903) (lf 101165136543766) (lf 974903) (lf 974903))) (node (node (lf 47832446984211) (lf 1335374) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407855638) (lf 8265096203806836424750) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 1130538757541249062) (lf 778333) (lf 778333)) (node (lf 3383707) (lf 135255768875116) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 9297933715856727310360) (lf 125906229502117) (lf 125906229502117)) (node (lf 516151) (lf 116561923440716) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 9127198728) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 107212047974416) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 9298167906335885885470) (lf 11745468587) (lf 11745468587)) (node (lf 5302214667) (lf 1044920335097200652) (lf 5302214667) (lf 5302214667)) (node (lf 9298226494919463764140) (lf 675618012652552206) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10035389090457605750796) (lf 107214061289518) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7717953587) (lf 105564659515436) (lf 7717953587) (lf 7717953587)) (node (lf 64327135158293) (lf 16845668388) (lf 64327135158293) (lf 64327135158293)) (node (lf 958569) (lf 101166076067876) (lf 958569) (lf 958569))) (node (node (lf 963857191810515078) (lf 711647910793822224) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737953542169) (lf 1008905279020580916) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728667) (lf 1130512370469748792) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 140748494602276) (lf 3424537) (lf 3424537)))) (node (node (node (lf 738671712145571973) (lf 3473755) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 127005338443943) (lf 864774696573861912) (lf 127005338443943) (lf 127005338443943)) (node (lf 141300197728441) (lf 138552827412566) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927751) (lf 9002758780282980319240) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017446539126980612) (lf 1134996726496591896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 7822230227550390878248) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 828747553117241358) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662547) (lf 747675606690611214) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 112161125400630) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 8265096202707324796972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 47834326425623) (lf 16846323828) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224653533) (lf 135251071254566) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 828746454143238280) (lf 783705503623921680) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845361676440) (lf 112155421147190) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 16980386013) (lf 1071965573368102982) (lf 16980386013) (lf 16980386013)) (node (lf 3260709) (lf 9076626837863919976486) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 117657945423896) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 891797947497889800) (lf 1630279) (lf 1630279)) (node (lf 7047028777) (lf 9002947931467330224136) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789811215) (lf 810740302842593320) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026184060967) (lf 11274879016) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465414) (lf 1130493676355878932) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727329169461) (lf 108861583835156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516071190661) (lf 1135012670153392192) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 1008901980485500974) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 712789) (lf 1130537657895387172) (lf 712789) (lf 712789)) (node (lf 17248813248) (lf 135252279214136) (lf 17248813248) (lf 17248813248))) (node (node (lf 1288063580368977934) (lf 864770298124697616) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 2056383) (lf 963875879145504832) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 1130538760359821392) (lf 14967038111) (lf 14967038111)) (node (lf 3211569) (lf 1098987168514752560) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 9002947965552190685254) (lf 1597573)) (node (lf 29140078370853) (lf 756688303906160664) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 138546787237960) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 78074452492296) (lf 1892515) (lf 1892515))) (node (node (lf 92919001325703) (lf 3408255) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160357) (lf 8265006123018195828766) (lf 128105521160357) (lf 128105521160357)) (node (lf 663625) (lf 16845471756) (lf 663625) (lf 663625)) (node (lf 13429788191944442740780) (lf 135249326424076) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 9346855575561) (lf 107213927022636) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416622121) (lf 810742496161595436) (lf 35737416622121) (lf 35737416622121)) (node (lf 15034097808) (lf 891797948437413910) (lf 15034097808) (lf 15034097808)) (node (lf 135805928259798) (lf 17181098006) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 87421443301523) (lf 15033720928) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 123156980039726) (lf 1515577) (lf 1515577)) (node (lf 1558297154291384394) (lf 108862053597232) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3326217) (lf 17181868148) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3539277) (lf 1409392645) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 95667712540696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575599) (lf 963886874261880910) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 127552476479496) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 10939924496) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 7527046293573482151976) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 1098963530625744908) (lf 15772246155) (lf 15772246155)) (node (lf 7449960495) (lf 101164599672846) (lf 7449960495) (lf 7449960495))) (node (node (lf 114908697043081) (lf 13087653934) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308936883) (lf 1008900880974020652) (lf 16308936883) (lf 16308936883)) (node (lf 7852433429) (lf 2056240) (lf 7852433429) (lf 7852433429)) (node (lf 1693418338862825528) (lf 129753378816036) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 31337759301641) (lf 6420223621556246741008) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543145) (lf 116560312827956) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 1130531062167699512) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 8560181053094384680996) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 2617319431) (lf 2617319431)) (node (lf 1035923583082487970) (lf 954846689523990552) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 140750441906360) (lf 698136016694919176) (lf 140750441906360) (lf 140750441906360)) (node (lf 6912794663) (lf 1071931485487235080) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 810737553727979550) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125925) (lf 864783491727278120) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 1044920335231418382) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16309182643) (lf 140747018207246) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 123156241842230) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 9298122878036193493036) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038389123694614) (lf 747687708499165220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445872513900345000124) (lf 13959299120) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101165338640520) (lf 7822203192758487072784) (lf 101165338640520) (lf 101165338640520)) (node (lf 516147) (lf 117653516173366) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 1107994370387132486) (lf 6510338135) (lf 6510338135)) (node (lf 3211559) (lf 9003056034351061729318) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3309935) (lf 13355901063) (lf 13355901063)) (node (lf 26940786647049) (lf 6346436652957855711262) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736550504854511622) (lf 1044920334828765192) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 128108541542568) (lf 9076842994153359736840) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81604190059559036492267526) (lf 92369916067880) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026049777679) (lf 1008898681950814248) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 137998641790996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664461525) (lf 134150351650836) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 810731505810817156) (lf 1335368) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772796967) (lf 8265006131814288850990) (lf 31339772796967) (lf 31339772796967)) (node (lf 712777) (lf 137999849750566) (lf 712777) (lf 712777)) (node (lf 3195139) (lf 135253218738246) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777367054) (lf 954842291477479440) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1400987) (lf 112163071557696) (lf 1400987) (lf 1400987)) (node (lf 141302345474257) (lf 1130534363923857512) (lf 141302345474257) (lf 141302345474257)) (node (lf 3424565) (lf 1108013059601662000) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 9076870049835984470086) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 8264898033328603856920) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 1135023662652096584) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 8707502788712033533960) (lf 1990851) (lf 1990851))) (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044936279962468516) (lf 8265060166213724373022) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 598025) (lf 1130494775330652172) (lf 598025) (lf 598025)) (node (lf 139104127590605) (lf 1098955282677366796) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898505) (lf 1008913530458210348) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941055115281) (lf 9297969755648862617644) (lf 26941055115281) (lf 26941055115281)) (node (lf 5704933395) (lf 1130531059885998102) (lf 5704933395) (lf 5704933395)) (node (lf 16577773782) (lf 828744798566744086) (lf 16577773782) (lf 16577773782))) (node (node (lf 118207768879239) (lf 16912769148) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655861) (lf 12080037940) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 138004279394352) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 7305658340891777351716) (lf 3162383) (lf 3162383)))) (node (node (node (lf 172037) (lf 3539279) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 83567715991576) (lf 56628540153895) (lf 56628540153895)) (node (lf 1581121) (lf 15033172046) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 17180983304) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 774708756306296856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 8264916056523206393896) (lf 26941055131661) (lf 26941055131661)) (node (lf 7315529805) (lf 698140415144149006) (lf 7315529805) (lf 7315529805)) (node (lf 16040935654) (lf 129751902421006) (lf 16040935654) (lf 16040935654))) (node (node (lf 114358941237384) (lf 954862087988478004) (lf 114358941237384) (lf 114358941237384)) (node (lf 64325255864371) (lf 7896125292435443646508) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364884) (lf 13959913552) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072701) (lf 11140464678) (lf 2072701) (lf 2072701))) (node (node (lf 1677893641) (lf 6420241635954756255760) (lf 1677893641) (lf 1677893641)) (node (lf 106115288703129) (lf 9298167918430513791028) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820749) (lf 1130537659237564472) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 1153055656032239652) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 112160387203096) (lf 1384489) (lf 1384489)) (node (lf 5704884297) (lf 738675560167014408) (lf 5704884297) (lf 5704884297)) (node (lf 15638257831) (lf 7674737322161552801800) (lf 15638257831) (lf 15638257831))) (node (node (lf 774698310208405636) (lf 954852741804097566) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062952877763674276) (lf 11274731560) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523106831) (lf 1130534357884059662) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852679221) (lf 9003083042754686468110) (lf 7852679221) (lf 7852679221))) (node (node (lf 5704458261) (lf 138549404860470) (lf 5704458261) (lf 5704458261)) (node (lf 103916265447589) (lf 810743594062610478) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068487) (lf 891802896575283236) (lf 135804653068487) (lf 135804653068487)) (node (lf 210014640521278) (lf 16375513136) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1269899) (lf 810727102596153360) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 1008922871206674486) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 1044949473161969744) (lf 6376054863) (lf 6376054863)) (node (lf 3326247) (lf 1153055656166457382) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 8264898036627138740254) (lf 57727112224777) (lf 57727112224777)) (node (lf 126457193447558) (lf 1130534357481406472) (lf 126457193447558) (lf 126457193447558)) (node (lf 1925227) (lf 1153051256106614792) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365063) (lf 954855490918711336) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122169870) (lf 9298113868637915480104) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523155985) (lf 936833944576983060) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135041812513980628) (lf 891794094777827348) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954862087049461892) (lf 1008918477656555596) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424767508503) (lf 11677532206) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510256153) (lf 1130517866820010022) (lf 6510256153) (lf 6510256153)) (node (lf 3260675) (lf 135253889826896) (lf 3260675) (lf 3260675))) (node (node (lf 999903581552459926) (lf 954842291477528592) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548349) (lf 7896161332227578953792) (lf 1548349) (lf 1548349)) (node (lf 140752589652176) (lf 1130534364192292972) (lf 140752589652176) (lf 140752589652176)) (node (lf 3424567) (lf 140753863868464) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335443) (lf 3211591) (lf 1153056760107286632) (lf 1335443)) (node (lf 125905692598437) (lf 7527046284777389129752) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 16912449608) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 82472499068936) (lf 7315726437) (lf 7315726437))) (node (node (lf 756688309476966532) (lf 810737552788455440) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1400875) (lf 10603839518) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 1130504670935449612) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598604) (lf 8707800028486463782924) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44533509398541) (lf 810743601377476654) (lf 44533509398541) (lf 44533509398541)) (node (lf 11215841098488869093392) (lf 1135001672419295276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16309215443) (lf 1130537656955863062) (lf 16309215443) (lf 16309215443)) (node (lf 7986913337) (lf 9076843001849941131286) (lf 7986913337) (lf 7986913337))) (node (node (lf 7895918115861830975622) (lf 7822104113566684741648) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772715033) (lf 12080185396) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056415) (lf 134150821412912) (lf 2056415) (lf 2056415)) (node (lf 3457297) (lf 828752495148138532) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952419553314) (lf 10200989720) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702576) (lf 123159530176596) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449944167) (lf 1153011673687425032) (lf 7449944167) (lf 7449944167))) (node (node (lf 5167521805) (lf 864780748853870616) (lf 5167521805) (lf 5167521805)) (node (lf 33538393350181) (lf 783718699374067752) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947084) (lf 738675560569667598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040902830) (lf 17181032462) (lf 16040902830) (lf 16040902830))) (node (node (lf 3422724115) (lf 12080021539) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864357) (lf 963864884029276204) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 15838961772) (lf 1761367) (lf 1761367)) (node (lf 1711436585126035516) (lf 127554489745446) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 84122774184073) (lf 774698305979777040) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565532881064) (lf 1008911876090232886) (lf 105565532881064) (lf 105565532881064)) (node (lf 761933) (lf 1130517868967493702) (lf 761933) (lf 761933)) (node (lf 3522847) (lf 1098969576328527910) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 10201186328) (lf 57727112241189) (lf 57727112241189)) (node (lf 1459212463857270788) (lf 85221278351368) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 16577781959) (lf 1153030365385375752) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891447050372) (lf 1134996726899245086) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062952877763625100) (lf 92364211814440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197556239) (lf 698140415546802196) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389566549) (lf 82473304375316) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840614172431630340) (lf 954868685058244672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 98967723868206) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951382) (lf 1130533259848810532) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249042656) (lf 114361557975096) (lf 17249042656) (lf 17249042656))) (node (node (lf 156136825651212) (lf 9297969740255699828752) (lf 156136825651212) (lf 156136825651212)) (node (lf 2056381) (lf 1135024762163740726) (lf 2056381) (lf 2056381)) (node (lf 6375989279) (lf 1130534362313244752) (lf 6375989279) (lf 6375989279)) (node (lf 3359023) (lf 1071957873766367280) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999369) (lf 783713201815928862) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047028807) (lf 1130538755527983112) (lf 7047028807) (lf 7047028807)) (node (lf 15906726091) (lf 90169349013516) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911367) (lf 13087604776) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664260774) (lf 138549740404776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 1130533258775068692) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298262528114529304756) (lf 1153035863748902932) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47830836387863) (lf 1135019267223158860) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307581975) (lf 963865983540903982) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510157849) (lf 1071947981182058534) (lf 6510157849) (lf 6510157849)) (node (lf 3449251) (lf 135255500439656) (lf 3449251) (lf 3449251))) (node (node (lf 319523) (lf 117657408552976) (lf 319523) (lf 319523)) (node (lf 8389140541) (lf 117660629778496) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 1108016360619688046) (lf 1892581) (lf 1892581)) (node (lf 3473723) (lf 9003056044246666379320) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p31112 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x186c39986cb0b5921d6328866c8eff1dfc43a512b90f22072894d12922563cfc12c8f2ca25709c41328f22a2533c947a8825f1e6d449e2cc85ab099508560fe8214a24b0bf435d5123848a1aea890c6510cd5447e103865d0c36005c12951178e66445a6a4cd490e4234ea88ec6210922118288dc7950f8944667bb87211ee5445e36385aca22b0cf43118035042d444e15380b302014446888811f02223aca888ce7d02323a22887c6f30e9d03860a2817081bb037400480e0a21b10940be81eaa21710a407681eca2131bbc374861aa20f1024345873e8ee317ac21f885110a620320fbc1d303ed1d4629681dc889f17343a841798e621d3c3a886c50c6a186a0b9c173001605e2226c205007e18e41ae828d045d028e22783d708990286051800701411dbe00287710edd11e60378478a20b17ac3ac9103a07221323d3c8770f4d11e622885590cbe11e27f7cfdd0e4a3fba880c72d0e423f8287dc2850cdd3d36028811b21f63d3287fc623042943ee08d804f009243ea87eceb50e5a3aba87dd0dd1e6d43e628c85aca1ef0a9c16a50f599ae33542d650f3a1e2218240cc84b103143c643d87c2a1df0cd41e050ed8caa43a2527c52b149d1f2e0a383f48efb1df43e540b783ae02da875c0b5020511d62288474a1d3114423b50e78cc60bfa86ec45121b943961e68cc2a1ab087401147858f7e17ac3c288548f6b43543da50e38d560c0a870c4e920a71e043dd4835a0a620d286fc67d0d6d43763318476a1b7198412950d9840e095286bc14503394356446884ca1a7058c0b48022a1a30a9c18150cf8b9214d2866c45108f1432e228866308f14326103866304a91e5643987949063223441847a390da1e8a863c6c50ded4316624869d16a1430e3f18584a1831cc43a850bf90f6205285ec66304a542ee3d5884e8f031e0441a47db91021f6a41fc77f107d42e640c884b0f91222e2e684d09083103c34747e3902a21ec42047878fde21dc3d646bf902a21ec43043cd83a6075c08141278a0e13c435f812713e230345bb80e90bba10ac35987591116224c3c38781100e21f43f1883509d6162485c8be906260bdc1e6843ea1731d7460f90b7173e40d45738311178a08d417c50b78dc2101439e50b58cfa1a82859c38f089142c63f78877110542be445888d0fd542b615382fea157194c335469b854e1a6c10f82d6a15318c437c860b0cd5429e2ff8710a14b15ec60a50a38e4e1cac7b050a18e4a3dfa33ac7211ecd19ce33985ff0ce91e0e7b2872d1ef9049e093875d0d7e141c2f685c50f05427e30586110d6d42762ff86010d6d426e2218886a1331ea443e908f83be1cfc05c86850d1d41c632c871090cf194433947bd80ee389a3c1c9f1181a307c2ee8867211e2a5421681ed0f7a1e0c44a905a90cf102c2e081d303ee07e407e9071213221f444188870f0e1dfc3c1888b0fde1ec40ef81dd017202f4598840f054e0b54224820d071e426c5cf86e102aa0d1c43383cf0ead426e0a8835d146e14f4528815718294266205897112de418c83f86d30dbe2e7c60a9099004605340a28536a13305b429e50978eae425681c887ca127223c848c87f20fd422e2078448a0ff100c83f5087881e40ce1dd8448946f0edc81948678e0a1c1c51b81951785202e104820b07e9049e5f4850707fa049c8439091181a2b9c2ee842120ee2e7c1d4843d100e1e1c445905a8eeb424c21e41278b8a17b428386bf0ec2422c7ab87450e8627c409380b9017a2cc4347c2a705b5049e6968731096613c474184c30b5a1b1c7a986251a5a1cdc39881270d1e2cc443382a705ae1dd41fa8639102e0d5437e852508b9049e1fe89f1017a108421f880b0f021e7c09380e32092423a849d02d0eb1422e369908521221c9c845509193e20c64598508ba1163d42847c9f1181a039c54a508d895a16b2845c6d30e621cac38e8f4b1eb2194c339866b0512180431786b70ea642261ed82fea10f0c6c4f850858e62105c34e8752a107017c04e8009020542063c387f3070d41fe2e086e10e7941f6832843ca0f720243d5c8810f5541e6832843aa0ef104c153821b20ea131c16b5075843641ce20982d4a0e303fc0fc47ed91021fb2453c45308aa16b2452c8a7114a008a837c325069141b61a79068a0d7077439e81510da614da834c2a708260fd2833c5c103b9419643f8808934f27b407689a6a0c7170439e505f8c6219aa82ec7c120af21e43e646bf8a0e27c482b905f086630345e28b77073a0c4c2ee86bf20b941863ab86bfa05a0f2235ec6bd0c121afa82fc419181a2a5407385df03da1ef43c1889520bb106482dc75720b31c1c5e2505797d23034218842f152a2f140838b770d66039c3838eb91d7a415632c86be821303947564107820e00440844857912e10ec407c785101d1db63b688570bf9414e4388892a0a31d6417b8893209f21c43f1504d8bc21d623efc88d0fbd412e0a28022a093074c0fc50478a3214da43fc88110fd41160f69043900e410644687b4a07f07b481ec8952077214c3de5039911a222a81bc88b11261e1c3c0887d106a1cfc2c484eaa06b0ed4819c40d089140c620982d6a05f10fc816c88b111a201a815c41d07fa0c2c21f80bd101a40a60ef84438f061ec2220c5d10bd50f2622183c90881409e2da83fd03b940962ea841f03d5) (ReplayFast.packedGroup 6 0x4332438c635232d1d462da875090bb075c880485b8cc21c42429c6452269214630f91fa818310240604783a1461e0a425c04b23c1212602791a2908f01748da484580ba4712421c1fd21fd20f6398910e843307f410c421783fa085a11ec1ff047909060ff8240847f07fc11f4811892a47ba0a1c81102851efe40887be8f6720443d9480590a621423bdc8050ef51e3e402878e8953212c254477990961de2411c84b104502ae43880aa905b21c4416479f90e21e7a3f7c8770fdd1e4644087908eef22043bb482b910220aa3d0c88d0f411fce44687f2904f21cc41e479390f61e4a3b5c8790ed517f642e85fc8fff216c2fe458f9092163a3fec8470b1d1e86421858e8f2321142c744a9904e12a21eac7ff07a91dde3fe83d482871e840a140ab8f2202aa002c77700091dce3b980048ed71dac00247798ef200123bdc77b000946563a1863523294836327805d09ae11aa8e3c65b08e546ce02b91c6a34b01748d2515b891646ca1b6c45106d94526399915aa21701748a4444f8e62113a436c5df22151d3e13a886c8da310bc845414f83aa053a258c7330da10ac610482b084a3081c128424f840e093a229c453096108c61028230845f0814117422b840a08aa116c20504590936103824c8d071cd4341474d8e621d3a3a5c7310e99148e398874a8667082c199445588aa148a114c205045107d60e981f483f7074c0fd41f383a607ca3a9c7310ea5418e2059062a41701b486d50c980e24322842c5cd21093b0602b805d1d81482628c855aa40f063c01142df81e6008a16cc2d907b60b7a902c65f21d147be01b91eea26b099489a520380ca200632d90e88f631ec41ea885310014806143806304a7081c32e8252a3ff0cd40ba51fd80c60a1c86d47d7900a1f5a8fdc27b0cd10d661348358a3f3164c2ad51f78cb21c3a89ac1ff05ce44d2899d1330cd144162e99104a3eb02648f9c0090209466e8cd8668a3e3081c330824ea1b7081c86d51ef8c4246328f6d07b0871432e03890caa3d705242d651e983fe0bbc120424383fe090a1acc1ff0c8a0d628f3c10f010546b631a91aca3cb00a40db8084a3c7150c236519983fe46628f0c6452345477e310863f0cd1477608d8082a3b719fc2d651d98cfa1d0c34f48658f1e219433451d790ca1e3a8e6c1c52399155e89f807e8aa3155c2a851d58b9214da8e9c65508ef114403284768f2f21e43cb468d858a189425e868c831b01440d5813d031947463e6831ea39f0064085418d870615340c691a48fcb07fc3f251cd807a027a3fdc88d0ff60f528e5c6530ce2180c38851c988260daa8d1c1ff04c6468a044c62f0111471e32384e508d547161b991a4a17b1b14388453d840e42f229cc5390b2614f2325c05d0c95470e20782d4a38311ac8dfc0f10f3620828dec6530cd91f9612083210f9b1f943e6435986e6090a1a8c35906a20fd2325c64b233e19360ff864c8d1b19e434651bb86be05ca8dcc60d0c1e008a8dbc2e1020946d61c1918b234a467e8cf88228aa315442d651b380a2192a42cc87b10b217f28a8c20704a519363269150811319f43514087810e000404451b1805a118a8d7c6510d75465e8cb8743054e41d43545193a3261a7a8d6c6c50e861bda8d5c7ab0f6d44de15783f4902b44dc40a51a9805a158a8d3c1ff0c9a0e0c12151a583fe193c12151a385ca0902325c64b0a8211b28d0d0bf103d467e42587d4a33b196438c86110d81466e895885ea3330b9c12051978e86465635091938c221bda2b1c6290a52118a2b0c5610b36158a8c8c07121b9463e28c855ea31b14ac23147a587061e928c5c64b0a9a11b2880c041003202bc88083f48f1b212c3c65189807604a438b51158c6219c2436c1fd22291e960ff87a48fa31f443cdc8730f351f4e005800703391e963228059048511ce2288472831b06343e9886d0f490db6035847686d30db41ec8368a30f40f40f551858b86460e2f185f0a17b01c485e5181832a179c2af517f87fe0fe41fd8b16834b06ec0db8ee48343069400981a0a2fb3e3c79a83431de51c061028043045106ce3808ee503663b7a380c1b9035a3c1a37dc14502dd1aa638086030df51a9635486010d4903062de80c1220e1a2c16688850fbb21c43ee517b8cfa1ae28bcc0ad01ad45de36286f883f30f741eb85e503f145d630c8022a2e717fc30086b890cb201443251718d8a41c28b7c0ad02011c5e05680da8e271c4c3058716a2db1a743af4255840e198412a516b885e43422fbc3e305ad17d62fb85910be9200e44b83d51022200a8b4c38711221fde43b87f6a2cf17fc35c516585ae0b7c15480d8a2c710bc35c51618bca17c28afc0ad01b145760eb80d8a2b7146c3685159815a040a880c35102dd3fbe8808feea2af082415480229bc31c6c6f0513180a244c28aad035077605ba8a9c6510d6d45461ba8242a29f10bc224514d85c21aea8a5c0150c354526327846aa00f1c9c3969006a28f196c35b514580ba11b28a1c3dd07de0b528a0c2070cba186a7e5c04f00a23f2a89fd0570f1144f632e86b6a2770a3416a49fd85c21af24efc9fd13be1b7c4ed49fd8dc21b944fe513981061f0e3e1913790f61e2a3f4c8730fd144d633482412267415c42f47e590f21f92898c46b103b020c40e88790f1144be0098019020544b615382fc8d97)) (q (ReplayFast.packedGroup 6 0x144c0f092ef82a214d295fc72f094a4b6427885bd0d164afc5cb85dd018a12fc41492eda0724ba295fc4090d1616f425284f10dc24afc3a052eb8bba4ba621392e78e0e1d5a397cc3b181a2ea45e983970dc2125439752e58bc617ca970c5b708024b8c34586e70e82221c22192e0a5c7115c60f52e1880216dc062815d03c14b7e07d8f98a5bb170c2f952db8776028a96cc50716762c745a18b55162a16f42ee92d7884e1c1c84b90b6a5ab03ec18152cf84660bfa829d05303dd1dfe32b824e8e5f1c1c967872f0efe220a969c03f013d4b4604b8130a59f16f488390b716294b3632f8476a59718e411552c9880a42dc0aa888708860772963c4530b594b1628c8532a14b4294528857914c942962c190a4a53f011494f52c38c221a7a960c04504514afe442882d257b031425f52bb8d662c2a95ccc3b01da2e4a95bc63304554ad65a180c518454ace3338c0ca563199c5bb52af80de11d203ec673181a297c03e8af0a55b19cc5bb8a2f158601f603e86671ce14aae3cf87baa55318b492952a78c66129e01f822c87ab09b4929437f8096045403f42bf836a49443e18086815707f43c5878921e2415c8958215234a11ac23682bf056a0dfc1bc818707aa1dbc25380aaa097019c82552a58c9e0902951d253023644e20a3c14706654a8603491bea39f019c8e781a6a53f05240b74f4d810a3d34043529d8c4619a294dc06b1001483e297920e8ffb42fc02781ff005a18843b7846308c2129c2db84eb0f021ff243cc06910f14a660c1876ea52f01bc2af5279808a49e28f2c62d23c94a562f39048a527001c11752918d920cca947c06d22a14a36022863906c208ba945ca5f09ea29a2944c62324a54a1e404843ca50b190c246802b10cb188c43252838c22180437e52818c4618fc91a9252a3cf009c02591e690cb219404147a38f46085a93fc62124f9466e31f84d523351c5e3168461042a12cc1598716a4fb118c23085b70a2a49ee25f882d0ff946663249198a4f30a3c319927786b608ba93ac649109149b619f926ca4e701bc8765271896649be3168460a4d31924013810f24d149b631582169d2318b4748468389561a0a935c65506d91e8e3d1815ea4d30bbc933c08324cb44fc120526384ae19ca930c6550ce1497e32b8670a4bb018c04f51f3825a47cc04d525b890a19a292cc47b21fd495e25c8adca337466c2355255a46e11828dbc05f025202b48db525380620b0410a5251806e0cf410b524f80b20dcc121524d8c7208ba925c5910abd4926209868e899b034c266524782d6411a922c191029d490e13282e51575490603081c3013d48fe2179034a46b43c491a523d8b3617c291dc0390c5a463419e881b0efa085a91cc05d0c9e466291bd0bf246b2184334523384e2125431682152172118a918c40f089248be1f182daa45b01840e18098a45700fc11447c7a1e2085a3d1c7a30f8d47fe01c86230cd2218485f90f108c2085425982b32311479601c8463042e14948ff51e38c8a09ac12044d3809e09ac8f244cd899a165426948818c9e017417384d5110146de327805d20ae46dc12051bf85f6197486c487985f621e2761cec3232d21de321886110be42fc895911d09ee11aa02dc05b23c50ac61688681056120e601984b90a0a20ec41c90bf225621da02bc05723660ba48df42af855e186a914c14f0045489e17489cca44b182434f42b1815e0ac2911c431089548862c0856b14cd3ebe7d79196a43f166c29a521d8a6605d290dc6512429486625b911ca42f3cb43968f26a42b18bc33645238b8e148a1acc05906b1484e2e18534a1ff015487f521182ca053a8cbc033232d483e3148462a3ef060423651b58c42214a8d0c2e504811dce3b980f08fa30b943e84fab83e610cc1264ea9886207ca439c8731d513e7e1b991b49f2b2dfc0c58b6090f721ec7d58f9504ca3e7a3b9c79b0ee544d68d0846ca21f14d42d184ca9e0716742f848739f423cac24788731e063ca4880c4d70a86302a7d7c827102d3ea62f281f49f43019423a4ec5895a02da6accd571ab216b2748c4b908c121de23085f908d521ce03088770016068c7d080611d8a21cc43b803b1d223caa7d0c48f1e553b1643b800b00c2068c7628f2b10ee00ec89a8e9181223a444f68ea909ae3ca2748cea90232044c7484ec580c211d2761c6bf23c121de030910110ee3b0c1498f2690ef018488088771d8747dc04f487780c23cac880847510ee443c76282871d86135c7d44ec584ae11d47958ec509ae3aa27cbd1e10c4200dc43090bf08c53b167d78ec51f2e3e848fdc64523de415c8fd510f80c211d412b910f050e3b0c7d58fa900ae190c235912b23f7217c8f0510f84ae11d488751f783863c9a43bc06110ee3caa8f7c05505ca191412051e18c4219a28e2c65b219946d6885919fa33e4692880d1011e55468e317866aa203440403084751d52123c79484d71816150479991a315be482c79182611e49468e12b828b221d465e25c911ca26b018443bc47510ed443e7548f291e463c9402b864f05ca2206440910aa2031cb479650ffa41a193c1728880a14742748904fa3a13e47da7ccc5e52091223632890de8fa303c43e88240910320943eb824090f721ec7d182611f3121ee134827b1f2521e632e8250800b1e8c00248778936120c7d748738caa) (ReplayFast.packedGroup 6 0x115c54a482b8e7620ac359845716f920a62838829181a20ae22b8c229053178403e80a3081e10bc218841907ca0f8c2d782df0a0e13c441880b902563a8c252882b2572430434284bf105240e44c4482b894a13ac22b8833183e20ac8608685097d3a8e35e8b7d01da3ae2418c5e10a4a0b5416d863710623b6425184a5185a3a8c3a685e306ba445c37e4ed989d61e0444989898e0e1d6a418c0e3257204c4226874c8b5f0b7c28385c30b8e31041a6d2e318590b7e03e840f0a0e13c416f85af0bde170c911872f0146112c1f1883113120e3c20785e11db22f4c5e58b9717b22da425284050dce057435980ed09d620cc3d587ed03c20d3405c820d05a93b662f08ed89e4302e434282da9db34ba4447887f216e3b624c4c2df0bde028c2e192fa90632a6454a845715410b7e03e850709e20b7c4c485ed1e4217047c18bd317962e5c54585dd094a42dc218887d1f3220c407180fb09d61acc5b44f838b82109c3838f830bba2ea454f8325216e0e5c21881f710fa05ec840501f8d661d62790c5c1085a178482990a5203e1c1c3ab888f10fe170479090b7094a2ea2852cb9717ba42dc3829096a0a717047c18bd317962e5c25290b710fa40e43d087590eae144c35586b30e062da42af855b085e0a9c17f806f21d2091c29e4f838b82407c7c192d71751407e96b8ba29f071294790c5c125d2223c43f90b725763b6683186df175d262616f807d081e141c278872f2446262257cc5df031611a487081ee9313103c2258419014626249728ea315f22a2c54a8a9f15062a8c23484a50bba1acc38684e79f06139a57cc6bd1d46414c1dd87130ce62be45e28bd316d2407c56b4af98ce61c1c7908ed90316306c5c68af9203f1acc333901a9db319cc7908ed915864ac480f4f218ce62bc4959901e9db31acc0768f21239e3b62829c5e114be28bc51f8a67094a1acc076818b20a613aa4c4c40f089610641f186bd1312028a5a6c15503b926260d4838f0b821cdc4c483c3051e0b5c317869f0c1219aa4c4c9890bc23e2c7c08f5b169a1edc81d887f112a418c38d8756969b07b488682e916d126265438a8b064a101437090b702aa42c41a44885911e21fc85b42df80fa103c16f872f01461af41da888512ab1cec7c5488580fa103c39786730d7a3e2c7c086670bef2bc43598ac285bf221403e85ed05be17dc5e2845717b120d63ac883509d517de442807d0bda0b7c2fb85dd25d2223c449878110fe177444284a509e201f42f682df20c61b7c85283b7146e1b442188b8915421acc39cc0ed09d517de5a68c0c85bf17dc4c4898717a61ce42ec85e1186a2a7c28c843103ee066416f816d0a691ce620585bd25d2223c3d5887f2576418c39f84b50da607840a885388bef17dc25285dd2576223c3db87390a7217744aa895302da059416f8a8b085a1d6443681ed0d562da4071916a85bf10c40fb8f9900ce0b7a39cc40b0b7a1b4c831887d110e1e8422185130a6a05440ee45f7894a16f420785dd25d2223c43f92bf0da61ce434287910a2614d41af83610bee112295fd2bf0a654aee43f85bd20c64bc43c848858a0e2f2c6048c23110a1774974888f10fe4aea95ec07d081e141c278872f24464b9475148858a0e308c5e58c2705771c1c36f85dd084e1d5c84a906280fb141c278807d0eba17bc15d88851796308c59d842708121c1c2ee8757111e21fc95e8c2725c316e436f873ca57b17745e584270e0e1d5c447887f18124aee83186d30a66146495ac56f185122162de92bb25c21a2c883887d110a40e441692bd17a64ad4974858b097d4af634585bd094a4af2970c5bd1686129420585dd25c2223c43f87910e7a4bc628986d30a654aee95d8b4318624ad4345840925f14aee95d8885105a21f481c85bd094a1774970868b25794b869748b1ca57716f48838b49255b1b7c83142bb987630b460f8be516aa12942ee84270e0e1d5c44792f50f5616fc20380c525e21e4203ec2bb081a141c278872f25fa170c41e92e524461af4751807d18762f9455492d9188e12942ee842525721c34810c4eb1f0720d43ad4ea3979630246118b7d18522a6421285dd0d6611a438680ed0eb620d4276407d8a0e4bf42e182bb081a20f435292e50e5e3a8c09780a3076e0ed4389807d0d164aea03ecf8300fa1acc9564ea38d4a1c4c95d868b20423a8c97092b4a5772c745a192bb0e0e408a97ec2bb01464bee1db90a4a5f316f436f8741110a20b425f84a508ae303297bd0950e794bd622b8c40a5c316f42ee86b325762da4883909525d14b6661d86b317254afe2898790969b115c61842bb85761d745a68bc50b8e4b942b78bdc969b0aec3ae85c725ca0aec208875d084e1cbc95f8b8d169a30d45d986b30542177420083250e0e20ba95fc2bb08221d74213872f0bb21c342b78b9f16622ddc39d8401064a0a84417c8030eb51cee60686b316ed1cbe217844a869710bc18142bb8a0e4b641a58bcb18462e8c61685dd084e100419283970dc24ba444787ed10fe0d1c39d82bb0eed0d2e96c872f094a4afc5dc85dd17ca109c20084f10b7e03149708c410b8620bc25f834b0f5207840a885350a2614643c88c47111e4bce38687568697170c5f2842708020c943d087fb0a260aec29a853302a21b4c0f08787069520be2e18401105220bc3d087b325e3))) (q (q (ReplayFast.packedGroup 6 0x118c2928dfb0f1244ac86b91bb1ba537ee6ff8e03235a37ea8ddc65b0cfa11443c6886323be1e2482b878b217e18848ec804f229b453412050d780a211b268ecd1d1b0a37fc65991bf23ce336a68ec47921be32ac9c58d18995f09f401686211022118c2b185251a6232bc08d8f4d010606a468e804f1b0246ec6744d1d995e046c04180511e9a06c40d481d503ae081c86b82811a3a33cc02393909a3b074c68e4caf990e32bc1af817303520704042804d1915435e0e9811b1e9a020c0d481b100a24e5468ed0d702e60d7c68e53958a7a33ca9c9c04502ed4e462288022a3b300b48d4846108c612cc2928e079c0e437c6fd4e078c6a4e446ff91d91c0d4e4631a86c5235a380c6c4938f8cfa45026e9cdcf1ba646b46e5538d84be354a9c5c1b11e994e2611282d4a70f01440278d8f0a7a35b29c2c25704fe09dc6c592771aa545d60ea81d70c2e45d20ddc267037602128dcc1d503ae46e29c1c3ef07ca075c0e986510cae0bfc085538183aa074c0d35115a22a34b24dec11f097226f288ad3811a7d2cd60538111018d2c36699847f1a75086610c8a1f812626f408f8d3684332c34594803f004a2abc9ae8879166a287c0aa815708ca206c3be86670432356a59ac091222226f2586c03f007a2c34328938322292c361ee859907d6169c1b5853b161a057459a5383807a00fc1ee83eb012a0a4c50f836302aa2c329c0cc8d07ba0fbc16d82c50b56166426884bd16754dfe24f929b1b814df640a8082a6f7075c0e982fb02154de61f585a721b64de2434c869103211829bcd35109611f9e87887e6a6ef07540e981a9035606746835375a6d204c29abc1d703a64d5a9b9c2e902220c7a9b8c08323ae47829b7c5ab0b3213429b6d36d05d20b946bf536d8b5616842cc85a719824dae17390f4a6d3075c0e9810aa6cb07540eb9364a4cf075c0e9810b079a0b840869266a6cf44fc0415365845a08143028022a6ab18349aa53638c1e185435b5361883e10f29afd35f04b209bc62d535f9a9e098c62b535da6ba09c41328d4ea6bb356c12c8d78a6b704b41e653598c1e181c3355357825a04029aac6130d6d4d4e1389235108524160ea81d7120a240c011483d8b96105441e535186ba08aa9a7c0c503bd4d3631a8532a697082410382fca69316d45a6419b8332066c0115347855a0c0a828c2a101d241429a2c60b0bfe1bf29a1c5e7032a07d29a0c5e7032a07da828c30d08561acc828533f89fa17442da9339267b42ec2f5533b8b4616742af5339880e02f40ef533788621d9a804ce610902402299ac08d026d0c1604b813886030c141f18300a66721fc95653318d660bda997d02d0ead305e37086e5182d4c762e3931ca65b1acc802532b8b6642da994c521029d4c9e2179032a64b10443ae844aa62b1784216870d26294c8e034824ca09b10b482653218ebe028a810c15120414c7e2178a36a63b1d74860531b86be1be298cc707064a200c3ab5317856a0d1286bc06d21ad1b363668146a62b062c989c75b207a07ba871c0e321c54c4631b822aa5cb170c972530f8cb21ae2986c22b0c7218dc3a9530b876e028a883c5bd220d4c2625284be8ef31de43ff52b38bb24aca983c6d320c54c162108756a60722249565301a0724bfe2e992e8a12f176c2168705212e4ab297ec5070b8a17c297cc0cf25f14bee32b866aa5f3032401152f584360a5283cd0790e794bc681c92e38bc24ba296fc43b25b3419439f4883864a220a96bc2330709220e2028882a5a7197412752c380d20c0a95fc5070be14af628e814ea57704bc16d52b990fe1cf2959c7050ead4ac643e90b6a447177c07681eea39f0b5431b822e91070d243f788830e79445e1dd808f039d438610d90a521631d0c16b50a584360d92840c40f0e5d414e28c855ca0431b4c1b34f83846a0e12781c3250e0e08d41c287f711224ba276cc07d0be9133e78184ce9d47102c39f498980d2008a41bc2d107ea0ccc30192c290671b7c3708b9c90630b8c1c2482f826a04e416a805f051a4b4a414c0d305b51fe62dc90b68f7f1c1c1c3473986be1aa22d7c70d064a20ba273c4110e5d0d3621992de85db10b481f875685bf197c239407d8a0e13c403e840f05be16bc1768bd317962f94252875d0bba16fc397922308962da4545841901da1acc2758833106e1e043c887bf112607bc3ad854925ca2f72176c2df0a0e0bb41a6875d0b7e30b21a6c5af05da16fc95e42ed80fa103c2d782df0a0e13c41a687390e5e488c225841905da30c46138b89154212942ee80ed10610bb603e840f0a0e0b7c2d7834d0e7213c439792230896106441480a3071e20f495e92e509ce2a7c5c18ba9186a1c1c2f08403064a062c1c387f50ff21fdc3bb903b112207bc176875a89cf12944c48a9515062a8c38385dd0d6611a42734989931203b457ccb770ade2e324c4c5df10622ddc57c8b8c90631c1c3599020905330ec6168c1f17262aa425292e501da2be46234739881e13c43ae8c3b185a310438385dd094a109c3ab888f11261fb43c887810a2614cc29a882908921b442188b9325b21ce4554482982a21b4c1c7835f1772100c837434d80fa103c16f85071052112c3ae834c905310c4217841905be141c27888290eba30ec6168aa925b24ae4415c5dd094a20d2414c431085e141c41588291532) (ReplayFast.packedGroup 6 0x36b46488ca7018e09c456f4dad823e0b0425c8d5b1ac23ebc6d64c79994a0b047954c4f89e6195c007828b242a4452001cd37191a34cc6a084d50972000a486cd2504da34c2279c4f30c2213cc486929b1a652af62d585a10b32169c65082c11ab1238e69482e71a8113ce1f788e31a6e34b488a83e505fa2af4279936d1076312c6278caf0f9220648cb4c4f999e0b946bc4c4b9a9e0b9465f483b8cfa46ba279cd2d157a0f941f782fd121a0f7447182d509e6183c48182c121d2355a279cd371a5a2af408f83e507de0bf448683dd11c60b5400781d503ae312c41d802309e64d7462782c10922356a627c9b701262aaa279c5ab0b4216642d384f321da31e2625cd371a5a2af408f83e507de0bf448683dd11c60b5400785ab03aa16640eb84cb1076008c6278c4a98f331e46b84c4fa6ba16ac2d085990b4e43b46278c7984b23562625c9bb01262aea55ec3e507de0bf448688e31a6e003c6968ca1192a3214648825902320b942798969a37243a2279c5ab0b32132c4b489cb139a13cc4e4496981262afc55d84f3157924364718d37001e34b41f781d507ca075c4b4890d05fa312c64a8c851922096408c84d705ca2afc49289cd0126008a625c3ef121a16ac1ee88e305aa34dc696859908f6132c25c8c4b023e353c7608cbf0c9e135c05382e5238124364b483dd07de238c16a8d37001e34b42d58599191a31e4265847b26ba047c48689bb0126495a4ddc9eb018a26ea486c1d503ae008c48682c11a4931e688a862f270619aa308c3ef07ca18424b4c3dd07de238c16a91150b561664302861318f1238e69b81d703aa16ac2cc84cb040a003c01f8023107632340eb81d5040a00fc01184b908f625a241dc4511a6520e60ea81d711c2238c011479385aa1a8a063d15b1941000e23d80330a0a20e441d80030f26031a8adc4d51955446e0db8ce89d2318bc92f4dad89aa1412640c81508bd31f616a86a498f3132c3514c63810644fc8cc4557809e155c8cc4c57804e315c6ba8d4f255242e47484c57804e013c041878b0f1243c482b919925523582627cd751a9e12e4625c2c11651003e63e800f1a752d6e13c8dac801f44541f783dd0c5e003c16a866b2372087433946d9992a35fc6b880571981184617f9368801f34b430891bb001e445431783ef07ca1b6497d82fe925f120469946d9801e1844696892f26ea4da41ee83e50db2125c4e44b178caa19aa497d3691a5a04c4438c9d113d21f4618589c28db34db432b82510512112233bc647226118460078c75189644543178d2d07de07541f281d7125e1a8435286770c26185430480230db2184462d82ff0c924da462780a70222015443887d104ae09849af935118c521c627290ed18cd1846696800f222a18bc625892f0d4a1a8433b860903ae075430a861300461b6458b866f03ae075488a862f0d42185430980230c220a140238c8110e205b437c4b17896600cc1289369050a0a246278c5718c6029c08882c10c5a0f5488d80c68db331d41f783e516b61b64627830305d2456a36cc4b324d6319c32386d9051219ba36cc6d9050a4c6a36ccc6318f218a401983dd07d6315c1b281fd05820cfc1ea8b170f821f243b688190db211928adcc7907ba0fac12882850512315c631836505820cfc5804b5b98f218a463a83ef07ba0f942cc83eb0b4e316c17f82e726d2313c02a9253008a456c628853b06ce2d6c631525398b6315c9af925320ba46628adc28f0cdd24be63a862f07de0f942cc85a722b643ec62d82ff05ce24bc147935124f231e4628853b0a5e2e22497c62f21f6316c1738c810e86318c10285990b4e31e498d892f008a0884628853b16b714bc1a08b5a925f07540eb892f00454c6e1ee83eb256e4d940228366a1f7195c87d515b98ea456c8d15289851219ca8adcc570c7a195c32a8c5b26be319c173805d25524174120400fa716003a7e5c02b004e32420c6c26f2551003e88a818d18fa34b46538c6f004e046c0078fcb1ab64aa431687c90f1a456c95191e7009e333c9bd8d78a2b712044008dc09f9731bc00786372512437c31e865b0cba3f2c6bc80830f12499c82b8849199d003e33e825704c609bc13c8d791ab636b4103865d0c6e4d949bc800f0c35063688a8c7d1a5a0fbc1ee82d526364e2c65386372512063240ec051103a456a0c6c11b004e20046e0805121be18f48dc86590cba01146f98d7919f6098c0c680831a2a1e249c0912b0a7e435a9c5c88d22294c6e63e9115111a31ba944c801251244846375289890244846e051d989324762942c499092231aa8ecc47f18cd31f624a8c7ca1cf0fbc1f281d703a6042c873836ca37f06a4026819d1a1d46ee08d8c8ca35b01449424e03810601446994dfb80ba214a02bc0a70222139402b4d1d8cb2437a657c271251131f669691150e5a1c9c3908c7d04fa32ba63ec5990b4e318c63c8c8118fa18d48d686c50e864c6c29a4cafa22a34b43968dfb195e42fc4308d1d23c1374e6e9865d0cb236126e9cdff0cc235fa68ecd2d222a1cb46fd8caf217e21848ef802d0e421c9c2cc85a70c7a190c3228dd30a6634746e78d710d8a216a6e9d1151a3a374a6fdc02d0e421c9c310878b0f1a42fc431846323be159c6fd863d0c861914016862108c614946e9845123b137ee3c6886323be00b4310878b217e)) (q (ReplayFast.packedGroup 6 0x209c751809123724852751cea30139031e41781c304ae017c0318065104e16842d3855d07de0f94317921b237a0c1c0638d291f2a33246e78dc705de0e0c2a28b649f2b35040e98d2119b6150c1c18b650d662f3a690c2ef09ca3e5453f40c78b420fbc1f283070b4e157465b8d091a1e3464690854105de031a7d7c2d31f5d20be4178ec1800e3a8e01d80029bc30f742cc86a50d4618d43a6461383aa075c3098615004520be41782571d46018c3398de09d47095c04f4de58a9a2dfa6f0d35d1b2a4e346b6482f9bc2095c31b822d05a6095c1f783dd105e02826f0cde1025e000c03182570ce6209a6f0c25701411e8e1708de08c5718ac1a187a29bc3415c120486590ca1e226d6c28f24c108f613182e5035e0dcc1bf913f047936a605e890299ef0fbc1ee81d701b2037402182d6995f12042354cab8082035a643c12f0076027263cc1d503ae081c0388022989f18b401c91390429301e12e808290cb07fc3cb9057047a03bc0c1876a893f097424f864510c9272e17289ca966717840f64487890e4dfa559c00702152ac630f826b0cd12abe034810a943f4a149b849bf9b2637748cc8d74937b170475149bb9b2613546c7495ba08610f2493cd95091a363a491cadf157603b4539490f9072136426b8dc691df202421c48ab8b821cfa452c4d9195520e62d585a10b32169c66690f509aa3322413cd2d1a76099469447e78fce35b413e8d788fcf098c1358d948f8b074c4d285ab07de16841f285990b4e0c0c4d889af01da330c66690f526da13540388cc88f271784971903d22191d3e657831f8fce0c7a0afc2e723a24662002c00502bd094632d917a818f13945bf400f800634b46468111023632ec02f8c528007445400780c707ba0fbc00182d5043a46e410f820522ea094434a861b08a20a445868970800744540078003018e34b40ea83e503ae1d3c1028637007e0a0c1488231004611443c99035161a256c18c890e8f2711440ea81d70f262c34452479387de0f940968cbb05fa2c3469482e516ed1d3e696800f0006031c12b8251191a12cc0198d2505824aa43e28795166a1d3a282c0390c5a1414954474fa6b632ea279c44910e1094600782510006031c049850a84a307540eb82510c0a181c0114251a22a003c06383ef03aa0f740eb82510046184c27982910f2513ce0eb81d504a2008c30991150d4632340eb81d504a2008c8dc9115001e000c06382571a5a0fbc1ee82b305aa0a0c3a783ef07ca13cc2288dc11af20fbc1f282ff1bda4d5c1738ccf09ca249a3a7c45107de0f943a782ff26ae4db4491847f1ae233246e391ef0f9a4dca3a7d1b907de0f94279d35b05fa45ea128d11507de0f7410286150f25031e06386730006003c69683ef07ba0944102820705aa4d7447084f305824d6c1038c9507ca4d2c64282e511c913ce307820521d213cc47742518e9e0f741f7800f04a200fc16a80c70ce634b44138c8d058232bc3e287e9155a2c3440090e71a824dcc65d4827807e34923a7c00f04a200fc0638d2d04e23492128c0c71a5a075c0ea802311fe099412844f388fe355a128d1b922a234a2063c6731a75000e007911509e6000c06382511bae0a2c90d4251801e13cc10380c71a5a07540eb82510e9e00fc01184511b7a11fc478827b1b52436c2268de11bc91d3e0638d2d0006094400791150cfa16ac2cc84cb07de0f742d382d518f23cac1388839155e00f455684570d462acc31a853a84a3003c2798207018e329488a80030cfa16ac2cc84cb1a5a0fbc0ea83dd03ae0a1c14182d518f2094401186050d4509467958da907ba0fac01e809319ee0d8c50f833d017e26e2063c5ab0b32003c2798207099634b41f781d507ba075c646811f018e095c145828305aa09442288023012626ec2488d5b058226f2128c2511ab6370425c8033058218b410a847b0a0b42e423042518b5616842cc85a70922465c761881b0c861df46578d58843332bc3119234818f031c24881d703aa13cc1038219004634b40018879191a047c2d58599099612e409a88aa8433086469680c709e6003c0018879191a047c01f84b9232e205c40d88270efa14146578cbf09ae355a10ccd2d018e13cc0078207191a07540eb8451004600fc8cb881b0efa32bc69240c7a22a13cc2d58599001e081c2658003243621e46968c8d07de07541ee81d70972031c2288023007e00f416a8d5b19f60b043168218818f333c6e0847b09ae301a001c00f09e634b40ea8c4f0006095c143828304a2031c6488ca71956327401c86230922477c43090bf21e2118c10b874f0a4a0cd4643803d02ed031e696800f09e6313c0018257050609441ee83ef05aa16ac2cc84cb21ba2ac40638abd092236b2063c5ab1a5a003c2798599040e132c627800307ba0fbc14182d504ae094486e811f222a456c04980c7137d2ac66e08d5b1bda135416084b9166509466528ddd1bae3cac24a9280800734dc696800f09e6313c760820707de07541f281d703a62ac401f91b9004609441818103021a11440014ab19a5a003c2798c4f1d820fbc1ee82d521ba16ac2cc84cb018e2ccc55884b9192209c465340c7818e12e4594847b092237028adc1d503ae008c30286130d453b061598faf1d8231e27d7c03f26c93b067608491194e0b046ad4ec19d82437455e4ec188ce) (q (ReplayFast.packedGroup 6 0x1e6625984c7223a364a271c0811a7e0acc16988431aa5136e028802d021a020469f81d709b6036486e80d70966364c15982d3223a354c40d84dd8efa210a26dc10d0c8602e404080430c42354c26d80dd0566210c3e087c922562064235846d08c212942eb84f724fd136e32180811a7e131c6c9887723c1121e02b8d3f090e043426e8d8f1b360144271802509b5138e6cd90dd1376303226dc6430172020469f80430c42354c8cd8d93098e037415988430f821f24895881909b513760868d3f0b5616842cc85a7022a048426e84e321ea377486e86d9800e0f32271c64300a202e4040802d23be218442f90bf2256136e235846d09c2136c93f44dd810234fc6e38dbd098e437406e802500860acc6ab91df21e6210a243c057010207540e9802d07d6371c8ef88630f1a020c0438049237d0fae05c808100a2190c89880830f161e243c690bf01df44ac43180ef08d9061e15980de81df175c321862124b61184252927c818f04ac1e640578102000c00780490f36015c03480c7193203bc64a802701061e3443185fa81df0204001805700d2031c3cd8c9901de00b432280030092003c040937081df000c024800f1b2a329c6bc8ded004e318a063c79b1932015c69f867d0006019c034879b0092003c04083eb018e32846b88d0f004e020c3c4905723c61e94170930f1b9d031e040800f000601243cd805700d2019c69f867d01de0fac0c38d1d018d061e32180e30102009c04191310f161e2482b912b030e34244fe91e2830f190c23685d709e21aac040918b0a8e121c8d281870ff9121e3558d3f1ba6437a1f5cdc1194e35e468a80270c9e211c0418df30f121e8c98740ef9a7e19f4001805700ce01a43cd808107d6121c0778dc11af23454423930f1be503be3cd805707d6000c024800f010203bc258c7d50f1a00b404140ef81021e6c02b83eb090e34fc33e800300ce01a48bd930f01de35c468787a51b9d03be001805700ce01a4024800f01dd121e00180f9001e27c21f5c4871bae12346de40ef8102031c01380ef090235e468a88471be503be31e848d26e1031e6538c8b192a32cc246884680af1e6c02b8dc11992363c0408ca11a7e12648f3878920ae47bc6b88799194233246e384990102479c3c6886323bd015e077879b00060124007808100ae123432186d9018e009c04191310f161e243c690bf2256218c25883eb23be33521f5c06d196e1aac1f544b1800601b469f84e507d61e6468c43eb8c860124236853f231608cc6e98d3f0c6e001c00b83eb0b4e188423084630966149427184dd050208bc1ae881d09624e3c6ff481d9f463522271cdd31a7e1ca470344dda1be36ca063c643091a020464280c70f161e2485f912b08d611b426e84e309ae00b493f46d9805a0f941f782fd00061234024800f010234fc2d585a10b32169c041878920ae1b646618cc1233243d440e8cdb0cb245ea36cc48d00060124007808101061e24895905707ca0fbc17e8d3f23661b646cd867d261e20746d146d9810212348f786bd0db12126310846080af000c024800f010236546538ccf004e1204041878920ae015c68a806d1af21e5e327884880af36546678ca700061e6c03a817b00ae01ca3b5c2e122f5015e24080571bda19740c2d0df1a7d03be3cd80030092003c04083ef07ca074c8a18fcb1932020c3c5878921e244ac55e892705c20bf4036824501de36546ad8ca7199e34540fe92a30582029c3b785f914de061423640ef801e000c02480811f96020c3c487972256190c2368ca5197e324468380a701de06140c588e90ed53296007808123592af66e08d8f157a210c6ab49278006249c03a82990492003c02480811f961e6c64c80830f1244ac6528caf235a3232657d17b1a7d3296001800f009202047e5879b1932020c3c590f11b2a356c9548ca69933120424c8dc0991b32fc8d98d6096b7139489849278102003c03a8131136921963249199048220861778cc28f370f94001806b07de01c417e8049010234fc128879b1b3635b46618d9519321264934479b8102125c3cd8cd5199e46d4660479b818e1e243c6905710c617ec42592751bd917ee6bc91df1afd03c66668d13194a35d40638027014e0b9443240c7a3ce3232040cd3f04ae498c06387e70bf620bc001807104ae498c06385fb105e000c3f3806900da0fbc2d083e50b4e020413e8dc11a2a333c3cd80f11a920c0c6f685651be60ba46f2479b9b8213943cc8dec8103498c06387e704ae17ec417800300d201b46c78cc3010213946cd87998cba437a2fdc5fb1b2a09dc6a945fb84fa09bc6ad40c7818e314a078c67d24c6095c1f585a70fce19745ad928f010209f41378dc1199e34546ad8051022a18dc4178003194e005c0038027014e4504117835b06ba33ec258813d23e20b8407887990f361dbc41085fb195d02069318257124e342c6c78d95270e09dc3218d5308d618dc41788250006003c64c878f000e009c0409385035633b25adcb5b04fe09f46c54b5b96b63652748c6d91ad920be021882e9a930fbc1f291f12586436a605d35f1ada354c12e8c5e921b135c605482f8c6e0b4c11640c7905e34a403180c704ae34b40018faf121920be0638d3104c234b2063c257018e20bc86d8e911a914376263915c9f2b0f34751c129000520be063882f04ae) (ReplayFast.packedGroup 6 0x4cc8a1808926da315c4e688a51909127e04080251a5a021c001800f01e2012469f805700ea328401380830f12415c24f84dd80d235c48cc888d1b8d127e00783ef07ca332409986771b8e243c1819226830b02040128d2d010e000c00780f1224e012400b805700ea0fbc1f28c7900de01ac17e8133005a020c3c584e3030a32546458c85047a32720c2c1d3030a342466084b9014e22a44d4929913c5061626e8185093e32da271c003001e020469f828f24361f1226eccc7093f12e44e5418586e612e44f140f18092005c6de8c7900de01ac0784087805a014401280811a7e075c2fd8185010e131c86e812b01be043415982d301061e248958c4f1919021e0c285fb00a2119c696802500ae020469f849f09c6137415f80830f1244ac64680871072243c8d98ddc810f014404080830f1642fc0eb808709c30acc93880de89bb34fc27180b90102074c0349159021a1374028808101061e24895878b217e3774795864724de18b4898846d094a138493e44e3850a20ba24fc05107de0f940e982ff093e041c08680830f12415c271449f8c22119c15f91311072243c24f8d74857f048415f418580ae19440c2477d802e452a33bc6510cfa0fbc1f291252436194433e912300051846323864f1afd17ee69f8057111a0144040800f01061e2482b8d2d0c5e17ec97d84671d224db495245fb80a2003c041878920ae000c03484e39a82466469444db88c242e410a41878966061a012c0251a5911ae32384da810f1e2c3c490f1225611ac2fc8647042a3582012cd3f00ae021c01244dd9a820c8626a8676810f195c8d140258642021c69f8057010222340038d71090200946bf86110c8e330426dc11516b50c860438d3f00ae0204190819f111a08cc01280070c22127c6648ccd1102335224fc04f04660454041878920ae44ac8cc89bf241a371a0cfc007000618bc0cf4321800e000c3178321033f131c8d186090d46033c0cf43218902124c6de419f898e142a0acc1b7149d03be3169250818f19548d14087800e43b402bc057093234ea038c2050086008a02bcd3b005a021c0778057010234fc1f783e503ae01c40638007009201ac17e8159098e094486e80df021a0acc1698083189e354c625832082b3364c24f8d74818f01c404380ef00ae34fc0ac80c71aea013c0cf40c787de0f9412880c705f9067e322819e893f333408a93671095067e0408d3f07de0f94128926705f905660388621010e03bc228805700ea02041f783e505fe05646b68d931b36013c0cf80430532439c4108aba833f34fc263808103aa075c86e802301be043410282b3189e354a0acc15926da067c0258321090f045404143218f121e3482b886323c617ea0cfccc1033e013c429415980ea038c1e6819f021a04ac31f8d75009e287a038c08701de114402b807118f201040ac810d1a5a045419083cd19690c861908071010204540cf863f0a563e5a190c07110010afe08a8ccc82b30204077845118f2015c02080430c4205640388087100201c41f783e5057e0c0c86442bf81c6477c0cfc5ab0b4216642d390f5018e3772043c0ef00ae0204016819f000e01040218487093e34b426d937b0c4205648ef91e11ac2340432082bf1bfe36cc12a82e11022205c40d87e90f1e1df41908087042e10dc0d490ee82b3001c0e9886110c642fc878878d08c6020c043804d035205643e98cde82b305649bb44db800e127c021804109e2114403a80811a7e137488e84b3026e037415984e30f161e3487888631086477c8f08ce50c82483c26d44e38106012c65d44dd83a6206c3c78083010e012c02681a90fa632da0acc159042d136e6b08d691aca19f436286352281127e0e9810d0242045c8ac8cc2890f067c0038487021a048408b90e4890f015c0cf8041005a02042438083010e013c88d448780ae067c0218041001a00b407780810f1a218c24384db009e127a26dc78d10c61e2c85f8451010234fc2fd8ce90cfa196c90791e11b02190431a8d850d8a186a243cd4f0c421914334419f80ae00b40cf84dd01de114463c808109b6121a26ecd3f03ae043409080d709c642e43cc44db89661e2c85f911c833f03bc2288c79005a015c04081d701be4574159810d033e210c3e4878d090f020c1f5c04f1a51067e8ae810d1a7e075c06f82d308a231e40408d4f009e19149b840ef80ae34fc243867d09b600b40408d3f03ae067c07783eb021a036486e80d70f460acc169881b09ba3caa1f5c0ef033e0fac3cd47a3896621223cdc0811a7e075c6de84c721ba04ac06f8cc905660b4c0258d5701061f0c42140ef833e020409080ef0f16380a077c1210172020469f85ab0b4216642d381d7217e43c488e84b301be0acc169884301de35620cfcd3f0cfa020400380410f461e6c25980d1033e42fc42447a38086010400380810566033c0cf90f1108634920cfc7a303aa074c3c5881f0106021408a81a91a66190c236853f079a067c65a81ab196d1e8e0eb81d300a2013c0258d7119920bec080479b808202e404081d301ba04343cd878b0106021c028804d03521f4c687479ba17e34fc0778cf3241e372c31a86a281df02040288643010644c43c4878d01dd136e0408d3f03ae363c02884db005a020c3c590bf21e2138c3cc80df008218846768463241e14946cf91951bc1))))) (q (q (q (ReplayFast.packedGroup 6 0x2dbc56c83111d5a2b645b78bbf2646331e11a83111e6d330e8888e831e9e044c7564cc188362d9a65fc11d1d0532de19783f4996b03940f64c25893e3092659c6030bfe1c52657c3f510160aac30d4c638826318a653cead194b32945c080e715012bae24f8aea994b03940748a9c994307dc82480670209327618d8313158132662868f78992b08d47e14c91846a32367138f371917018c1264c85854e104c012906d05a931e61e982f298eb039c2ef81ec98d70c645a84c67844a0b62631c2d718af0d3c1fa4c4f88260c4c5ad8b8f1897086c50f4b5b86362bea5a6c3b11ed12af627b93089563203c21e4a7f81ce07b2537c39d087903061ff9107018222241e8880f087d1376209821b09ba0daa527c5c12671287e15382d693c709bc951438b88fe0e2a0acc49702b1155e1318556847b013c11e49cb8c8a2ac20ddc04f037526fe01c92329377190c92d49b789223b0a4d4c49123f51f4618987d0934f03e499a49898bba4142176c5e105d925b62018b4c92d7009c7a6496988264292269c4a109a5249e13b91ac924700dc8c6490f80aa46823e2c4070f891e662f087988c27109c30944b1881612c2474c065190d22a601c926e914b0174952488d8c724d4243bc4972351219601b920e909709948f7484788623e6241cc721200d08c631b82309043104498e481d85224a9a3f4c42d208240e43f447fd88624d023f4c5e10f3207ac381817b0abd1f162df934e8f8716fc8f6934e8f4717942f9479b8b7e10f483d934e8f3310b43ab4677881617043d5887f03ba408483146478b72055c20581dc8c5310540b586f306cd184e2ec92f28b1f17642108705265e163a308c3fb063210e22fdc5bb267117e62f09041207207ac1bb8756893f16fc24f458f87620f22279c3d705ad0016053802f000913962ed817f03d5138e881875689c312942db858e89bb0fa41ec821b05ad136e17f8303015a262226bc3ff25c112c62e081de889f1a74227449f817e077a118c04305a608c21c5c02d0c42190c1c580850f161e2485f912b08c6159c86b438b8c8600b4310857b0ae244d4231438987160f3c1c44485809e478a237d0bf21e247921f5c0390c5a118a1e6c061028a06fc0d1407183aa075c03842bf8c6a464a0cfc3350d5106368998240830b0eec14a40f180be3a8a06fc62d01bd00960c2802500ca3b044b4408781a61a7a024c17d1a0900960128c53031a3b04024808701e234cc69b819f09ae3e5465d419f83aa075c4b5896d004503c6248847f1b79021e024818d01020fbc1f281d300c6017c17e808701e236f466481190922067a078c05f197602040c68049010e0f9403183ef00be0bf47608d3f03ae074c23f8923033e0234007811901ae036407882b309663cac31080de833f248c0468187934e2722043c3e500c60fbc02f82fd03a6363c6c98cc3090a135c4918b751526023407289ec80933b040c680491a7e0fbc1f28187010e000c031805f05fa0afc0cf8d2c857f017c65d419f80c62c34694924305ca02344e4418d809234ea078c1d705a6035a06fc03909b5015e327805d20ae4532024cd3f0c5e4bec69f862f224234fc317802501020fbc1f282ff01e2037c0c2805f26da012402b818d001e0fbc1ee89b7135e0a4416a4057801e0f741f282b30ce6023414984f28093037c003818503ae0124159818d01ad012669f80df000e0204012862f01e201240c2818700be015c0c6c08d0ce5015e040818d1a7e075c06b82d300ad06362d585a10b32169c6bf8ddd1b8e496487a4057a6da0fbc1f282ff00ae06340af87c120ae46644df8119198106367958119197d061e09790dc830b0094629415f807218b410a40df8102009469f862f01e2000c0af803b033e037a0afcd3f0c5e057a078c3ef07ca0bfc62f8d8f1ada184407880030076057e8dc866a81e3363c02e8d9b03a6017c0308cc310ca342c27282ef0faa29fc55f8823011e11bc0bf8a2a81bf319c6358c7518b611ec440405783a6041c4e6890f107213946de4025804a015c4974087821a437400740579a7e031c02b40259a7e015c3178b171a7e015c01280f1005a021c696808101be000c007804901061e2482b84dd0b42021c2cc85ab0b4e34fc02b802501e2037c6508d2d005a003c04080030092020c3c590f1031a35643c490570c5e19dc6e3886521f635c206fc0811a7e075c26390dd0256037c0868cc905a6012c0af8d5681e3021c0788d3282bf00ac041878b217e075c2708c4e81e303c4012808108a231e415f815f079a04341f5845118f2075c0ea8023040a061401680830f1642fc93385f908c212cc06f82b3189e34920afc451004a31e40af804f009633020afc3e508a2009463c83ef05fa34b40eb81d5057e008c102861301e2015c32a80810d76057a0c2c1d71a9e06140c38c4e857f03c402b8d3f08a2009463c8d2d01020fbc1f281d7009201ac15f82fd093e4db40af82d301be12cc01680830f161e2485f905708be118425885250bf246541208d88896300b423085f90c5209046c0449f8caa45ea0afc2bf02be075c6b0802b189e020c159878b01be42fc938415f83ae057c15980df096606142589198830b353c015937d24dd057e0af8c4f1a9d03c60438d2d004a34fc02b807501020fbc1f28003001e005c0789127093e31e4035818505fa) (ReplayFast.packedGroup 6 0x462c6e991bd076e1ef43e9822500760b623dece270f7a01dc51647d3a3160edc086922d22061f4a873d1bd21cd0d3e7298fc304ba3e9a167c413069e0b3a8ded18b088a374c7ad518b8da2462a8ddc2ed0e0e2f828dcc2a70cae46e466650ef8826089487751b9882621d490d822705ad462e5f08afb1ba60e847a55051817e076a6e9c311171d329e6e9918b194e10bc2198d61951e2efc3838d6105d90e7e03b817d073e3c1c8288e28a3471ea482091a2a36b102c24f4ca79ba6329c60051b381d22fca8d4c40b20cd329e8c5843126420edc1da906d235e0c448d49323194d46a68c5843126420edc8d783b520da46a43de51afa35a2d9a8d4d321076e0ed48c5843120da11141f1810d1dba017c8d48cc7235b2a043c98a2ca3532d9c544831101ca3b3a8c5cdd3231630028d1cc7517e539c673882711c7d46867138c551c5e41a4138834f1c453b76209917b1db92f6e3828bdaa33711fc72b4dcb8816372a76ed389013139ee76e8ff9022a39ea836ca77142e1e4c56a4dcf8816373a6e0c8890e810b3e16783f48fa71f4c1da83b723362e3c8a6906d00be3ab46e080e5198e2a228cdc06100ce46823e9c413076a0edc08687d32346466c16a82d922262e3c8a6918d1d5a486c8948dc0a33704348b7917b23362b045b38a2d150201dc0be8e1ea3470edc1da87d3021a089404c8b8f20db1ef48a68a1715aa41b453b47d3821a1f4c0ce8099003204048d0cb8f23371ef48a68dc11d591ef666383110f7a28f28cbc1f700ce41228c9c87d2072184a8c6cf371d5a0bbc7aa518b8826461e3af844aa2f700ec04c4c65a2ea319413d8c70a2eb31846c6827f1b2d457637b8364a2b7444c8b782daa29b0c4457d514b8e0e0bb28a1c3e905a944e63598f88a26b08cc1278c8d0cae09fc7a84ca18076026a0d1d103245a0184004800b1942068a899c077073e38a288ec05f223a0262898c6530e21449e20590670f664c0a891c05f013a44760048100a237176c21686130316461a88ad11504e6099c79151159c4a096c7114269a22a09a41338e2ea22b3cfc13f8e24a22310ac959510d8d6630da650c5e71941440e0f9805f23e9414620980610132089482850fb8e0e3e4233bc40b0ced43d61d18a4aa1e71fdc1c450ef80760b52873c413089543962188448a1c7018c8a850df954e2f8c38382ed01ce30e286ec3b11e95374e21b8dd2a1b71f4c91650d782fa0e1a85cc5e1221912ee2de84bb0e7d374e6de8d0f16b6313c62482a720ea1a141ff8dd2a14b106c1cd843ca0db05f47825051807a0d8a810c3fd087d407e1f4836aa00f0ffc39e4ffd8ec63da27e6ca7b196a2c227e5c70716cd245e48b8c6b1f2d2ce624f933916713ebe2ee8b40922f3e5c48b8d0f16b6313c15386850d3a0ff483a8c2b0172127c2df87af105a3e8e55e8c3697af077c2c385bb0eae1c1c5eb4f978ece3d6a1e9c3d30ea936166c281de970317745c04f9595de1c1c7a6c5dd0ead3c860ca81ca9e3b05ac1b44ed184360b6248bc91707fa2f8c210839d0e0e10f440390390eae177461c4ec389ee30da0f3c0e503cd3b0669f85fa9d4710548704e919a7e127a453d1ab093d05e645381789cab02f47414e0796a217ec61f4e039872201c8208c749be70ff424f49178e6e245c1dc876316b63d6a6f6c5dd203d375e56a92eb15dd370656080e514ed368e02f8067039136162c387569aff107c63a4d419562225a53fcda3163529be63a8b40922f375c6bf8a7f1bae35fc18c8b1b08420ffc5378dc11bae35046bf83190962044408d8916999f164c2d184d0922f2c6c48a89170e6e1d8c1ce8ed1199e39546c280951a1135fe21083ff087e20243d58807207236249758d7e9bcb1eac18c858c94df1eac4048a6e94ff0c6453f4d8582d60cb46c24de1841a0da26ebcdc1054e0ffc6eb87371b79366e2108d9a9bbb41348718b329b9f17046e74dd796b6313c83a86851ba7170405c8dcf8e7e426c2584dcb90fe1eac2e084b10e7e02e46e3c685249119de43f87ab0826170433b84b10e7e0fa47904dc18e6e343c6dec7651eb5079e82087df03ce1fea6d9c9891539368e9718a7a996b178465a4d9b90fa22246cac5f91561364e0c992069af3017c04e4d418e6e1d8c6a08f688b1b202421f454f9af211a42c6854e9b1f293c53d4d8b949e2c226c4ca4f163536160c792bc9aff293c5a04d7989f611a42744d7586461fea1e9c3d305d60e126b8c87f0e7d35b60ea832d20d135a62e0840b1ab607721c6c2f107a60e32684c0ff1a1135967e68f1d06e63ff26b0c0e717e5356e84d90629ab31f743d74d57893e2f226a9d049015a328266fca8917a2177c5448cdf03d929fe66d83ff16362d0453d839d0bbe10f48218a7e9a9f0ec41ce8a3c9a830ebc1ce8ad49a7f41ec21f4a7f94f629fc5a04d1d875e0ec450b4d19883a107c5404d15833607da689c3b11459343e1898b8e855f0fa41ed83ef055d342e1f483db06c9342607e80229a0f05840114d0196360e6c5114991931e264430d4ce599ca1eda0f3c2f106f2079a679c4090b82293c84d873e99db2024672c7ab149d333617f8ccd06050abe40582af07e9337e5e880e71511336e20f841b1511335618983191611330620e8cc0999f0ffc58d8b47083641f426b4a7f883e29fa666c06922a1030618c80c09993)) (q (ReplayFast.packedGroup 6 0x4341db83b5024611141aa8075191a068c5f08afb046a46b21aacafb237e1ef2091c1e7076e048c20a8081107a0d5422584311c0d048e04081e71a02048c2068dbc824702040f38d011b7a0dec04081e71a020edc1da81231d0629fc05e87de94ff10c408681a31c4d048e0408123017a29fa1bdc08103ce34041bd8dbc8fbb1f745354a2da2f600ec00880d68fbf288c03b8ab68fb328f403b8ad486f702e41bd8431230d0dee04081e71a02048c3ec837b1a3228b43ef437b96de2c946018bbf151e10ac150840906f51f660f3891707723272091c08103ce34041db83b5235e2bec3ec8077024632445444d0189ba0ed411d4a7f94fe2c2266ac6c5214e1bda627c5210b5930966808b2492f30fec21f497792ee25e40114bd79ece1ff4389437b81ca32d417687b70f761ddc827837b05e128b668c83fb087e201c8208a2d189e36ca516ca81145a42e45b34a7f885629fa11dccd504762dba3efcb2516a60ffc3bc90431f991f7603b8afc8f3b0a5c14e806321b1048e072842b189e2bec3ce807702451f6651e8a090e0e039417642f7885a31d2166d2ab024508ee189830d1649079e11d841503ce02045c78cc91b1e101c05e82a1059a1f7417b44e5912a40ec272479fa0721e6211dc1e701021f6468e823b19aa1e7c0408b5305420b343ef90e718711f662e0823b0f3e40ac11d879f0102335420e83fd0ef23094403479f810233541fe8b911b161eac4048779884210fa11dc081066a08ec6018b6f164a102c05e8ec1149d08ee0f38081081a2e3c664823b16a6347420382a105ee0b3419187d917c508ee5c7840d03ce1e7c6c74239847608e43bc4b4d80ce06723ecc4230ff50b3620387a90fb2076416682c885ef101c1b28367041a054417b47dd864610ac3fd43d3884640e43f983d30ff51e7e15080bd080e02046648a4f0f521ebc3ee82c9041a2f841b284231ae90bde6ac81d8859b05446f041e785ee1bcc0f38081066a1e7c5a68ed120d22f5c05e840714962fe4166839ea0d31e7c0748bf317af107405e8d4f17ad3b4605e84070de60cd448b8bf90bf63b068d982cc969b02043cf8b25168e245c1fe8cd5083a288c21f907b073d1e7e5b78b09170e0ff466a84211d811abe832843e85ef079c88f86d3010244cc7689069017a101c19a82cd149e29ac601876316990b3621582a1061a1ea43d787df0ff61e7c3ee82f705e2080c09182cd05921ac4357804f04ba189c01582170f82415c121832b0ed941a604086d303ce3b4489980e920d144ce5928b5316120ff466a841d087e449e8329062a23f020448b8c03164a293c3d487df164a2dbc18682a122072fcc873c42b01d24cc27e5cfcb0ead43860ab9126a0d3329461c4fbd8cbe1c42612d0391bda2d020f3c40d21ca079c61286f30102381e2158aa5189e1ea47034c259b1e1bcc5c385fb0f524104540842d1849363e0408b5083cf103487281e69ab7110c44a4cc9861a2d42652cd5b149d079e7de86d3010210ac6648ca514fe41a46c7840905420c340f3887d260d41a68a58aa69ab335641644a7f9f9a40ec44a8a7e9f7b1b4c0408ed09f4710c451b4edd84ea3ef26e0c7b31b813b465c88d5b1b15363e6ad8d8e9a3b02f45a94d13817a29ea687c5a50b2e14d2664cbe31b122a24653c7a90856313e8208cb484d309a47148f3904d63d82612cca51665137626e830d06222ada26ecac1062e2c221aaca2d0af62e1a0edcded186d02066538081198e329c66484dd0d0a076c20982a704360b5405c8d1d189e42141aa8c250f5e20b461585bf1f4533266538081198e34746538d0f07fa313c84283551a25331e3b3883c89bb04340ed8c4f194e421410d841309ba33247684c4f994e1cc46638c4f0d0a00943a1869d0de602041aa8c011a9e3da41a9906908324382663cca7189e1a740408c011a1e3b725ebc3fd087a201c40490390f562f5a627cca70826076c10d8a1f198e313a870c3fd184a407e83d843c989f34746278edd994e1bcc1aa83fd1a2730943d58809079210fc20e8d129a3b02046004cc980824592663c44f01021d9a631c42523450e7e2dd839e984b0ff463185bb18492d6e5ad8c0083b70d540ed8081078932765b791b3199120d62ee883498c70ff461281dd093e055c52a46eb8b760ff41cfc15703b908966f68bf283b7043411281db06aa0e7c04086eb1a3a2d6c7a546eb95b2292c8998bbe873f0a9c76e805f00c60bf21aac081122e30020edc22507c210cc0ed83551a3a3d2c18d906c86ab02040868ad914962efc1cf8a8e83b7089421983e10102329c20989170c522b645df8bf9151e16ec1aa908506ce2fb40a880bf03b64bc43d44355977e1bac1d087071e963d9c38886530cc23d841328f38859f0fa41aa82d6844b02041128f4b059e245c68e42cf844a2b645b78bbf226a331a112cc9d15b20c445b740818826329c04083b508920ed420983e107c64384051408195f6329c8c58225085e0a9c3e986930d321a14398808120d20b3c1978c6310ea447c8944c63994e462c112842f054e1f4c34280810e6232141db810d05fe45ac8dc806922f6440c8d047d38e62104c63182d70b320d743a9422595f6462c1db91bf1ba6462c8738d2d237a0edc653873108261ef411287d30e860b3c01e901f21dd46fe6e98233191a440e03b8a68844b) (ReplayFast.packedGroup 6 0x161c7e547d98fb201dc4c447d989ba08ec21587e105420b2440484070fb11f8626e823b054210ac16487e12205293e1ce8b948fb30ea421c42c9817a0b2226ec4dd16a11ec62e586fc89bb01dc05e87b115922b0426e82a108560b243f08aee8f630be45c787bd017a01dc3ec83bb176a0a8420387b08fb3104487247bd8856109c5b347b194d22f840aa83250f610b2620387ab0fb60b243bb42f98f7a0be486f42c983b20ce416442f985f21ef453d8b1b00ee2c4c21290910f6e29ba17cc7bd149e408417c47bd8f7a2f5c3ec8b5297af1ef403b840b17ae2e64589831918c532ae1d48b2497af102c7ca8b4b884242444048a6b875210f242ec85d1955288e2058fae8f7b1ef403b8431144634745db840317c60c941cb8707084e2d2c1dd8a6b02aa07643d490390fe60f4c3fd8755070a2e4414f86ab259d2d2e5f184270e0e2edc1cb8bd7176e0c942018b5314d62d2c0aa81d90f521eb43fd87ef262d2d2e5db8a6b072a3d2a597c427068a0ad43fd47b18f6207624c4c989174d2ade020917894472adc03b8b1316360e5c51187fd169615bc597415b884e1c348b4861282a7054c0ad877a956f01dc6e98ab699230eb41cb8a3c956f2e546488ba6944701dc58d8b131446100c7018155064a1b843c347bd8f7a2ada577d0e715dd426631b9098a1eb0a9c34782d721bb010c86dc633045d426601f822ea11f41fc542506d896246ac1aa43d1854e3b0444787b71bb90be603b8b13150a293c21687a9208231d45d342f585f20f4417a50698f66222485b5061a0fe425495950438c660b62810c7b3111241fa7d7c7ab10fe419c1a090629c07170470147bd95fa01dc56486e10f793e5e20185bb02ba07727cacdd316493b464048ec3883610f2760c40b0b821eac43f908e9bbb10b46ee4e55864a223c44887ed0fee0d240d683869c0725b45278a229ba71b846524dc18bfe1be26c7c40b0b8242626c4c5c1110a4b8a6bad15f05a9353e0a58332996f1eac0ee4bf38c621be23c3c78706910266005801301312bce2e0840b1b8212c2516c2db05ae17ee021924c824745346e98ac081c316742654081808a038203bc12300ee020489b83b506f63a0c05e8b5080ef01dc091c08118d63e5a03bc077021a020489b83b506f628b203bc12300ee2fcc219841501024d041db93270e262bcc2fd8f6717b71c1c5ed45fb8bf62d42579c6f302d632dc59945fb97c2109c6a7888f0f5617ec1d08af29a9f0e847ca4d19822e389a689c79f100d28b651690f91c4d2a769718a9c99db106c38385dd20c12fce5f98aa499cb0bf41818cdba6aa450265bc82f06d1327618182ff00d24562646cec318553096008800701b52fce61b80e7237517e621385f90f512ce62f0842d03d52cce20a86f30b961d4a3eec42d0bf10d562168b3280ef020403b8b5306aa1f6666d8c0286ab01dc3ec8081076e0ed476887dd06aa389a525c16d219d01de59c80770ec63d6c18c8bf319222efa03bcc2516721f641da83b70102043465b8c8d00ee292a646cc9d21b1309659c87d9076a3b0259cc08116822c6c975888f10fe1eac64685c108164ab483384b116721b4c39f8b4702a202e434289178b9213442d1853a8fb31f6489b8c03122e29ac0408b53063243723ecd13719ca020461291370fb21f7e6a790208fb344dc09187d9086602040868f4b06322efc5f984270bba02f45278ca51d0a1ea436987df2072035c8bc8d190eb13096612906899cb44dc48b8bbf226e020448b8b2517e632465278c910f511f663ec8ce51806245c5358aa701022d4c18c83fb083e0ec4701843899cb1f64553808117c644dc1db83b514d62bf4768904299b70c646de4a4b9a26389a504c5830af6304a3ecc7d919ca0e3c0408a0916362efc66d8d8894131f6450480811495336e66d907b0c21292e6c78dbd14960c643c98a8e98c733b43bc4a09922e318c54747d999ca0ed41db80811b1e3ebc50487d91c4e0434689ca2d1ca928261db83b5024641b40408faf1b1e10bc0868d751412344c03b8e83145a389a6bac4091aea452a821c10d02fa01dc78290db1c4d353e6a790f498c72efc0408c6316493ff631886f70c1619b2672d133226e33945448a8f14120e6c7fe50219a9e2efa672d133226e02046728b1b1b122efc21087ab063220248104ce5a086453c7a58a4b19ca42e28a7c4250bf2452e3d48a4ea08710945928c2514460ffc21e9043217144de0919135881a453a899c081226628dc0918081085e44ce48b8b25177e2a3c631cc63149d447e3458c2aa1f329a403b8afaa1b328f49758a5c98d731ac6005069964a2c6c5a083ff207f10842ee843d205a4ba2525ca4b0632288a7e6c6ab01c60c027d7d06d062e363a768cb53062e2bf2760c317196d381e31a86a09bc3082410382fe9b67413421685e1207d363e5118a7b0f262c6a6c5c735226d35d681c8d750d5641326bac425208240e4599837d01c61fec14f83029ab3094c03682fc9a331aac9a34d01884a31d21bec4270bc21e641be81ea996f375c64ecd5b149d32462ee92ec991b02045a98b1b20c621f481c8faf25d129fe3998cb68fbf010402183688f7b329457e437b95f60c5c5a842538606094c17e4355821a28b468e8e8283cf172487c41a3800e0412091c1230ece02040f38d011eb5048e04081e71a02))) (q (q (ReplayFast.packedGroup 6 0x1dc25f80210c2e1a6c6b0820d150a2e541fe858b8d923b0a106c42107f210f440388090f5640e4820849f041a31d454e8cde841b105c1538a970d3a421450f82db0da6083405c858a8c2f12fc01080771b7a1a54216869b0c2e2edc5cc8b95081610f4364d02d25c5185e03b869b0d2a10b436483f9087a201c404904120721eac3cc87070c2d1b266018d89177d1a6e34d8a4f17311a6e1d48397177d1a565428a8f0fc22a9c2018421087a419484746179512185c08883548d0710843ba461789622f8a123c50f1ef1008625f82250476008420b876517c210cc03b82470c2e0f02123c225097e08ec01084170eca2f842198077048e185e87d852fa6821c4a123c7d91ed108c6219860f0c2a1adc6f040218476089415382310d1e10cc0e984bf0ece1a0c398869d0d260fd4123807700420a9c16a821d040a10cc0e9810d1a122f842868c8d0c2e052c7f58ea10a5e046c6b2828d1cd51a0e11d8225054e08c434784330fe601dc11d8225097e1d9c153823105aa087410287f10866074c68486170a5e20dc856452f843e081408682830d0614346468feb1d42046c735423183a60894219823b054e1a5439883f5097e01dc3b3844f0e961a4c34c8231048e074c219873107ea04348af850d191a1b240208f2b1dfe1d3480c852f0b9620b234ac4bf044a10cc11d82a70f62287c3f98a1f00ee1fc40e984330ec6263c15386d717c21a6c06a86951a12185c341861b215a196487d47b18476089425f876308660a9c3d890d105fa0a0c84f907117c21c1c73d47b18476087403b8225097e04340e98433131e1fc415387b11a1242b430b8837a0e212fc3b190fb17c1091e868824705f920b61a18bac8fe7434417e867d048f091c35b47f1927a258c4ca8951080610847608391250d1ec607f80fd0866074c153821f043a036401186170d051ebe7ad8ebf022a38da36bc43303a604348af850d191a002c10e8de9106e287a341c2a7048e0bec30d86950d05185e399833107e9008630b80210665184600c800b01b112fe112823b097e103c397842f00ee1d7c5da82a70806184436b87550f520be46ab4755a08240e46ee46d788062a2454b8427064a0e5c383849f0f5240e43f98755070a1aac11990ac8c23100c34e90850d1e287c36980b9041a162c17c8be08b17100c5448427064a0e5c38383470fd61fc481c84431b0912fe03b8bb500ee08ec1128ac1081e074c21782a70e620fd458d8323264e100c64884bf093e18446ab8a550e0e02e4213815512da0b542c3820d0eae42bc1a244bf80ee08ec1128ac1081e074c21782a70e620fd458d83230f5a1fbc3d7882d0f5240e420793271922100c36b8c8d25d6308452e80bf02aa12fc1a28685041a287a25fc427184216fc38384bf0b161d5a36bc7ad0fde1ebc4168c9108062f2451e80bf02aa0d141068a1f0d0a1b5a364c6c925223394005915e8e97287c3a590c1043e1b243d84b1b881e074c21782a70e620fd4191869d210a1a3c50f86d3017208345da840f264e100c58d87eb0fe240e422181d902aa436258dc403085e42cc1a34b098bb217746194ac180ee2b045db840f1b1e40e45d392eb17292b0620793271582100c6248b1b14d12b0620793270f5240e458485dd25d22b02584cb25187129ee3af90808f7b0fe455e4225971e089407291ba844b2a94584823b172201dc11287bd16ba2e541898a7a8f7b1ef41fc8bd116ce0e443838ec3100e40e45c0930497a30fe4189843f100e40e46f683f907522f44401c32507a5089620b87bd00ee2dbc5cc8bbf08060c941cb83d30f521fac24f8bed0d3a42143698347041a0b5c14f880304492e465848077195633245c88b5c99932c24655831300ee33245ca8a7b873a29ea664cb090f7a3324655ccab16dd380e1898f5a9ba70c4c1fe8e9097232e4468ec3fd1695332618983fd087e202440390391bda21fc83f8c38995701dc5cc8c03080641fc635887d110e2fe481c84432222127c8338bfd17da054428c90ce98d73e5c84d87f89447102c5114ab1874e407c4b64a23911e225c5118ab098c70814103829697af1af47fa47d98fb22ed2584cafb00ee2c245da44eb894a13dc2754b098476103c5978b0919222f5c08686bd191a14345a98f7497af1ef411d90850da6100c5c78be114d230dc3838e551bd91e1e0ae878696a744345c74b4182e6055c7724b098ebe2c22597c431206506060c0815a964b17049648a5c963705548334b0984762bbe218840f08950f4e38383d295832f8c51e85c125912af62108a6a90bb201c81c92b285f31c1c17c423b96a208ec3b3885c94f733b45d34a6f8a1a3a224c4c3db1939217611d8c6b1eb51f861d48a8e8fb330041d38a6885f3109c1cb83250bc21e6417693191122038c14f87f725ae0bf211dcafb05f208ec03b8bb508224c9c05e84070fb229a40aa83ad03b21ea43d687ef17c20c9459747d9885e02f4208844908221cc408683bb1d062174771815514d11b5e5e48bd10b7e2af2308c49f03b2055452a423b96a208ec6648b8e847701dc5da823b171d137636b86e30bf90b2632a861a84770a8411d842b05921edc65a8aa4847701dc26e823b0c222c4c5848b25080610745a087d9195610e23ecc807207210746f6461189ba1f645b7807716ba0ea42108611100e202481c87ab2672) (ReplayFast.packedGroup 6 0x44cc32f85590e3144ce895825720ae466412082e10e261cd429f846d2265193612b90e720ae4664895828d0c9a36e46da90fb1b4e1c34434464d84ae439c82b864d1a9544de1418d2a84470a0c228803f0e6a1ccc2cb85a5040a186c31c82231b06219467581bf028a487288fd10308f2447a899d30f1b91447e1418d3500ba34aa881c28d21bd43ee39a9146a1cf0a3414890e71b2e36363968d8ca1cf0a441418257051a217c69e8851a1ce1cd442891df228e36d2428c4510e6a16a439983f30b3e165c10288510d96186c32d91df0e463802428c6370c72214432287291b05214642890f98e5237e2873d1e121cb190c3228d72a1bf1cb43908db8a1b3370c2408c70a0bb193c12c890f20ba057a781c4111e05435e1618214a19b018c01f8283013942e6501868b13e90636322818ca167107c2ea87708ea320243d5887f0ea2418a857c39d1d85426e2f2843103ed397e016862508c517ee1ae85fa8f9b11f424b8e5e863b1f3418e509191d623b41c888e6804f009c13191dc980f00ac6035027809e098c04148698c9e4512346c4bd006621a43464f399e4e3ce412e8e289a7f34fc813508f884217649978778a0cf0e641cd8a18927b24f45da50518b8614ca819cb490d16309a810c5e320a540667e58feb93e213fc4fa4fcb8a061404604457394ca29a42b98a5089c7174c2714fc38b9214ca7cacf9515cd3ebe06982d89f2b286403c89b486f710c41bd4f038eba1d3277fc5c3208d3be69a6869f0e6a476a772d1ab03d5060619281809d430edc9904e9f8bd21d9a748c65508e51a5e34b86ef0ea529ae1fc8a6a9d1317a473ec767089d39ee20181dc83df10b40f7424f849e09342ff92929cd708a411580070bfe454272ac5bf20a10e2e028838a935309944d44b098ba62c226f6c42b1bd91e8e2e187a29c17100c9a44de187de009434283dd05b502ae02e80aa8e2f00e438b44db9bc2136a2d7c4270b5d37a6213931898f30ff463c4ddd88121cf26ebc40703bd36f620c83f49b1f1eac6644d5b9ab6409a6b8c3ff1ae131e680f81de82c3058463c4d85a136441a6b2c43507e9267e008800701ad198e331861a823317543d487ab2082213c0f681190bd515de4cf857698af482c2ad4bd197a2315c70781211d6535867b98f4f04fa38b26abc5ff2199346620a875289c7138c2f54d158ba64c12683c3e107ae0d92672c5d308421dc265fc205197d31966329174933715f44cd4c918a3a32424cdc5811335337e7138f5104d63cda376c32f0dd91e6e203879a8aef15dc4cd4c6598ca09e413e8dae8fcb0b9c3f24cc987fa077a65fc20905ad1de61ff8778933f15fc2b9899e996b1a1401246bfa3c21afc4244c798a4231e2657c2c305823a7a3f2c6490fc932ae21086ae859f104c16747c3880e0c543e14ba791c20c644764b91974e2e42619c20518651e162ea878503d10886110804697cf15f45f340d181a2008a648c32d2421323631b84a698f30cb49224c5797a2045408c8e2c8ddb1bb48a44c39882632ba619c2070529047601e8d07013d045e01e836a821f047408b810f1d11298e2c08a62984307140e19228821f043c71641178226045c7054be380ca00fc04e411d9d6639f408e8e0e97a33ab468c8f4e976f107c8224a638ad615d45314bad807e35e21abc35718ad283e507839d1421284e2c0857d14252e9e5d38e89023638b25d3c11f0242382a5c8cf4f197e389a5c0c60b08a92d6e1968161029d2d2e17482e51e8527be2ba857d13dd2c9630585ff0ded2c6e102820b16351abe1ff86af200d2c6e30c860722b92bf626b83ff20f92bae2ea841f15b317ac3da81ec81b702b401d80da949316045244ac988463e0a524c575149115de2bb89ee9583004c0038176954f1f1483d8978953b025c09b4a8f86120a8417948ab87263c0a30bc40b0f5621fc25888ab0172185a367c6e50d9d29763a083250fe61fd252ac5bf12d9293e3d4896c947b0c943f944d3890a44fc269469b8c721be200ec69b003a186a0d1c00903451df60048007020500763be801d0201265619983f4852f19ac14b433d867e0cf477c44eb8bba03a4275498f846a0e8463c8f8292c70934645806d038d101620292b083b710ec0ed880690af215c30947b18316056a3a5c19700be073a1e8c39308563c0a1bdc5e71a29008603b80211769048e207842f07a100861bd8021089e04343d840218042048c5ad8c010e963122091c37b00423d6c840812285f3100c17c41dba072076a4a8c42b196924f657d820f16a10dee010837b1eb5229e1078f24906f0bbc7e1402184ae008239fc3ff0e7d10162028802905b14840a783ed0b591b2e32f86ca8fb742e43dc87f70fb51fce15084010eed1f6e3838741864a0e5486b44eb8d6613aa272c4050e810cee21684e525650b2e3ed877706760b2a3f8d0b50cfa459a3f0cc49223e2d42227c417089d1f6614082d48477087411d47b18a1a32347bc4787914e31d23bac41707e91d2e848880907520f2236bc6370d3d1b3e20187871f2d1a6e00d801502011a5600c80130209185e34282d88477035416a42259d822022106c6cf0a420cca010c2250042083403b8ac9080608ec15384bf15d61ea481c8dd6897f105c34e8a2d210908360108afd00ee2b24201820d16962b62106c23b14f60892010c2250476)) (q (ReplayFast.packedGroup 6 0x1b5c89e84b31ae6212438cc815204d02063108223105e328c019801710c2218c85f878d08c625ac0418525035201346888157010233d226ac01704461cd4399820508a20b2426a8deb105e18dc65483610c36365c0198d7b0c7a196c6f782e70d9631c401f806517c61c7c11746cb84c6046c0279265204d135626a91911a5e192e1328d2a89ab005c1118ae687e7016c6df82c91bb2026402d8dbf0592376422887350b520fcc2cf8597040a18e436590e70c9502663938de280b71c6439a84d522a6135456f84b70972016c08e86d71bd602644784adf80b61ca608e872891e31cd41f883e70d6e1af432e82fc81330264111887911e2010c5708d6f04fa2b7c62e4ae180860264111826b04ca318456fc05f02520272478cc9b04ca325a42dc03f0252457a26ac4d500b6047436b8df7096e1ca600b8c0889ab135400b8c0c813302640a88d0f002e088c2958ae08daf1cd439886d68c872b7457284f515bd02661118099251a16942cb85330c861c6602d8d388cc300cc38c46438132016c08e87350e62190c25b86610c661a7c319801704461cd439982051b3223c430d86570ca235f44408df68cc312e425b8223251a19843948223251a20bc6d890f91bd51ca664f8cb10e5232a2330c223251a005c3988abb06b618dc0ba8df88c87088c02d811d002e2b7204cc05b19f2026408e801704462b7204cc223096e12e467f882f1911016e2a685a50b2e14cc662805b002e088c1c5864315c214a42958c7b0132340a321c6631989016e246805b002e165c39885a50a9a14cc6f88c170e5614a438e8b9d1b5e37d41ad866080b7016c39987270e42153463d8e0504d6216c6c1405b8a9a123469e85a50b2e14cc01f801704460fc41f386430c421c9c66e805b1a3e198c6688c551b05337600b881f217e248c68180990e5a36da04cc22315760d6c04c86370d364b0266bc5411b0d3346031922d025a094c64543cd8a7e0f32662c48d1a79321e0288029036a021262ac2651b412ba6399885a8cc333f443288132256346c3308d7b10d214fc389417595d22b843738ac4813300fc1ad81c5013205d22a6c6390a992f0e3468ca89577011493b454d84461ccc398928d0a99258e1738aba8d370fc41ef92ba8a9b343c37b4017802e1236111867282771cc43af411d844616a42cb84cb105e132200bcd3d1786005c69a848d18a9005e5e18d3508fe2f0c08e805f00c601841118017027619cc68b413b9a5634d41f383f105fa1cd4399859f0b4a081409d8cd1198a18cc30d86530ca2159466e854d19ad04ee69a83e707e20bf41f3859f03f61cd439985a5040a34f4319861b0ca619442b28d211a8504765e18223023a181430684950cde11f46e1411d8b520fc4111803f013a047486c8c87025a02da08ec223007e027c0d4809d17860fc41f383ed0b4a0814011813b21b2321c0968d23066a04740a781c304a6258c23e8d731946332c67a81ff00aa1a6a86ccbc3091e11f46df4d2384460fc41ef8229045e18dc16d4d0d85ce2b0a5e1c4951785320e228822307e216a41ef820511d2027c05b82db004605841144bc3859234f238fc1ff066a027c0d483f10b5204b40978cd1195202dc02a8023023a04ec67e869b8a560012164c2050c660b22111c22317860a04142820506c218e469e86639a46351a111c2231a69117e016921886c31cd439984510cc5088e1b0822317860a046868c8286c3119c5e182850446440c86c8bc3050a0a048818daf06c218e43958df086c32f0c1428281220636bc028873306c237c438f885b1be90d860168bc3050a0a046d782570e6a1ccc398869b0dee086c1b0852519fa06d4042878b217e397c22f8deb09661a9a881c2570715348e3948d229f7b114439a85a907e6167c2cb82050e42361c36586390e4e360a704c7331f7936ee310849923612f0e5e187330e6238246a387271b75439e39987311c11439633491d7204d437e6a98b909c130d7434d4dd5a53644926ddcbc3051e34f268dc7330e212f0e5e1822305352f0e111859f0b4a081431982c91b72194c68d855b1a1a36ec5e187051c1136ee3838e089a37081431982c91a3536e6319866a9b6b1c146d5d19f10d10b2639a873308a20b226c6c6550535348e6868dba8e3312f4230454d8706153438c4d1b9a1a37542408c829a1b0f7c1f38cb98e6211243b0423f8e6644c2111c223047e4b342cf85a50f4b157438947238abe3e8238cc2e716c9192e6f387231b5508fe881823e8447088c146847921be08fa111c2230c9608fa326c49108fe36fa325c47f1a6908fe1488d3c84470a44111864b047e370a325c2230522095c8739057050635ec6cb912b00ba22948d2886923320b84326853f233a37ba11fc29105060a341118d9708a2095c87390571b5e35ec39a83f10b520fcc2cf83e70b2e081487d82ff1bde1924173823f0c960dd43658df48c97165c2d286391be214cc2948b888447439c82b828d04ae1cd46c68223226e191442587a50e66167c2d28d0d1972017c3258d2310a234442ae805d0e32466432c8d1a90a3197c1b6464b8b3e169438183750c96157c11f8d1105ce471468d47a580b2493c3d28241233236d46dc82e1261d088e12b8283051a36344288861217e447c31e86450446439288fc257051a439c6c690570e66447c89b82430c9a) (q (ReplayFast.packedGroup 6 0x463243dc431091909b643d8ad104da09c412c8fc495a32b4412d8edc95c30b1c1608fe895bf10ac35980e910692b7684a910695a33eec12f8fdc958b108455ec3b118f12ab62078b2e94fb188401c827124a929ce0718db28c1b03ec30649cb8f56375a4e4c41d087d25f636192010da125c699e87c492d7101c16281de921b005c1f883df05ad23fe2da83fd216522367db8ff704b23f5a43cc1dd0f5621de404854c90e741949b0485d88420fe442e8abc90b71d9c010482f8e0e0e8411a8fc6903b1c148498798902f3e947cd82631c7920561ff90788f63172c29a479587fe42923bdd1151e71114622889708e530c943d847278bc6157238fc4250fb51c6621892948daf131c35146c3885e44b2228c47d08a11a6e31390d68d1b0b0457946758586057a331c4332681198624a8e588ca71d7c7bc460d88664122302c2c120b911463028451092a3db2302c60d0c0a19aa321c4992335187e6c287c48bef40e46f64563881a112a2a6c4210879141620587ab10fe12ec258449b8da605446b444898c42126438c91b084eb17fc30486a284d72b1c0ab8a0c835f018c8e6404d809a06ba121d057225647dc12141af805606bc1398084845312e428242138c4a1982057c129038602bc097919100c647348fe8561042621cc1088ae3182208a4138852b1dd508a62958ee28423084478485451edd084e03191cd089a050460a42118a86150478641418a5614a477740af825e122405791fd0386464409491190ac205047b687211edd05060a08f0d22023af20a0c5410e42243475a40af8282018c094803b025e072c90580af04223ddc3928f5e815f081c6c980af049a10cc12942118282072c905848900c6081c01d812f042229cc10980cb00460644568911b15c5084e32185c3243e17c2108c21121423d82108c67504f61c947ac41e58c4e09aa0a0c063040e00ec0e290d302d603241149217040e018c86980c90196029409481bf1f5605ac0e2827509122b145568a7315ba1f1487e81411e161cb478341418f52100c29281e500a605047a8872d1e950506109821103fa0ad43fd81410ef6206c1b04489825e4644241c4831ee612247b544838936120c7b644d58b8617c2246c0a3089210443af4275891a3d4413a8f4a891b09c41368f6088bf19f48b3869e87e72bec3338c1c86c300e423142c98b8e3c0a135c2c304da0852111c1270be50476205907d137902066e485411c01016e6c885411b49005e2468017044614f200bc081023a005c02d848d059209ac22f90bf10c2272c7de426b9b2e35ec0168625096e048438c8460823b1234164805b0102005c1f98deb005a188408e8d7d1b3205d613586450242439208ec3f3040a1ccc39a848d08a205d46fb865b0c3618e46fc805b005a020400b822310f204746cc8cd30242012c041878b04f342fc43b417587e612341648deb040a05d46be83610c721c9c6fc417587e612341648deb0c42016c00b804f10a6366208ec11d091a0b2402d82051b2e3664135863706c235ba08ec48d0592016c04084f1023a09f436b8dea80b70204278811d00b60fc41ef820502ea18cc1648c69103a0fcc6e282db096e13546e48c2310b609e226ac7350e6619444be861a87e70204278811d0dad05d60ba848c84f31364665417582ea09e404084f1023a153439386d71bf109e60ba8451010213c408e801704461cd41f8873307ce08146f5882f0c6e32a41b0861b1b2e12e46bd865b1bde0bfc1738b7282eb020425b808109e21ca2040c05b002e088c1f980810d0a05d413c84d51b8631c43128d2f11d22f0c2fb44d5844618cc1648c69103a21d434d85631b9109e60ba83f30102016c00b822309aa370c312863304f249e48738cf51b9a2194409866d0c7a194432986571b9237446b986790d8607fc3b6427980b6369c13c86530e4a374213cc05b1b4e18cc11187350e66081430d88ff00b609e46c844d582ea13541648d9721f637bc00b822307e20f9c8c88d7b05fe258a26ac2c91b2e098c8c88d7a82eb05d426a8735091a17dc8a38c768bef480c6a144d580b6005c26a85f721ce37342cb85a50a6614a460a45f780b6005c1118da704fe2b9a26ac17509aa439c87d87271bf90636135804f0319135622883f30e6a1ccc10284d50c7a186c31c866289ab199403a8c650102187c00b92370cca01d463280810c3e005c33488630f1a005c0168877102217dc0dd84d51a8d05d60ba8d2e89ab088c1028639251a13522fbc2231b6e20449468cf08ac700fc355801704460fc42cf83e7219a35e404e8d7319960c1c03082ef16ea27240fd80e714f905d61f980810d0a088c2468175007e01945f1812d0d36320c6ab822c82eb0fcc24680810c3e005c111868d0bee05d462685fb18f6158c85f886123be192c38d8ae918fd158e00b82230ac60004429853d18b905d600b861f0d1a1a14111827d23be218485f8e5f0a4a1c7c2fd8d47002e2194671801704461cc41ad81748e3f005c11183f107be0b6c4468cb110ca32241ad92c08bef19946328223091a14f435583f107ce0bfc2fb44d586c233aa246c05b1a69020602d84d51b8a088c0408c69191a0acc4178ca3006612346e18d91002e1b5c2598849102e1e5459a8ccb025a2eb2040c223105e328c019848d1b86364400b873504fa046c04091df1b92) (ReplayFast.packedGroup 6 0x306636f8936982f1bcc9234c0f93e2301e28184f913f12e8627e8b4296c342e44e14b59934213f452f4b3b8bd24a2c52b43038606196417e4b2d84a62ca6008800701b12ba6218932492b7256c0f54aa78506438a0fac011000e07d253ec5bf017e31e24f5c5b90f2125be7b387211ec1258e20e830b154d13b62eb84fb08d213b23dac41f07fa223c44a88970f5640ec40781df06aa044421f41f3886603ec0f941f58bca1a9c07b81f485ef0bdc3da8440924f10841d892b3205a1532478c3ff25b210fa43cc3fd017a37946eb4843854e0bf43478c1905a920ce1fe88788fe305443d591a88f4b1acc415476da08240923a7c5e51f3211440fb47358f5621fc835439fa03e0e7a1bbc37706e63f021bacf1906ea3c4a231c263233100ce01984628e6702b402084508e471bcc82344f3854e13cc856471b80aa4662243c04b090d1bee0358474800b46a400284b08dcf178c90446db8cfe02c4229445188a2412a1bdc45106f51ab62288c388d4f11446c9468b88a23422157c451055d136e22884da8cb311449c7419b88a2066a326c45121a5190622892f88c7b11448ab463b88a2442230dc4510c35008e22880228b3f43a430484528b2f04b46bc44cb892e11f4715446f828a06fc01e846e89934b342ae44a18b3e169470487a488bf165c39885a508bb14d435443ed97722c543458ba2806f0f9c6a6803707be32e21b0c62f0d41085e32b828b21c5016e0df86fa806f00dc02d8d3c806f016c00b8d2f07da00dc03a82990942085c39a86b70cb20d8210bc64b07e20f9c17f82168103013c603403788ba016c69783ed21f600dc1f883e705fe192c00b8c5d0532343463b4037806e0fb4697859f0b4a4b3404081c30e4502061f883e721f60bfc22f80651742005c6958c8f1a4e32f4040874e88bf01948f9445d892a34bc1f6845d1a6a34ac3838d2f07da192c6da445d9a9634ac3108d351a3637ec32c8d4287db2ba41b0c7211a9508fe00b8d54806f00dc69742179a56258c6a140df84e209646bd40999192233418488ca810316a42cf85970b4a0b949b5403780b634f401b80170e6a1cc40408f2b007218b413880991bbe18fc06f849523be29f443084b3217e43c43538361042e18d42928c171bc5037e00b8f2b04e200e415980af908643c4430849523bd026600b8f2b0e6a1cc404c8c6d0932037c15986a50fe2381c25982e11bc622a44099057090a02ba06fc499002e3cac01c87350e62037c42184b30f82117c34f905705c218d42428de3015f1c6c22e409981321cd41f387310d7a02bc303934b216a1a7c94d82b30966193406f4099802e0fc42d483df0b2e1cc411f4081806e005c1f885a907be165c3988491010202644b780af047f132c63e40af815e23c4228803b07da169409480ad1842026a057c05f11e102666a180af0c7e124431087350e6209c453e929d0966218442f90f102be0acc35386351a8e00e48788217217e0d840fe87310dce1b6c60786ad0ed9020602d803709221cd40408099047e44f463b423f802e316413880390c421cd4398863f23be29f443084b3217e43c41b0815f042e0acc35386350dca31ea04cc099015f005c69340998242016c0408927232234d2040c491002e0a640408d5104e22b9a040c49104ca2b9a01bc5970b52132402d8081006e02bc04c80af096e124460440af802e0fc41ef82d7015d00de02d80810b2e16a4264801707e20f7c16b823f006e1904322849508ba12dc59482c31ad62ba46a8445d9bce2ba46bb423f802e0fc41ef82d700b602be6ae8dd9058612dc59d40378b2e16a4264801707e20f7c16b849508a2189400b819f1e5612dc59482c5192600dc12b827d062e099462c89eb1aa2018c01d80af013d00de00b87310cd249544308037217e339c22e835f0a4a1aa20cfc62500720b0c9a94081802e1cc46ed8d5f1bd600e431682710922020411f91e110c242fc8788361042e14940cf423f8c8219147c38ae91af902062288deb002e1cd4399863b1bf2020431e86450c36081c6be4081802e357c316803923c2218485f90f106c21b9410b405ba512353400b873507e20f7c1f385970e62169402d8655047e49ac3b086730cd6417c2998307076a0a4c31782d71a5e020424b88328103005c62e8c59010231da11fc6551ba9020663982e705862c2a02dc73522a6353411f8d350ce60a4c39885970b3e0f7c1f88735002e318404083e705fe16942ad838f0ec21cec51583b50776016a040c01707e20f7c16b85a50b3e156c6ce8c77010231942458b2c945730d43598b8c80b7016c2348a2b05ce335a515ca2b16c206045ac4c65802e358c1618df698c318bc3af86a10d3e0b5426385f08dcf00e485f90f106c21b9c10b4ba1825e32823a7c1110e9d20ce39886a91a8e163660b88331741110627e84408233107c1fe85b503be1eac08c858c98ab114416d82d7015a43521f4c3e907b60d8a3a7c27105821d3a068c45101960342135c15504d530662288637271d01c622880710005020e0168c810105304e60c85671825313666f8c4d1c5e098c79f4c4d84fa099471243cb879610f25e1cded207a21b25cec31912f12dce1fe90ae94df02fc5374b4b88664b5259ac5e70c1915361fe854c95a3038c56848379d9e20dc7fa4af3885e42b2572cecd1f820bbc7f94ad19696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x254c2178207021206240c2882f11c10626103820511ca1c1c1d08fc704b23eb20c2c30911f90426080825f01be0f5c1058205069e0d92080c25d01be10bc21884190202232c46788d1119a0a841928401021223240c288b3072a1fec3f586c0830b0eec3bd4109840e08141848235041e3e4a080c25d01be10bc0c481010f7e240a080c189030a007c06f801508620674217801b0202106430786190e22042410386a101ca1f9418687db120d1f967638ecd07063a9a350c89f113a22643838a5c8313061435080df085e005400d843102020624084c90911420c3408441898c32037c30787110bc20614350842f002a006c2188101083210dc1038817113e22743838397064a1fcc44787f50eb60e1c7c183850d5606243f28ae4902f186406f860f0e220614350842f002a006c218810101ca205c186891a902f1c1c76646a181be10bc481891f085e24843078607040e186410287110e0e3ccc10788e507760a5a0c2c5e104ba037c21784190d42240c48f892108020c943df818511ca083c1c983470fd640e497389208f7f10bc490891f064a106445c817d072a205c3fa87be902f10bc4908395064a10043f686c182aa0d22350c0df0d821a8440b8bc31291205e00f80150862067430c860f0e22106440b88bb0e0e05f47864817864a1fcc3edc7db116d1a860c286c10bc21a8449988171119061604b81848d43186406f860f0e221064350890711ce1c1c1848f588d43178435046c181be10642f087b703da10bc30a860f040e1b0456848ab8d6603b498a488d840a2424475820f06123e9a40bc0df0832111463d86a118fa23aa350c3250fe622ac470464b82fa3c3a15ac6ab106e0ba41738ec884bb1b4c06f842f08320f5c3078607040e081464b82c904ba241c4848903122a174c37288ab122623842e5874d088a0a5a12ecc970c32037c30787110da60b24217843107ae192c15a874d0b96174c12e8575126d097620086e5125209744a542b5886210bc36982c90c9611144a985d3040a25043838401072e37a47f082b51f59192e46d894f1256192c49d467188020972325c401088f178412ec2a11bd1037e48d80df0c0e097439886150d42111c30386190e621be464b8df8888f181c30c87310df2081464b8d670586368206fd035102e037a1b0c70712ad037e12f80df04b9097e1da8c6281bf037c47586190c1e1c443838d4a81bf081c10280df1b2e355412f8d6e81bf081c102864b01be35721a7c60f20bd097612e8209041610441fa891b1842009212ec6070c3209741a78361081a111c33886f918ba325c4628f0102aa2502338c25d069e0d842068c5d111a181c30c83bb0df219c429c8c188ce3181c30c86f90c1e19c447e8941041e2fca1b0c88d06c2082410583f518430814482cd25058634b2446c34f0412005400f820b111a0edc20688b712120fd40e988cb033a0122446c34f04ba181c103800d0412005430c820b111a0fd40018c9f0df204a417e890518ca367c6c082e519b122363038619088e1be46328c5d111a23841dd8c2098bb003400f81c502dd2236103820511190d3e48d8449069e0814103826d04ae205e30786070cd90d3e1b086070c3208141fb840d132e1dec47385c10df2317483f8817069d1dee9ac8c62869f0d3c16382c51f490d3e74982c31d2d09761b0877b1952028c2068c8d069e181c1038619040a1be412e88e11fee0b0c7db434f840e08146328c5d069e0b0c71f82631f393236303800d003e1864102818522aa1be46468c651eb60b0c79a4c8d840a3fdc7db8c8d1e0132a63bd844a991b0b0c630477b86c20824105877b07ea1dec2248205040e302c303800d003e18646928d2d0586238481a818522aa319437c8c2198c23bba3bdc447191a0814103877a983330843708c18991b111c61988fc902f02e4814888684bb205c6468fbf04ba3942651c0fb05f90d86012836110152fce10382051f4a1a367d882651f350d861b084e584ae183c3038207040a19b48944361881a181c30c820509ca0d84473890111c21be4370868c86c310346548615040e00341048619040a006c6318ca317e60d8406b81291ea63d8c7978f411f0a0bf475b833f05ca247a654c40d001a007c22391551962250c4838ca91b9d1a367ab868d1e6132c630386190df208148be44e5881a081c006801f040a139448388e1052a06148aa8cb1116d13962068207001a007c10284e5052a06148aa8ca91b9e231c6588942995318543038205195132c630a860702aa1a8477644e5881a0fdc47389010b8232c43d988890dc21392658c9010b821854303820503be32a63508c58830b081c1028184994718541b08619040a3a2c7b18f2f18b22fcc483833f1f09327e00680150036035c0014c9b8412082c2078cbf196a0fd264bc9410dc2265a649c69d082e32fa647c4310822202a646c26f04b2391a644c15d1175133e2e284ce990705ec0ad4c81872231da63fc319123531f63078607040e0814337826c98f7025c6194c778c2e3b42639c60f002a43a2638c5d9260a185c44743a587260e944a245b78b6e129493d48ef8eee23ba558c403156131b62da893a98d30b0c7414c65920e1b8448e4c61920e055445b4c5d91ce1b844804c5998723cbc1608f5298730b1c1628f24986b231c4a183a712cd30864a186e51315) (ReplayFast.packedGroup 6 0x81c102809703090dc61c7877a84db1a84465419d80fe25ea02bcf5b040e3d240fc86150c1e015c12f86b91f160b9c496407f8b7e31e202bc23109ca23f43bd838f040e3d2402b860f002a007c30c8711078206747c8883d1e1e0e0c360894480af13940fc80d7035218543078207002a08147a48f351eb623f404b82991c6e013c015807f0aae1e247c5805721da3dc2118c60f0c0e081c10282310c96095c3368371088a09b2325c73105ba08c422283c98ef623f21b8c73105bb326c04c423189ce185430786b90462005400f88dd125a254c16e823511fa4b6c462819d0c950b761038fd50d66261a0fcc8af01af2304104873103f20b74219820b03a60fd420b810d001a006c06b83f71212040410385b511ae1aec74081df0f56202442783c9087e11041b889488d7716d405e88d512222e8420d85d10ee10b7635d890905ba046446e42dd8d76242408688c10202082410280b9017e02f408982dd11a5044e1fe841f0baa23fc21f811320891aee460896485bb232c20b82dc83f3043446081f9020218543078015003622f408286bb1cfa0434006801b01ae236245ec909021a230408088bd12ca16d41fe8ce49217236c4368984921307e430786190c0e18544c848798b6a21e2483c42f1935240e7558eb905ce3ab246bc90b267e257246ac0bd1211127e201849e874b0e9449a8399126522ce5d3831b062e242a456c8ad06761e4c4a6489f9166227c3cc47c3875e1f0a467c39d11d5115622a92c6860f0ec41d488ba8203003400d8307119e0402460c8d711810c1e10482051182040420b82d483f34d8c00a801b021a07e408188d70e62081c104820b060e000c18088c1086a1dd408048c18412081420882d501310c1e9b18015003604340fc8103040e08244608307083210bc4b2895307fa10fc40390412072240c97188d4920731d446e48c183f223044b2875d1eb5230621083fd087e201c8209039118223544a889248463074c3988c8e83f3235c08685c70bca17cc3ae936304120054102801b046204140fc82d5020223661038e83231a36a246bc10d001a006c06b88cf9926036216ec69d05b922f6280897a916f070c2af489d87fa16fc0ee4899823a264a417c6cf12691e7e483849b081a242a387c40b073210f2367c11d127624cc267cb7306eb4c04403411d86ea133c367870f02391de61d8839d11791c3e21b820509360f5c21088cd0f3d0476267811d0e1e181c006801f0c321de2367c4cf023a1c3c303800d003e186436787798df205bc77f8c1912051b3e2678375120d133e08e88c70b0625ca1bac70f023a0dd41c78437113e2264210839f0e0e252a1bac70f132e10841c783fd087a1bac40486d30f5621fc8d481511dfe4ab41fe843d100e40e44c085dd26090d3e369834e823b1c3c3078619023a1c4463986e6823b1c3c3bc86cf06ea0e3c1fe86070c321bdc417898b0b82047421e8c790d0a202405c87ab10fe07740a888d91226187c43c8975099e2272417c6070c321bdc38787790d9e0dd41dc838f0bc60ff42dd843d10121eac0ee815111b220bc45b891d0b8a21e495f88b0905f1c3c3bc838f15fa0dd620c934106e91b3e1c786070c321be44178c1907fa1b3c4c586eb0832107c9a088d68d9f0ff446789431f2e1b3c3d583cf250d233e1fe86eb18d6106420f9341119d20be2f18eff038231cc82947798ef2181c30c86f90c1e181c1038205052e19b43c147f187520e74499479f8b820ff421f87f10d5d1de641783d708261c3c9a0837511ba0ff421b88cd0ef210fc40383610f3d1de61028778920f104c24d4903821235a246cc20b040a4722466c2070412037c9b182fe8ef3170465587790fe31b4c40487f106d123066f6892c899f141c267449b841608141b2849b06c522e60a88cb6916f247448087c312fd22d640388090ff61eac15c8dd6905f082c102882e8e1f1864307870f084222dc2a68807207222d245bc421040a0e744ab894d0e0a4acc8478c71111e24243d58f33058212c245ad2b3129a4bac4c148ada566236244fc7071179227645892ad115922663b092e4911b201c82090390d4121ce12c82711f9d20be1b1816b1635205e2d983ff075221cc85b47f38f56382a3f5cc591d161f6e61c87da8fcb106c20e837504be24823edcc691cfd1efe16089be8eb316cc80346eba24e10f2099c3fd02650e7e1fe839e8d830dd4103843507fa10f44038809208240e43d586a111661bac46b46a186aa3f3482641338baa16d421e8c79100e203405c9041100a07b42f580e309e204ca1bbc87f26550dd620f841b11a10d3e0a88efe84bf081c1048433194509762e98758831302f40ec41858cd60a62084c10919122302084c15702aa24da080c96518fe22ba06fc92d12360c2c4b240998c32037c307871112a6040421784310832081c00a801f02120ed41db819d030a02642f0818911ca22d4383817d1e2a0b9417393128313081c1028707031222e40be8f1104b23c520c4c207061208d445b817d1e2906160c28707040e3f0478c8235119a05f445c4185919222d4383817d1e31042630c80df0c1e1c444a9810108620f5c103820b040a0d8c08481851866062412e825f06ea3c5a12fc38306ee3eea12ecfe106ee3c620c4c015003e06fc0ce41858c1e181c3368fee8213037c30c860f0e22)) (q (ReplayFast.packedGroup 6 0xa247b3825703ca057c7c382b3098e022438d8f8908d63af2063c673051638d401682891ece3d641428f3304ae031c3c590bf21e20fac0f2815f24da14947c382b304863e32063c673051638d40168f5904ae121c06341b58ce60a2c71a802d05123d9c7ac82851e66095c0da82730f921e341bf8ebd063e49ac7b7431f8902321a139c27301dd09467bb8e3502423d62121d1951f210906148822981563cca10ccf0d0e663af210ac0ab1e8d05d68c88f4681b71a6c161831e815f0a4433940ab80563d62040c1bf1de100ae0158e3501563af40408f77025a02ba040c0ab1d7a02047b780db25363e2206dc0ab1d7a00ac71a82590c92036c1148e8f007604a48ff854b1efd036e0408f6f005638d4032849102e902be0558ebd007200ac71a80811ede096493592031efe3e2405782b305860b047c38e8f098e036a055c02b1c6a00e40408f6f00ca02ac7bb89a902eb43b47bf40ab805638d40558e8f00aa02047b78259240604bc7c491990f9e43c434d815f1f0e0acc26380dc815701540158e3501023dbc12c92a90f82415c8cc8085a4063e22015c0ab1efe00ac0408f6f010a031e9358ebc815718b402780811ede191424c819f018e214c7c382e104a23e22042c2e504b2021434d8f87018e02ac7bf40c784b2191424c848520ae19d2055c081018e3dba042c7c90f1a125c243408188fa02140408e350b6e3ddc237846704b20f541e68f670526070c0504081810a193c02e802b01023ddc0558e8f0062046c36586270e820b847c3883b1f11020601580850c9e017412c888102423e2404086510f161e2487890570d3609043b58f86815700ac12c862d01561e243e08813090e08544548ebd056612cc38d40ab8c9e017482b9199048227f47c4408580ba3dfc3118243015638d40158175006202147bb40ab9efe090c32785b71eee0864055424388fe3dfa055cf7f08fe021674786230c9e017412c87171c6a00ac33a90570f2e121475e82e1025602b408280671e1a090c05580848ceb188c33a47178c46193c12c86050ceb217c3344605a0ae46dc4258ebc8b6f096487f8ebd0b6e3a3c01d91b702521f0440987168b6f0964114446f825e04b474786051d790f363ba846f103e0f34434454b84b2474c1ea8061013a026c14981bf0eea3d9a1eacf6f04b20f5414984f78ac2084457143d59e1a18b412c8f67108a3e7c1b987cf1b56278485f90f10a8e152c1f588a90cea0f5427b85b68eeb48ec7784741810244fc231471b8256037236dc25705060b4c7ac8f4723121c6c75e46cf8e5a3d9a360c35d24991aee01f925c843309c410c46b983aa19046f046b787fa201c40490410f5640940d681dc8d2f2b8474a466d920a0092321c4910c850e961d29090804f013c0134181872a0602231c04f08c516be2e192c4835f0a1c0d745578b9a1a5a0f7c5e103dd0abe1f182ae898b131436d40ab84b202aa165c401059508e60ff823882f31cc40bc454f8846263a1fbc5d70a9d0e36211838c87e317642d74357873a33b2018c03113c5005e00b8356879310943a042af87e20aba1c1c4fd15e10de620f8b9c867f147429a4337882e1a744144101872e067200ac91b0412082c00a840f197e1a14012810100ae0dc215ac2b51db60b947ea42e39b9e24c2080c9970412081400dc40f05aa02e465f86851b9d005600d891b041208140808cbf05b240c41fb8417017220bc00a837912cd005641780b9023a0e0c189841d061e0f240698015071e0b8c4808c7b18690b8e05c8207040a12c43d487b31112418c19b833f0ff60b8c79143c9916217041d48c7887070de449841018036246c4b2838300ae04021c1c685004a08241058371020304044968313115d0dc63988774820308140438413105e0dc44cb401b803604044b243798b8241a425841018202246a175c20904160de2080c20726c62bca00dc91b00360bac21b8101086e082410289970b820e0c34289bd110e110c25880b905aa104c417896d11890e0e1048437023a003400f820505b240c405c816f105e12c43d9888920c61b4c3b4917c86f31cc420b8cbf0d0a009402b83f485d7081c1fe877904da097c104820b040a0bac3988417192632fc16a88d30d0a02e42df80251b7a31e2175c3fd040a097c46f861710ed006e48d837905d60e0c1e4839d0fca061410482051202105c64982d50aae23ca00ac00d002a007c00d8c7900fe16d44bb43c98fca0824102895711d6105c6498c7b07720b544a387f10aad0e0e10283790e6e021c20986cf06e30dc44a9437985d610dc102810107fa265c1e4838f18ee254a1b8c3fd19010bae18d88af07fa097c46e8207075e09b6446936083e3081c10482ff05fa1aac539419d864a056a06fc6b31f15021e30a86070412081416a8087197d015e2728419046207e430a860f00ae097c35c838306e20ff421e880901be24b47aa82071e6e1064175918d0eee07c4782837912a5037e20c83d70412081406f8c9305aa02e40ce405783f208c4272805707060dc420c826d11fa0ff43b3843d0a0e201c81c8185113e1b048c288ac84db13941c1866d06e225ec20c83d7040e082410283fd00fe1e6c21e80b9100e0b54820903904d90dc61b888ce8cdb185430786b7040e005400d810b125a192e56889028aaf02e403f4383846225920c2c60f0c0e) (ReplayFast.packedGroup 6 0x15a099c0d71a5a1cc408e40d78e62081400a866d01ae047620a805780ae202a06bc307001a007c0b78941002a081408482c101ae3b82084c3fd087a20243d58c7903b216d40aa88c281d7021401a801b00ba1d8c1028f5b1e6a005416082c31b9e226446385b51579035e0aa88c4810b006c02e89610b0222fa02ec965001a007c102811d0e620bac02b88cd1e4a34b47ad880b0e8a10547ab816f1dc604241a18eff1272163c45d401b8036021402e811d030a07e202ec01b00ba006c10289670816035c05c84b10f66222483f906325c220bc369895f07723c7206bc967040a035c1dc879f18f61f6c67988a281af259c3038619040a24d437c86e11eae3cc474682c10029021604289610afa2562042c085006a006c3078607040e081414b838f01ae236c1fe8207087a201c820890b04da24aa06bc3fd01ae0e3c1ba843c81af0ee41c788d1129e24cc40b895701ae228404b8132810b183c30c80850e2a00043838952810b4d0402b82050ec602147ad8f35002a0b041618dce818f1c24000405d85d6026406b8185114500d602e8421013200d202ec01b084200d417582b30832183c3038207001a007c30c82dd206a103c22491550df200543888cef1b4208fc6b78da506860e044994035884e251200dc03511da006c44d80d71202108402e401b806a23b400d825f11ca10741fe805d12020bac47080c712c60a844bc88f3100e202481c87fb0f5603ac2da85bb11f623dc2839185256623e2075c205006a006c17580c71e4a3d6c470820b03be077462c815106721d243a1836b11cd017601a88ed0036081439b85c1023a050447d88e1018e25e4792805d10120b1c4e540358132006c21882dd05660054697401b803600d411888ec806b232410383fd006a005418588e5119e09b201ac8c907fa107c103843f100e410481c86a111ca2f0c47a401b92022324104820501d623ec2da8035003623b201ac41f028223841ff8437040e00d418588e504da07c41c783d709360e9201ac3ff083e081479286af087e34fc45a87510d6e00d409f862a82830ffc10282b3002a10fc30b880881d703ac4808209040a006e00d809881d7047447640c791c223b4459830b1136097c47240ab841208148e18098814f17dc40340a589fa1dc2044c7070001021630786190e220d8400040818e0a000202ec5b311e101462198370809f087c50f404d8a7a315a019c5cd0ea5009e02980a70ee500060138f7f092a0002018c04322bd00060138f7f0d9e01347b7804f004e3dfc0198f8700023ccc0cf8f58800301347b7804f004e3dfc31080011c6a01747c68031217e00cc7c382131d1e020433488630f1a36ec292802d06ba4d140284081804e3dfc12b827f04ee3d9c2fd8f32806701747c680271efe000471a802d006242fc42484b31b7614940198f9080bb000471a8279006101461b68f59090e3af2027c0271efe19140ba404d9eb2009c7bf80011c6a09f41c540338e860afa018cf5910c21e2c0008e35005a009c7bf827d23be121c7c48ebd25360e2c7b74001804e3dfc0008f4700620a1c36740319eb200cc02680271efe00c427b92410d9d01360138f7f009a3ccc1388f58809b095c01880011e8e009c7bf803f1eb209ec7b3844d248206bc1088539028215846084033804e3dfc01d803d007e3a3c7788f330a561efa018c1750003009c7bf800104ca3d62000c0ab1e66009c7bf862100623e1c31b8f5900023dbc6fd8f890cfa01347bb804f1d7a00cc74782d30dad00ce310884b00ba19143ea882308da1f3c85f85670065013e0138f7f01563ccc7ac80011ede01347bb803f0b2e0a34367404d804e3dfc32286211376217c4db86051d1d00060558f331eb200fc0138f7f0c8a013c75e8001009a165c74789b71eed013e0138f7f0c4201544298084800301940558f3300623e1c7ac803f004e3dfc322862125363e2442991df00020164430885f24aa3c3485f905709661b6c74789b71eee04b44918081013500c60558f33040a009c7bf86450c4219a4430885f217e415c1098e8f00623dbc026828d1eb23d9c42583591d7a3c3439988111de101360138f7f17c623a40948f771eb226a475e4031804e3dfc32286210cd2218485f82131d1e217c3028f58804f19cc0138e35006209047a3402b852619ca013c0311e8e013c7b3802709023dbc7ac802b1e6618cc6d64027809e3d9c0188f47004e01347998633051e3d6423188751f11009e0188f4704521f543c687cf217e00c47a3804f1ece49e41478ef110ca3e342fd8e8f004e3d62027c0311e8e00b424b804f0faa1e340dd404f80623d1c016804f00a2206a027c04f1ede02249398f0c8113013c7b780311e8e00b49358f59047a3af2027c0311e8e00b4027882500a31e3c0dd404f80623d1c13391a506de22941708845009a3ccc434910b009e3e1c41d9138809f013c01681ff0c4a397c23080510f1606ea028c5d71e1a081422d89231de20144022876f014a03ac2288ebc80a3145c0a184e0809b0854018c673051638d424b81b51de219cc1428f330c5a0a2c71a802d05123d9c7ac8257040e031c7b7805100623a3c026878b217e43c445481e502be090c2598f8705663ddc128808906423e22026c02d090e013410c42438ce60a14799862d1eb20a2c71a80c71ede01440188e8f005a))) (q (q (ReplayFast.packedGroup 6 0x1abc86f42cd88621ff41e1844884b317a4287825884c3180c8534259848e19d436d80a10ffa01d46618c8b0172096427e850307062a4c5ba8311059909666618f4f1d663cf417286d704c209641328f5f1e563dcc1db90dc8daf16d436b46db8bd2143c5e846d7957e0bdc53846afa2461ff40504675848e103c33a84490862041c2f4850f0c4a1aba04dc5190d761a7c04d46cf8cbe42f2365c2a9016d1aee01e85348d3f018403290528537464414d463785b618dc34f429b9b1a0a6c6dc82948d730a6c14a8633224114de75d8f57022a38ca22ec45d0a6d19d62f4850f0ce91abe0f28eb28ceb091c22283bb0cea068c08385e7232e354c04d8b908ceb1abc28c8247088a0eec33a8cc317a20354149809b0026018403291550ac2120c8ea862522e21cec7ba46b78bd2143a357c24707761a9e2c085728063210401882d68d432bbc123469794ca29b46358a3282b33ba40ac8e2c8d170a9c20791cf108106960d28e1b037238a2270c4e1150519fe2ff92248b4b169c2d2467d83aa1f2a2b9c5e90ae5095686482550ac119d65e88cc316523282336c42f081e45ac361866d213e42746c58cda8cdb10bc153825322d6004c1d2463785b618dc16a45a58b4a08341fa464da0822ce2270c113153d091e12389e91d3e091c2f484e1089e19340a144e19d3e17a412384e1193119a62e58c168c9b13f45fa43eb975a0d8a123c3eb1d3e17a460782468c8302d42d646278dea3f0a037c5190ab601bc8c7460787fa09b21f5c64107d6181c10486268c0f19041f585e90ece20f4303464586260c6c56146418c8213f42da8441109e19141f5841307fa17a43b38f790a1a41dc2278ce506363b0457f464587fa16d4320844110aa203c136884f0f5637cc2f4876716fa113c2ba8179171519062ba8c308c4719542b044518bd211422fbc5d1094a13d4274426d8626272202ec26d00b90fae1f5862307d6303c32083eb0b6a19142e885eb10aa203c12185f68c8b15f44f6464187d615f44eb463b8afa2a4a088c5b5022118ae0ae883287d717a4287862507d507fe0ca85e703fe4602313c6250bd2050e287814280a30a9c028462589fa301c60646238afa279a310c1d5189d152e2a580cd0035186e20f8a6a8c33175456c46158c720a62303cfcb0c0d183e68582d48c0f1da464c460587462b3a2fcc3330c1645422fbc7bd13a9175e210884d1b2a21522dbc5932495152e2a5801a8b1f15d45c445898c8640222a7c63d016d06ee21981ba8a9718f47624517a3224a6c85644f7803214849634487832e121a275c5810aea296a272c11317e902162f38433209207dc0cc808489c313f42808bea89631c1c2a7449b87422b2224cc197222d124682a8fde890f064400d41198232297a242cded14bd11fe035801a88df1c1c8b492fe88db4b348c743e987d242c41b4446b843641d416c87431a1511862f083d0859b254407282cc88b7108443c44518a1a0fae3b38f7887ab1a64349801c879b344c5b943c98e0e2ef21d2d09f06650e2e389838180020dfe3838bdc86fb17043da879886f71c1c569436fa1ea485490d865715e50dae879889083bf100c0ef42058b8a17b41024361965245621acc6d30a710d3e84f8994868742543fc433989521ffa190c18516c90c7e65391b4860f177434142eb843640c2171cdcb101104961aa92ab024908fe2e0896c82eb1aac341411f94563e2a08cc23f09d5044e27e8174822304640898111023e2baa126d323049a01b475442dd8d6613d441542c388420fec6f6830b205d0b0682082bf900e21f421e872b0eb10a5e0838ebe851710b4820903906fa1fea142c3ff25d240b485742838b821ea443e896b137909fe3ae908080ff16fc216807f0bf2332213dc5c901a2443a13cc097039909ce421916a84e30ff40c585db12b509b633f90c084cf10746e9425f8e3a1cf2128c155075a41ba08ec4310bce047438c424387f242ba120c0ad0392368c01d801a847f1e044498dec84630f243fb8230823b04740fb40f781ee03cc00d423d8eca0082118c8910f3108a628391608447413426c8354843f171c3ae85f28433171411185f0842b21fc3d591a9069e418a109c5e3231d082e01a853484131bcc84242079ae2223a102c0370b5907ee2e081fa83ff21442ae41f982a207e2063c713018d07ee21083ff10660d3c37541f98de63bfa0fac3b10a9907c61ff936083cb079407480e5153d07965c180e7150506ee04281fa836b108415083fb11dd010e021801a82eb05d42c48ade835f0fe40aa901f03b1067e2e38752833732bc34b41858b66221497f417988420ffc2d9843d0e4a1cac97b8d1482eb10ac27e86b32209050e3b48f78828303ec180413f825245ea099c2830d75003600686b8823b00343994109801a07d2075c00d0e9d035e0068c5481a3003406840ab801a114204cc00d06f5021e00686a6810b0034345405d801a05e202bc00d033500d6006864c80470034320401f801a18ea00ec00d0c35006e0068022802b01648d3400d89ca18543078607040e186400680990156103c15982eb017232fc34280151a5e0b744838431010e458c00e918d05c50036042803500360174075873101ae34b4006811d060d003606b8f5b1a5a0bac006801f040a04cc0b78ee318c2015c62c8c79021231b202bc7310e92) (ReplayFast.packedGroup 6 0x29b430f8a248063295c09e8a6d134246d405f87a91b9e410434281231416211c0188118824726840918951145d04f652b8a6d00fa04f451786bd14be37b4359888f0a0a3dd209ec34d0246282a002c13d0009046608c8a2e82b32f0c52f40c182f6084a03fca5700fe29344d08a6d147e108413380c1017e29f45178a251b9e419c1c882a70d0a0bac519407f80fe29345368a69147e10841a6861f145e28940ac8a670e1a184c847888f14460c3c5198617043628620acca6d069a28bc5268a5f0b7a17742528ded111e1eac43f82150f222274803852714c901fe3578a0b00fe282c51f911b14cd01fe0fd8a3f14da16f45268a5f07fe187c03f8bc31b36289405c8a2f1b8e05620fdca3f14da29a45268a330d2e0e440fd46af94b2291451c8a070bc20a12350c2ad0035035e06b88708cb340cc62046258ada16c6099838a8a2703ec6ac81f281031c4c040425f900e0a0c4bc417987fe10840bc82bf101240e443f825f1a290dd61ba90ae826716040998a5688df43440118417213e210a139c5130f4104ce099901904e604cc3124273826611bc2d8827288df005c4e141338266179c306846e826704cc27a44518bd229ea1d3ca4d16e628fa099c5810d4204cc1d384508267160459d81330b02196442787ab0ce904ce2c08659109a1a842d8813282b329b439f8a4c826711bc820835501c640e482686ab21a20f5c18082a7085a175409981588d43160432c884d08de213c3d5842f0eaa0a9c33ac7c5144919662ea85b10c7f2cec2f541598bd6138c4278d8f02b1189600b85e901ba29ba308c0f501f2006a2fcc315159515965b98a8a826702e416a813302610c0e6b687d30d0a1a640128c8514fe008c07c83028a77108c11a8a8e8a2f0c24453429981260a62288c42b147911be2378b7d0b6a10ac61186b3220a160459d450d8d6613e4882409981e60262280c5810aea288227fc6b3153d13d62be8581140900b67a1802d1c61057650a815d141911be2d8846f091210ac882873b0d6615fc52f44898b0215f4514446f89fe1604528444b82ca05b400d43c38e0e2a2a1d3c50113410e9600385f8869f075441642dd88560b72138c42708dd06be212827081b30e9c0d740d781b2043406b43318c4a303a128c40304a1031e29f80c6863b005c1c5413f80be04fa17dc41f12b50ba620d870e84d706a4135420d8736083214bcbef09ea2fd2140c2a90556114a139c5d312e1091e2c08a5e841b0ff47614187807a04c20acc707146903665b8830d164d035e3e883191615033608d8e28811f1bcc29d4017848e061c8408017030e091c2f4808f263e1ff421782a7081e1d7c8b680cd0e6212fc420912f01ae327406c8197213e168410640d9885e0a9c2078841121a0d3c64e408f848e061c00b931f0ffa103c99386d7085e103c8b586c3213a427c32c884319ee0a5a00bc247030e10bc047840f0bd2036489a83b502b20a0415385e90a1a3fac69b801705aa0d8459640d9848e061c2f482e901b20a0436840d985d2091c0c3842f054e023c20785e90a1a3fac3af87310da234dc1fa83c30032002c198912f01b209ca174c247030e05643684297885e0a9c2078841121a18444ca4287804a14446f0415983a6091c0c3842f081e19d40ac423b8caa156a0c3c247050e1ff411d808f052e041c2f48673181e143c7598f730cce061a14bc9af13622f0c4d2427784ee3e9a143c23b050e322c11d808f136a17a43398c0f0a1e3582143c08f047626d433980a1189908ee1438247081e08ec2248431020d0a1e04785e9181e143c35e89d11eea3acc1748f4e8477091c1dd808f133500b60168488811f091c0479081047509be13e826f1f6508ee143808f048e103c14b8aef05f6017c88e823b22b64c2c84c42fb848e023c57781e51d7d0a5e14b8107011e1eba15ac2b5106d0a5e04786a0850f1af40478f8b1eb6091c207844b0862028c21b82b3052e095c17481151c6e0a4c1438f811e9218fc18e890e84b318f416a423ba22645bc16a420d854e41c4199823b0b4e0fd2047c5e9048e096410683a5019a1ff40478af300d245648b68840811f17a41238259041a0e94066931f0ffa0a9c17d875f22da12fc42083bb22b2023c35c423b8a2e1592066d16b0d86197498f82a7081e1d7c84e916d213e421425f884105ae1bf411d83bb048a03345538035090e07321d2c24704b21abc106931f0ffa10bc153840f0bd24c9c375877d225e1a2c64e83a50db51bae207932722d61b0c32e90e30a1a2f42106c20d048e09642f4916d108203543688085050345b442082a7085e327406a840f05ae1d7c84f909d210a1f4c838822f0dfa0a0428c86c3225e45641e1806b00ce0dc42d085648daf1df48af868a841b091c12c85e9041a1b44357842f054e103c3af850d06e21b5c3be912f0786005c6ba43c3885e0a9c20783c30666427c5798c9d0fb1083612c86af02b3091c38c80fd010a179c21786d1054e17a43af873106e200c43758519041a0d4487781588bf3002c10e85f880630a9c20780308dd71d1c34992c68db710bc15383710ebd19d615381d3010a08ec06a867507851b5e8b5897d17a11abe012800f0a231a1467b41598bd2144480c815881d303a453a4675802e0b52281c5190f610e0e317904284b317a4287824704b2041c21885e70cea)) (q (ReplayFast.packedGroup 6 0x6661da8ea307c640d209cc17116661bcc235896900460cbc04683d504924bd2094cc01171e0c3c57d405781b2015c09482a703a62d2c02881f3213e353a094c087025204e45ca4129810e04a402b842f01b20a9c0cc871f154906665e48a890b7e1d54527405780ae2ed209cc7931509015e06c8129010e105c140829d0862179c38c82cd03ee465c079819900ae008c049850902710a7615c829d058e2a0214ecbe10806200c38f87a914aa2a5a140c087188606045f04175850216b2094cc01010e108461583cb1769021e0ba8087025229a20a5c35d091904a606c833705520f8c34e80d305b2421431c84170d1e48c4843844d0d822aec0988007199e19cc08583f30ffa2f6c38990cf1cde125c609408781b205d4018808715de4b6c84080a3076e0c9a043c0d902ea00c4043931f076e28dc1f084190862151c35e812917c22a9461b8b8f18562bec25286b301da0e8441a84b7200504a620b874306ca0b4c35e8be1154a30dc5c78c2b15f6129435980ed074220d425c8e98810f036420b817500620c140678129010e0a9c217932705ae08bc2ff909d1999021e09480d9019e032420b814b064e4cdc3fe8087161207dc2c88753145a0a7c1a2414b81b20eec556908708321af45528c37171e2f845da85e10d6637b41cb88911fbe1fdc340412981b2105c398868505a21a641698025053a10bc99383710cda03e409480230cfa052c0e4429d853a0c9c3fe8b0906650a761dd8097052a4bec14e42cf8b960b3a182c0d9082e05d40188de106120c121a2cbe102b22ed2193caa5171e2f845da846115f50c160ba8031060a1ff41934333971e2f845da83d115f50c165528c37171e2f846158bb50bc210b425286b301da0f4441a8afb09e20c120bac0d91cfa05d2184c2a7085e4c9c34582d506e2002c1d28333213e2bca177d34302c203da13fc401054209fa152c11921d108c6689854c840f16ec31540d981b230041038231076e4c7c5c78be1054a2bec1d0870705de2a943fe8c370d7a1c4c99642ef97c20364600820704620a943838afb263e2e3c5a8830908561784177910d0eb50bbe5f08afb171e443425842a5840e08c406c8c01076e40d41f08629187e15e460e423196a229a41188be1054a2e3c3c98aa5166a15c462142a595f60c245f084270e0e30dc2ee86b30d2d08c610380d918020ed45f09035247e10c45c783a30e0e2a943cc817d112222543fb903b071207bc17782e507f5081e5da8b5101b23004118844715f624f41d58be1064a10e45c78207154a1ff40f98c831885081e19284270e0e0eac200898d0bc21e646f4888f11220a9415187ed0fee0d1c1a28387070a1b8c02c8237040d10e619287070872126a223c0d9180208c45a88bb5080210449938b2f171e2f842238aa4887314443fa4231976a29a45a8840117c21c1c1188b8f054230dc2ee8de8846306046218b3504622a921fdc4911fc10ae61ca82b887e30a842ee8158858f2d9c38f8b5c85730eb45ca40d987e230ac5a882c708722a9421980fb17c20fec06c934103e6310c0c9818f01a24b4457d8315056f0e6436440d997c2108421b8a69073603645da839f198e30fa06ccbe114d20e6c19282b908420fec0fa80d9100e0adc3fd443997c20e745a88be107f6162a165c39f187d0ae620d83fb08720ae440442c796a22e3c1618c368573055419287ed0f5607641a28349058e0ae416543f1886e12cc0ba83f10b7e031456243f1886e1d9c2598175076210842df839f15622d1c41e8b12879716fc55841ff83fe4d0a193c71317b6000213fc6b307e105d60ba8c2a840f054c2fe84dd064e0d1a0bacc0102ea00c41e5827f18922a942de866308de310c5f087e1040e184a237c2a70a250f2e1e5827f82ea1d9436141db8192008c243808b039d05d6600803102ea076c13f846e83b70ff457d8b8f061e076a237cafb08de2d42364c42110ad11be21087c283b710845f0839d03b505d601886c902ea09fe1e5846f154905d60ba8aa50cc603ec6218be125a2184c05c827f111d05d65a883fb02e91b263b386c3971e1af406f8c3687970ff40bacbe10bc20f2c1ce81748a2707cc21980fb031e064c289802325a11ae6045801a88df07cc21980fb031e064c237454787c60f841dc8ea2835f0e740d742038402080c3fd4405872e1012277c54709dd149e29381e08d5f2b7495946a3a326441a34bc4b10eb51a06383839702b20c9441844b19126413c44887f70961089611281f08ceb008c16c43cb8bc2107c383839d05da4c140718891112e0c043fb880f04660f2c1c2463588161cd230bca1b07322902091c12308e506d61858391064a06d2273c6c90f790e9e6a0930484ff1eac30b4031806229a20acc4031bd100c601883a709ce09fc517875d15de056450544e78592208431a868508221cc4351868114ae28942738a2f054210ac33a84070f5241043fd8323004a0fd42188a5f10da282a273c75d09cd185e2df8cc8874f185c51783a7100e40e424246178c2e295c52689a1084229f41ce8a3e8cb740e43cc8707147d0f3638383cc8c2f0d345058a3f0d920e9a282c0010e3a1c847be42eb8e861e0a167c4170ea62ccc5164267859e28b20fdc4170d3218c43a9413d892e3982091c6fb0233196c8c8830080ff28d41d08a10806329a452b807f0062) (q (ReplayFast.packedGroup 6 0x3f419a818308a244d42178413054e1cc418140fd8332007207ac2f71861007600e80838c4a04cc025c32d0e26022451d401da44209f419a818301961a9c2e482ef0a32189c00e804b011a08840b28534809719cc509809f00c60b4a00ec27d003a1a9c41e85b501fa13d42ea8f5b066a060c0658e3701ea012c7bc8137134e12740718221192205940bd8ef303d206dc8208a1d0506294a025c2570a4a032c278804b01c603e43c2822102f63242025ce37021a12cc75f804b092e020a07ac6730596284a00ec6a7066a060c13e80fd0bd2007435385c90bd214643af86f30a65032e15680f5095a032c05b401d8342324409d82490ebe1c4c206842f247e44d459985570dda00043428691003a0094198816d06a20ab400d8245049619441698345865a0dea198c6f30a710886068801b02da024c110424581f20912169d129094e313213ec2d3061617a41248335030648fc2878331014219cc7168f4f1ee609f47ca43338ece0b4a157c42f091909161a5830104960aba039c08d048a01ca18cc49708fa198213bc319157109be13b826f1ce109de7f882771ca5045e01f8116865f13e452f432d8a7e0202166c6a104a5092666387628287101c2da81dc81fb03f429f922081fb0cd40c180fd166a0e2a07ec5b1071617a407e80ff8d6e0cc432940fd866a060c0a1831d0e3203f407f830b089609220a1c143059a0cd459a8182861715dc280933f09d5050e2c0838b0bd22d640a185e9002e331c524857708b61402177c51914950b4e2f4850f06623de20c1c56b030508262f487670411060e0c1838a841320f4531418385a60824185805305de060a187c57d16550c2600281ea85df19a417742098616014c09982090b662f0c27585190b9216042428635111d0826099832d06120824187432d865e03b41848133065a0c3c44785190de616d43d591d502a207742038b42865f10a42ea81ed2076225419643098b020c22196c58109090c3e5e184ea86170b4c02980a5061e0c2a193c0910d710c3e2da83b7081a112420c863b0d66441427c8a948617029427a43099786298217ec88f1bd90b4e169857d18350b4e02982d305fa0c142da830902f230ea184c3fd0b6a10a443680ed20822bac27c82bf183d0bbe2ba82ee860b15f45f442fd85a6014c2c085750afa0bbc3348a5085df2f0c61842d3814a2a8c05282d3152204f455442d3814a13d433482d18aea2a82166c58114cd0b2e13e8f80830717a475040df800a07b2029c57d16ed0016029800503b9009e2ea904120721f7481281ed209a31e4419818309b2009a017c56b1719009e0178026814b029406f82cb16be3e8c5b842cb81be1222163c60b1b81037e06f82b78afa2e7a0a5c30d1629037e05280df02963e8c15b42b98ad62f9a15bc5e90ece1af40b38713053b093481182678d662fd2126c7050791052e06f80a51f4613944f440df81be16d40528247049a160452685d11bda2254402863f086240d46f68893209e1acc2f4814b1432289429d8a3e8297421434e814b1f5d09360528581149a10c420685e9230d037e123811313350366888831c814b03640528b5e81b310dc2f48767014a1af406f8ba8814b029406c824d02ce2be2126c4370bd21d9c126883d0b1d09362da858102f228c206cc0d9014909262e6872281b303640b3820b8e2606c60dc800081b310dc2f480d90ece20f40d8813314c506e6382837e8363036421b85e90ece113c2c081398272289206cc5b502f203620c3c30b16a903661fe841d14da30ec35980d882cf0bbc0b382ef032a02440e441398586297a06cc5d30d0609740dc8d5a814b029406c89c5084204e45ce8199160104e605280d9100e40e497f8b5681b3029406c8139030e16044cc4187836219a42ba89ce8273029406c813d13a50366052819908b62c1421084fd0b6a138c3838b02814b029406c89d9058615ac18e89b881b302940cc80d8814b029409c8199030e15ac2ba838b0cd227dc16189c0830f10dc2f48cc70aed02960cc8139030e06ec2da8313083a15d41fe902b0ba6029459e41bb8cd206c62b5838a830f04e421b85e9198e16d40c38855101e181a0c3c44109d504e609c813d030d06662b5831c830f15f44f9413d8b6605e209cc4370bd21d8c701410b861e0ada06cc5b507fa40ac136880d100a110458740ab8082061a043c429244501b62e4820a80af123c24a813c80a33b7c0d88e1a80130024559402d81b2105c028869d210a015c7d7833707c600b41ae8448805b03640288057066e0aa41f180d30d3a17347d79085010e00b4918844d026201b45048ccf0a6901b602280ab111616740fb402d81b2014419b82a9210a1a747d78639082e034c3478b530d7a04340368525027211340988aaf0216001c117828f1eaa00b47bd413981b2014402b833707c6105c224406d9412021a02bc0d91cfa014606c84170e62015c0cc81d302720a9c5a580fb0866014453f884305fa35b406780230cba091403683d50376099c2c88d188273066402b8087035203641248aef027209345a986bd053a3d0a04cc0990e310a765f08b8f046a2bea140c0cf18cd092602b8767107a021c0d487df049210ac1658bed17f216fc0ab8833180109265b78b8719820e7a0ccc08717c21e4c5524139882e086c1da846b07d2033c0cc832d0271) (ReplayFast.packedGroup 6 0x1b2069c70d01a5002e003800a80e703e403940ff866a060a07ac1d509ed002e005827a818b11bc0524027818a009c2be89f1267e3032017c19b1e55009e0178097004e0eec09b85e9091a10640a1402f826e00bc07a80ff15ce175457f861f15da172457884f902f103fe07a802f000a17a407f8b9f041e1d7c79a93110e024b049658917027503fe07a85e90ce61d7c3338f8081eb009c09b802f000a10442e58673261a0adc07a857d15cd03d610783ab1e5a3cd47938667088a2f1428b82f916ed00be110802f01fe15d40d781bb0b6a03d20ddc0ff13dd06be4d5933f1535054e0a98a9481ff15d40d780ff004e06ec1dd85d517b22bd41e88b89085e0be20ddc1af0aea03fc002842d0286025c0dd41438baa07440e7815102f63b940a141bb97b22bd410783931e4e39ac91592b704d106be01782d0830f19ec35a84a910dd06161eb898882f310b42da91050bd61864426884f09be09cc31a4027804e08220acc42b0a19009e1828137004e15f40a9cc0d17862dda02cc1d700b104ee604861f183d009e01380c58afa2cc2013c137018a0b842be8027178903162da85d5000a03142f58b9f09f22ea209bc02f0afa2a5208fc7a90f56410481c884f044617aa013c3fd0486009c40340ff800a15d45d740c587fa16d420f8005109a213c42a90410f56203c81281dd26c225e40bd8151071e09e42fc8b1480bb05dc0ea91ea80b317242d684ad00d900be017832d0ffa0e2a00fc5190bce06542ae918f0cbe074c39881e70956007c7e1402f841203fc0e6802f0ad62f72017c02f01fe073406385b50ba6109c267805d014a0c9409b813b072e1c1c97f8159023e223c448889302f61eac3fb87811d520e140718059018a2c1c16e8b3e818b080420180c505460a840f0815316fe20942be88690bed04ee59b867116f504de591867116d901762f4805c823f0e5c192827080bb07cc0c7819303d204ea017c0ff0196029401781cd00ba0c840c281bb179d017607f81cd005e032c0528af9026e4442017c0ff01960294017805d023e07342e981ae823f03fc06580a5005e017429f85e90ebe05e435e818725b6077c5f2405d8afa2de2017c02f01fe032c05285e90d7a047c0f685d3085601743fe841114562cbc12e888f17ba14441e88ab480bb1d9c02e818683db047c00280ff01961af405285e90a7e1c4c0c384110aae2cbc11581df17a62c7456b87050d66083c7da41df8b9e184c447851107a22ae20c3c7130ece0a7208fc0ff01961af405285e9086e1d9c42e811f00bb1cc42e481d300b900be07f80cb0bd2061c01781df0ffa2e320efc7310b92074c5b6876700b900be07f80cb0a7e00ba0c3c7310b92074c2f484370ece061c5c6805d8bce4d040ca85190aba46040f383d70cbe01720c3c53f15f105e6002917f0842061c8178178839b14640ff40cb8c1a07cc065859b032601b20ddcded026f0ddc447411193f21acc4e840ff826e1ff42ba80ff022216d4002845b16222cf42208855101e090c58c41378aea03fc09b856b185d04de99f8b4882232c8499f8bf081ff15d44fd8137014a15d407f87fd0ad62f545a28c2f07e22e1207fc0a5022206ec07f8b6a837702940dd839103bd06ee9a083e1032a4d0c2da883302a24ca40dd81c8822302940e6811116d507360e68bd5168a06d45c241cd839a077e58c8b6305862f320e6c613205a090a09bc575000a198c0f480fb0ba616d40e68137026213c405c85eb2176077a0e6c56b175506ee04880f6835f2f7c3388b4e82f337b461d40ff97e203fc17e411196422fc45fb827f177503fe59085111775034e1b58612800b0cd40c181bb01fe0ff400280d306ea16d408840ff800a0074069931f152100160bc841f000a03fc19a801d048a14940d481bb07fa07340f688090f56092c5f281af188d07360bc8335003a09140dd83fd083e14940d485b516aa09248128203083e17540e682be83770074122931f037507b64bc831516e62b5a0bcc005003a4c7c15c400581fe0cd400e82450a4a06a4334817907fa00140f68203049716cc20f85d504be07343b64203803a05ac3d9888906b21d620f6c57d183d00161fe841f0baa14942da8249204a07b45aa8b1d12322ae4002907b05d105e619a801d048a4c7c33485b50a3217540b5852503522c9c602840902f221f4443904108862f0421281eb039b41040f68203000905e66ee91070da647545f740ff803a091407f931f02d617a41dc809702f209f415c841f07fa092c0e6817b05824092125c24b100e4104812817b039909f698f8cc682f3007407f8097077209140b58669039a05ec0bc841f07fa40948208807057e092e5b98be48493410440383fd057e2dcc58f4179803a4c7c122866902f214642ea816b0b6a17ac5938c05081209248ea829684931b4c39e864d10f905e62ea884d208240940f58425178103fe0bc85e901fd06ee74f883c82f309140dd801c822305e454640278baa16d42eb85eb0222107c0138201051509162ba857d182908862ba830e841317a419941e983e6064c0c780fb0866024404b82cc827703ec09b813101fb034428440d38866007403fd3410415007604181e9027617a43b4801d066a060c07e8581054e034c83a83c50b6a3da403f81790c2d07a609d801d066a060c07e82a7066e04cc104413b803a))))) (q (q (q (ReplayFast.packedGroup 6 0x44e23990cb1b19037e24a88110fc60922053c13902862a1c0538bb901be2ba45cd40df8272050c54380df14662e5c20d80a71772171c09e8bb30cc6460c9a18b5f09e2038c08989dd0a0e2ea43d28ba28227050c54380df146604f45d9866316be2e5c18983571751037e1d880df086e06a41e08baf03522d0206fc4370375029e5cf80a70ade2eca053c0a714661cdc0a18a8702722e5c21380df1736426c38390e1000209848bb8baf0aaa414206fc0a7146604e41cd820d073e077440440a782862a1c06f89dd0816044c5cd81331766198c5af826d014e2ea2089c143150e044c5d787fd0ace2eca099c1530227050c0998a8681bf04e40a18a870bca044c5d780df25b9044e2dc81df17360ffc09c8143150e2e5c1a68b5f084602049a180e31752044c2ee86b3174637b4252888f106a1eac43f87910976149c83141df82862a1c09c85e50ffa01f45d984d502a7159c5d7414382a609e40a189dd03da2ecc0ef833b146509e609c81431db22772002c00516a504a60028128805b00140164031800a00c2139c00507e509c600287e084cf0014862425f800a263212ec0051401092e0028c48849300142c24247800a310a122c005154908f60028c00846b0014534422b800a2d42114c005142d088e0028a768443001456a420f800a2bea104c005186d080e0028b8e8403001461541e9800a30fa0c4c00517c1055e0028c1c828700145da842d02ae28cc0a185c301be17cc2cd8ba918ea1edc3d592ef0311050e5d7814304022d7a0a1c1e91766050c0ab8a3312a203943dd87b9209e1fdc96d8acb172e08d4188818b0e1a0e32100cbaf03d22ecc0a185bb085a420458a933904021ea20f4c005176a04342f181ed0be6087c2e28bb9174602fc18f8b5f2102037435283ed1d15055e2168ba918ea1edc3d5818902a2055c5d782030a0607a2101c42d175231d43dc883f0f761e040738bb302fe1c141fb8b9e831300145da91a91caa2ee45d1875d089e2c5420381888403410463a8ba883db00145da875d03d300145dc8bb501822ebc2bc8b9e818310b42f08215111e1edc3cc81eb0e0603020efc0df175e2ecc0ef8143800a2ed43ae90971771037e29281a902662a1c06f838b02a600142ed8bb5127e1d745dc840b0b8210b438292b305da223c44a87ab20760c2206fc00502662a1c5da85c30a4a06a449f85e30a32050c5cd875d1772102c2e085e1085a18d43f487b70f52037c0f541438266050c5434133839a04ca0efc0811735077610a8bae837706ec0a98a86837704f45d981cd1466160c5cf419984c242aa0c3cb2520bd023e0b5808e82f320240fa415994f241b457f40cd9e960334742414787ae48ba03bc00500ed047e002808117fa00145df802d1732109c0029061180502a62ec84210b82097c30f904120722ce41aa8799209a1c2c2a487a10152137c0c341138b8a08a2043c4a51bda223c44988950f221e0481d8086810300140408113005a2ec468e8c448227020408f834d17660ea408486bd145611d4089411f8102047a09ec56f173d04e60028bb4810f176404386b301da13ba099c0811765047e55183cd17b9044e389837f1836405c802848b077e025c73c4017802e0de207fce331efa134c7a240d9818a20e47ff872520390316369871d10721cac80040a59fba12540028fdd1dea204429590c28133026457b86e1158d026636f86e51599020e1a18798804300140104053800a08f2013d1930e790076002885a802f201c8208d7e8017051c6b240058016001406c801c801716040058017018a28ca00bc1dd00161604519400b802e009c04180530ada15fc0aa8d690da6002c2e492c51835002e00b8053004e16d46358e0b0132174c0058b351542047c61840998ada31ac61e4053802e16d40138083018a014c2e480990a3218d442781330ba60cbc2f54099818a04cc2b48a6680a7005c6358027018a299200bc027002e16040628a6c804f005c07f85810ad615f418e80270dc2266c6528a1c804f06ec4d140178b02005c062857d14a1005e07f856b063a0c2c2c085d3244216d45ac85eb109e1eac73d81510a05002e2c0800b0ad628bc01380c50639002e2c0800b0226297c0058017004e043418e80530ffa0202005c01701fe04e409e85d3090a223c44a87ab100a16d40298083014a17ac2788e7b02a2002c04c9220827b10ac2da899d0d662d64882413981fe15ca00bc0170226297c08681dc802f056409e815902f2005c09c8e8914d905e602980a5018a009c42e831c82b303fc52385b502b2290a07fc02701b303140cc40178106005c2b589fe80a7014c0ef80ff150e036421581df02f209743f9888e81b3077c06c80c51415077e2c081df01b2031451741df81b216045e180c514bd07760cc802681b3036427089ad01b303642b5831d004e122206cc1dd12a240ec44a8113048e036401341dd93a22f0c4fc4133818a294200bc133002e009a0ddc027144e4cfc53041af9f4211d4035813083371a74266418388564182041c0c5010505e627f8a8282a72e6c0a1c3cd172d04ee1338b70826f06540e440c5804e15f4062846f026e4c7c2178a95178a0be45cf41378afa2fa41fe83751789031609b857d16ee054c0138bc50ba6103c0628b2f07a22b9a09bc57d0bd21d9c35e895480db172c299405980b2) (ReplayFast.packedGroup 6 0x3ac3098897101e02ec0c4823d00ee090c05340bb80e2091c05480bb040610cc24640bb80e2091c02f80a9031203ac3098897101e21ec303823c8153062488d824480bf017c078802d00e2091c0c484270c26223c3d5887f0152080c98f86d1014e102c11583250ff217044de906303d21ddc13880cb057a09140f083410e5102a602f8071048e0624054822b2116082421888ab048902a60c48071048e184c449904f111e21fc3d5805f01e21764213825f0542102435185c1137a418c3bb85110d121a1c369832306560ca4053840d06ce05440b581e103d202ec16280c30a2a08e44f582f105e6137c358833880bf017c016817c80bf01c412385d903121c3411e9305111e03c40408677005a01c41238189047a03c41708765045602a412281f30412064c0c792af02ae017c234820f07323fea038c071040603b411e8663048a0f340c440ed80e20abc101407180e2038c9a1824501da0822038c2e1000a05e40f5802d05c236cc12287fd00e107ae0758313047a1ff412281eb1b6505e60f581790ffa09141708189209a224c44a904f20760bd40f786bd06e63f7a0bcc1eb05c205e401680eb00ee08f40c480a707f20e4434185dd041107ae170800480a7014c07541df875a029a0eec11908ed05ce0b9803083ab42f4037417382e60692041ca7915ea020c57f41c78dc21b9462041bb8b8e00b20dbc64923d106b60aa80a6835747e42f9418d87d6071a06fc52b01bd05f6002807082f31d945eb40718d7a01c20bac593247905b61d8860482cf15042a18f1e82bb171c0fd41538c86054a0acc713068a0002028c051036e06b470f41538b12124c23d8e5882870cb460d408795222fd42ef80c716e22fd45488bff0b7e021a09fc0f71f5104f61f78174826f16dc8c140e18b8a038497e40b78552032405b84af0c6d04760458091025e04b42a78326818f047461480c71795047608e8031040204dc6168bcb0af6309c10a888f25d6308a09bc2010bc603e410f8bee81f304dc616820101f2047401883b1084207d41cf8807184e40e409e93050b0e2ac441981f9014d04f63838bca826f03e408e803104024384613821502f103e607c8c28823b04dc5e58201018e30a43fe8109153230b408e80c1184d03e61fe85d90e0a03e41ce8bca826f2fbc5e58137073a309c2dd852b106504de5f78bcb026e029c192839d07fa090c403885d09ce0f4c6148a990cc62df209bcbcb17de30241ce841b07fa3b0c4038809207204dc6168669256630a209bc201042a4ad208ec5c108164ab436f887d004e40e461492e30ffa2a6207ec3fd083e0bec0f5838f0f6e22e40e840f1805a092a075c25d01e226b40758a0315d227a407e811d13ca1c1c07c85dd13f1047612e80f1135a03ac5018ae907fa27a207ec39d13c903e621083a681d703e407589e901fa27ec26b887d207204744f240fd84ba03c43d189ac81f303ac39b876081d703ac05386e101f226841d681550b82220c4f240eb81d627ec07c813681d709744f280fd01d64b944ff40eb84ba102c2e080fd13fe03ac77f86d30e7a21f481c811da5d627e2075c25d01e226b407e89ff230a13c428c84270b86102c42380e3086217940e9811d02da03ac04280b513f2044435e85ad040a17749758835195a27d425a903681fb03e42b889a081f303c44d6843101f228dc05340f981e226b44f287fd13fe03ce20585c10dc2009a078c0f301e204f44ff80fd082203e439789d081f303e44f240f1827a27fc07e80f104ba1d7440e8a02827b097407e80f10212280c6c489e481fb03c412e89e907f217841d4885d05f608c410389ff02f61c0c10989fa81f705f437080fa81e3097405380fd13d203c450182c90de627ec2b3810913fd04de2bd89a08213178c10f40fd879a279207dc3ff03e20bec09e880881f322ac4fc40f3940603c612e80f113f603044ff911b13c903c620592e110fa40e497189e481ab10c43af856280e31d947c5405f81f64b4407e8a9c80930d340849343032a059c0ff80f304aa148400d8327026e073c02283bf053249ac020c1990ac100a60c881632651000e0128685000600a40078de100822d84410825c80830094342936e8053054c02080030db207540eb801b133e009434283ef07ba0b5c10d816f165201a402f806b004a1a141f783dd05ae095c368828f096633846298d291a6624bc69d80290c9e1afa001c15303aa074c001404182a607540e980490007184407c80f1000601040688031169a338462981ab1a0901261ee842f08920094342815307de07541ee80e3085e01241438de105ae035409f85fb00e2136c034806b0286089c2fd80b910ea0094342859907ba1d4c0e98c4d02b1050e6f080d5004a1a141f783dd05ae07542d382e121ea08bc0b7814323aa18740c6826b02b906366748cfb18a247640c6404983ae074c08181d303aa054c5a680250d0a01a402f899f18a60124410800f004a1a142d5859909a22d82024c0491a5a098c694404983a608a411180490441050e6058143000e01c20a9c15307760edc0e9842f0ce6029c0dd92a1104e29e417c8ad68377054c1dd83ef085e0bfc6a481bb20b200020ddc153077619cc29e8b0c82a710bc1ee84488287302c86d87e718de316c1328c5e827b161c95c41398b821012023c023008e006a099c3d92285)) (q (ReplayFast.packedGroup 6 0x30c01680570a0e105c398813d0a6a1bcc0858027059e0b6c16b828f0192033c18c814508e611d409182df238e1824009845302de16b4040824d027637fa0a2c1450c1211c407a801a828b07548744139805a015c28381bb082e1cc434c863921820b5c2f6813c818700b402b85070186178c0a1934506be04e40934143804e19ac2398318818706ec01680570a0e011c398813d018616b42f9802d00ae141c20b874305b60b5c064835d2506114a061c02d00ae141c0dd8731027a105c01383e5001a3784012868505ae1f4c2fd828f268a1bf458684730d8a4a5a023c127008e015c01686c70216141c8c881430dfa030c1df41438a3214c409cd2af017b072405e40c3837607ec30a404780ae00b40dd841702721b1c2d3859b004e141c39886f306a60d7c1ae86f105ae0b641f182a9055604ac3568f99028619cc18c80c308e203d40234143877200c402881a10283154c26541398b3600b40dd81358e8617ca094c4c508a602d4098410b805a01f402b40fb802611d43e640758906009a02bc057033601d401681bb0be217d42f1875d021600c404b80271f4219cc241408f8046096203ac19b00ea015c0dd802d09aa025c048808b0b3617d4036808f0a6a1bbc3a1822f02c619d203ac1bb005a015c01880c702521d7403a81750a6501d601691850b7e01d40dd86d30de6029c0d681df0806458473d87ad0f4e1fbc0de834901f60f3c1e541298bea00b2085c57b0215015e0dd805703f62c5c093c4cb004d00260678008823f0874004d0f70011015e02b802682172fec4938c3c81f72a440bf8bfe81f3068403940d98376171c02940b78b461484365801a80b700fc03292cd1f42474c2f1805b0826086c04e809f026a4bf40b0801b023a18f405b85a305b622dc3a180d880b711dc2ff803f045e0a343058fa100ca474c966805b01f217fc30586ff01b1016e2e185190426016c29a40f9882e00fc11780f90e861bf416d82130a06051431e40f9851a0362078c0f107660ebc1d08a3481e305b450740ed82a6009a06ac319004d032e22b8026818b02d423f40778b06009e03b8be9000a009c0a180ed018a4612013c0cb01aa009c3238c1481ab001406a8ae9183d02262f190710111032e00280f101962ba454a40cb8f5240e406540f181e2035654a80d5004d03c60788005004e050c8c28c1f21c23052078c0050bca0864062c07d0a15009e52880272616050c0028109004e4b94354858d1f1d009e013875d0009009e60f80f10ffa306c5e2840b0b8200142f2842720c2009c07c8b31173e0edc218852f155a19cc06240f98ace1abc6048c15024e1352078cc1f178a050c3af8a9525c603044479333182903b62f1821881ab1e4c5e240d3877a38a203bc0d300ee035421089f101f229f41ce8bc480ef01dc00240d581aa034e0698a9481ab050c6068bc501aa29441cd83fd207d035600284370091034e1e68bc481971784216905a818711d4008801308a902f60288030817706cc01840a98b3a17ca044c6e700de200203bc5e5043101c60ba800480bf0d34002405380ee03aa019c40f06dd00860bb81c8803f06a47578eb5038a037c752401d838e029a002c01f031208d40028793048900160c48021003e08d41048005040637b444787ab0fda1444128822b0da6008400f8235047e25b412585bf00390016010801f046a06240c082470412177421380050806055459a80eb00a61c0c3ab888f0f561fb411f849f03b2094412580c7017a1b4c20882670065014e0448188803b421406340058042007c11a8189000a080c00e80eb00a6060459a824680a7007407580f1004208f40c4801f046a0e5407d8244800b008411e83f90312007c11a839505c2082400283068043029c010807701d600b402980d50489014e00f82350f260622010c0a700ee03ac078823d0312007c11a8795100e40e49758208803f01c4075801f00ee029a00fc07101d600740c4801f048e01c43848403064a03ac010805f071e0eec222820f084e1764309815b01520f446f48891112605ec7548203053e1fdc3c080e3070a082411982ff0d5613b40ab401f803e1ff4122805f0776083c1db80a700e203ac0108445031217841e882f90405007e03880eb00be0e3c0c4823d0836014c03b80a707f210f4403880914fa41043d580c71f2e07a4104801f1afe0912029c05300e3062403880a7064a032c10180710186029a038c071017600b402f838f03120ee41db8769041e034c0768c95040503b60c4805f076e08f420d80f1081600b41c780bb00e20ee4069843b100e40e42e092df102a1b7436a820f0ed2097c17080ed04561a1c139867320363f4411b885910d64bac35a40ed8312017c1db823d083603c4205838f017601c41dc80d305c610ea069c23d041e03c40948315028208ac1228413044901c635e8071065a091a065c05f071e0624038824701da056a05dc23300be0e3c0c480cb048e02ec06980ed831205ec0c581f3048902ee0658247031203c402f8203017608f41ff810b041e0ee408f40cb805a01c405d87650406017c0c487070186029c1dc91f125a6001481140c381e204e40c440bb805a017c1db83bb0ebe083c645824f0efe09ba038c0f100be0624331824500e20edc6c480a680e308f40788663048a1784142818880bf0624038824700be) (q (ReplayFast.packedGroup 6 0x2f420782a70066082c2f185a500aa1aa400181c9009a313404c80ff1ddd000e20782a7085e16941dd81c11582157c12986cd0942000c0164055817a103c1538005085e28dc10585a52426031402a40bd800a10bc9928a37021a036405e80e508be0b1c85e820b01d3178c8c280350a15039677f820a817b03641dd801f000a10bc9928a370d5202f400d810d1c6614dc08d8da322b23a3206cc3bb003e00142179325146e043406280550d5238cc29b811b156e3a3202ac1c10776007c002842f264a28dc0b181690416178c1098261094245dc6a280550a6d0316002842f0da602f42d7820a817b00149928a37003901fe80880791cd101b672e806d1ccd01761dc801e8037001403f810d017a035c005820b0bca074c9a081952686068c34a83d707c60f9c00d83b900aa05dc0e48241227501562e1851920a603142d6401ba6820f9c1f19343032a17943a58f21039e006c02a80b520ea03940e6805c80170434322800a817b001403f87fd1f462ba484d838b02f602f406c830d0296060c5aa40d9814e04045b440c381862c2c18b8ac281870c341888ab8817b001484d817b15d21ff41c584311f4601fc556840f08920e3c05e80a7172603cc5b440bd8622029c0ce8ad680ff10cc03f40bb81760c6c18b8b26817709dc56d40b780e63a72042cbfb06362bd2041c045004e392a02cc0590ce60a4c01380731c91016633986551e4a095c1498289004e390401c862d24d6384c33586010c5e18c47268e5100b2451c727405983fa192402886790f9e1f5c26e87c680ab02b48ac80850209011e04b8672804b01ec0088228803f070c002801f004a04241db909b014e011c53c8ad71b122bfa023c1c3000a007c1db8025008e178c05b8059003e070c00283b7004a011c29e81090ce605d428c807d0d5200745f180bb1fd9011e05381090bc619cc84d90530ac21aa400e8703010601647be40258e26009402c8158804b19cc0e180250701007e00281c3038a007c7d480bd018635e200fc673003e00140e280d91dd60154023832d154501562958aa0803f19cc00f8fa101f1007e0e1800501ca034433985e3038a03e403288e9259a20048c88477267617fc1a7801f01220154096811d054a192c13a822d01d1008e8948aaa803f19cc07c919100ca200429f81e3071e420c5f1801f03ba008a07cc0ab00e63db207bc0451ee503d60558f808047192c8948023135d03a689487eb155503962c985b7259a1c9a070c0731d6100967d0802481a3178c0ba84c9026d02a62ca80a880ab001404581c325fa166c02a80d116b60efa06cc05914f1033e0398fe48193271c4e689cf0576274a005cadb001603aa061c1c50386001405e85e503ee10cc0d18fa8817b17940fb83e11f52024409680f702ea053a05dc8730d1902de96688b6804f125c01340ab892a009a03dc07b004d024e27d8026811f15e4013408d8926009a043c459004d01e6240802680e711f4013406d88f6009a02cc667004d00960b3802480af0e7481f40558a0e0382028c055036d012606c8d18808f170c28c8534808b123c01340358a3201bc02c402d854e103c21783f4804b3c6c2a290128047008c0748a70804703940738abe8033178c0d5401180f2009a006c4c303cd002e18d831116e1002620b8731005a06ec02b850702160024097812d00163e8403284770bc6182407a85f300b60b6409982d50e860aa409e863d001a0c9c2a9803d022e0f1c05d400d8126023400d400b805a015c283800b00ee00c2005c02d00ae00240dd820b0bc617cc20b8507025a04bc39880970122022c33980b7027a157416d81c305d50026004800b024e044c8c88e9104d20562004c02d0bc6002c02b85070376105c39880090a3201b409e81390de6003414d813514590036013855b21560c62004c1bb005a015c28385e3004e1cc40048019002603d431086010c12167c3358318801300b42f181bb0be6002c08584170e62008c02481d1039e00440048197090e076c00686410261008e005802d00ae141c20b803102e606940b880cf008a0a043a1860e802300b42f181bb0be6105c005810b004e01240e881cf0012154c0bb81db063211ac339400b821600b402b80270a0e06ec20b8731008e1d4c3a686850d261a642f68025025216b4005801100e6147c1ea8035009201440e48553032e0c64011867302620a3c08f825880a3009c004817707720d6c339831908e2023a01ac507002201cc2f68027006201440b88035019e002416a83e3028207da028c02702820142039cb81028500460a4814d0179002e0168057082e06ec023874d0bda1d4c34280250e62141c34981290b5a042c2d7851d0a360f540398539001600d416a812b0046004402f83c5023203e201ac35b253d004601380cf02de0d4400892af0995004609f843480170044342802502d602040b481c1006a04fc00540738376105c0238753005a16bc15382b1035e049a023c10b005a015c01381bb082e1cc4023813901861ba437981450bc617b48608073054e0ac40d787cc80e717b42f285e3004e14d400480fb00e500260228009015501ce2f18507002217942d0816f0102006c005c00b0246021a005c1c1004e0c643398073001500460138011019211d416a9279063105160238139018600b40a2874325b9051602381bb0272) (ReplayFast.packedGroup 6 0x8e2e280048013002404b80628013474c00292fd0122025c0458009008617c2004c0050b2e04bc901919108ee0a9400480490c961fac16c8022801309d4004867e80a7000c07540518a421c9a027c0731ded013633980070cd5012623b85ff1f4204bc032803f094e08bc04f805b02c202a408e4045867a3c9201cc0731fcd00be05a80ad09a1009601c8464804301cc7ed401580e63b2a009c42f0892428c8444007800e18c402a82610001001e12b86310c5e18cc1498025002649cc0038289005e180c30e80271c7639147108e75007214a4232881320ae014400a8e7320e23e1a009c02700260a4c31986310c3a095c71180211c6500be013802524d6004c14986330c5e18c430e82571c22385c0108e18804b009c00982930c6618bc318861d04ae01cc71c8e5d1cb6008601c869b0a521f2440c8465000f001c00240138c660162003c00709660a2414980450c66095c2858f2b00260acc0af87c120ae0094041802f21460082017d1831d21009602282930512001c009815d070612cc28585ff0b862ca4874802f0966001c2858631052617fc1c18b2921d2013412b8633008a3cac159815f0f82415c144862f004245cc0278413003900860108e571c8648e4732402180f201bc2318fc8802718cc259850b019618bc31885ff004212f40098821033e03741eb83db213a3a5417f80d6802712f4259850b16c2009406e8012805f392c03c8fe2804b0db48748c25021d00867f48e6300423a441b690e90b5e3b546128115005e2702010d00b00f2398a009ce0d00f23a6a003c293008a18c40028007004201f416483b5009a00742d780128043001c1448293008a18bc2ff86030042009438a81b900fe3e1c25e909d060204ac05b40258042017c00280cb0c6216bc5fd8aa1079a2f62010c007000a032c0438293008a18c4010826100fe06e42d7870717b100862598293004245cc002862f0c621d840048049014e0f0401285af0102014a012cbfb17b22e240da8b48804300148b9810d05120a4c319862f0c62199412b852300ae098401085af1712196401282b4804306e40368ff91f723f6417380da8027001403e8713037201fa003c005052618c42ff90ed08e649cc00980070b5e01dc00883b9004101be03c808d201901b680d9023196642aa026c04d201e01e47334069a55e035202bce7700f24052029c7130276093473c8079202d0136046806c809702ac717404381ea17bc05580f680532edc2a6402582560e0a008ca3f14be00440148a4c8023012c0088005004a282c84d8a3f0e0e00040cc847901f10096002875d14da102c0608a6525c2196c43e4011800a178c01885c50be5003e05580ce8017003c1e28043009a003c0058031002238a2005c04d0086003c086800b004a014c069400b809a010c00783c500163d7c0908e288017003c1e280370ce6002c2e2804d0086033426180f91a6225bc2a88122809b003c0784043821a003c050402987fa015a007c04d0036000c014800f008602ec1c1866f00cf19540934043821a010c033912f0efa02ec00582a7010a02ac013852b0a5238747368177251a41ca033c02701563852026c01b00060434841800b00860774070400f80c6003c0028003001614f415281230602178c2d7806f0d8a0222007c0050b8600a4007801b021a013429e929b00d6041c23a810321d6178c28c80b30b5a0f9c17f404d80360434841867301a900a600d810d00520d84086802900361df402640638ce603e2026c02900360434026915900d6018c43380d480c7000c00d8063098e13c4014810d22f24564009806b020e0a9c033806901c602e40c284db09e60f8403d80a3210a12fc94685fb0319028e051838b0ac21c0c56d8aff06fa29e203dc31b00f6049454840a395ae446c53c40638052006c086804d22b201ac33980ec809b00ec6bc40298006006c014810d0076027403280630016010c180886700e602ac76940298052000c00d804380862fd40738a9080870c6c57880e714f100a60138e0e801b28dc20683e11a0e0d8c0b581868007003400183bb00520154000402983321c4c24c920501f1000e002800d0776028c3ae800300021c4c1308cd522ee170c28c816b0a69000e002800d0776028c3ae8003021a1c0c0dc802900860f7c20680e90d51010e1dd84990bc6028c3ae844907ce03a4592879d0c721bdc28f90e90ab500a61dd80a30eba12640c390ed0dcd00360018005001a00040218109005201340198ffd00a901360028109003604341db801f0d5200740264043801a06c2014c003018600142e1840f001a043410585e3042614640c8802908920f8c1f283e70b5a00d40214029800a003410585190426170c0e08534801b000c8f88005021a030c389826120aa472c0848029001a431c0588783076e111400e8f8e8163030c207801b021a28dc224801d003e01360838536801b1c4c08485e30b864b948c28519001a16a448682051df100a64718827158500363898519230a4b942e181090bc616b402683e107c611140148043001a13040a34043881e3be491882d701622ca4021404d8e2604241308a3722ee16ba001c003009a1e0c02a81990001015638e87251ec901360028003085e4c9451b82c7217a42a4019c0010e4a25ba016d12f02ed000e002842f264a28dc17083bb003e)))) (q (q (ReplayFast.packedGroup 5 0x1e400281990005001603c82110715000e7d080748003082c0018673000a000c33983bb00fe013432b8521005e000414a939303a1001691f80248007007400f806f001a001c23380030396001401e803f02ed000e00e801f0a7e06a40df8009000600d4052400d800e119c024800d0a3201f40df845c803b00e400c801d008601140e4806f01aa0edc02887390ffa00b429b4045808603541dd83b7003a0144037809900860eec06a853d1899007602183b700de0704031803900061aa400e8f568087073c06a80190ab2014c7f7403fa26a009600c8fa3020e00fc0888003004a3ab201fc6bd0072000c7aa4039803203aa01ac72d1ea100ce0198034801b05ac024807b0a72166c3798043008a017401c8673052200343b0403982d6012403d859b008614e43798761008a05ac02e81cb00c200e40318fa10716069c218852f007d01160b5806303a207241dc867300d1010600c850a807f1c1403980ab202500ee02b855d240a157a016c77d005900e60248165067d00be28c807e8033006401580470029006600c8047005701dc00840218caa013200cc06700990056013804a8027015c024809a801f001c23380230002146435d807d00be00dc019400980ae00240754001800e119c02b8009000201b43fe801f001e06fc01f8217015e428c0c383690026041c01580030042005400c8045010900ae08389df022203247e9803905ca3b5a00fc3bb003d003e0008057000e119c004805b01d6000c0074019807214b40274001800e119c02b8009007e00ac10b805b033201fc026867300c2064400c859300e2194404a850b090e0004020803b005e1d843a1805480831c94010403f800e119c07c403b8a960c0406b403380ae121c2aa8080804b07940754007800e0094966803b08ee00cc282805d268900ee02b851900f606fc236402581f2001e01280070cd619540cc829300021c947ae4025804a0184032804101f1009600f81a9011200f4012803b1df6474c0558efc807714fc06f86731ec1009600f8089007a072c012855923a600ca012c03f1e5200f477380570012021c01d80f9042e18b479d8e8704b614ac07789b30f9202fc40c80248113015c004809c810f015c00480490a321a7c35d809c810b2a845d280e713b5020e04980ea8103008c0eb908c80ff015c02681990475018e28c807a80b701340cc862280a3018c367805a808f011c004808b00ae11d407c400580a2001203ed021000901ee909800480f30344002401980320012037c109000901b610f800480c7084c002405f8dce001202dc5af000901668c2800480af178c00240498b860012021c5f30009) (ReplayFast.packedGroup 3 0x401a801f0bbe2f0401087bb0f0200240208023011e2fec28c8005007601f4233806b09d2128c65d801c801301640478bfa8003002400080310f262f4a000c001083e00240098025073a2f4a009c3cd178d00060008bf4801301dc196808f071600240078a5b0032004a01ac0190105002e00580388037006c01c4017802e00e2019c26d007100be6bf8038805b1e1c01c402594fa00e2010cd010071007e0738038803b00742d640098012049a00ec0570415005600181ce801b0004008400980420052003c00100550016031816900ae00ca001c00308ce001c7d0400381f2011c001850b001e0e2c0cc82108007)) (q (ReplayFast.packedGroup 2 0x1dc0008005005e4104403841f07fa00b400680c7006610fc857861b014e002420a800f0d3a2da4625800a801f00040179041100e0ff485780171639002600280110416000400f85df00520e3c00a817b005e410440383fd215e107c01680c7001e2f942e080fc800b004400680050716446c5e04005806e) (q (ReplayFast.packedGroup 1 0x147138001000600aa000c20b0056065400040058056006c000c001078600040038a9108420004004880720720012004c0010ac900167a68a9e8003) (ReplayFast.packedGroup 0 0x4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31112 : (runProg 6 (evenMask 217) (s31112,get4 s31112 0) p31112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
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
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h34 h44 h56 h60 h63 h64 h78 h80 h88 h91 h98 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s31112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,Z7721,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4894 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z6696,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z163,Z3875,Z163,Z163⟩,⟨Z1017,Z5230,Z1017,Z1017⟩,⟨(R u34 Z1822 34),(R Z6026 u64 64),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 Z2714 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z347,Z4306,Z347,Z347⟩,⟨(R Z1197 u88 88),Z5418,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2045,Z6218,Z2045,Z2045⟩,⟨(R Z2998 u124 124),(R Z7291 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z522,(R Z4622 u103 103),Z522,Z522⟩,⟨Z1378,(R Z5561 u103 103),Z1378,Z1378⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6438,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3335,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R Z7845 u64 64),(R u65 Z32 65)⟩,⟨Z923,Z4959,Z923,Z923⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5791 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6774,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4002 u91 91),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u29 Z1044 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1838 44),Z6066,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2782 u120 120),(R Z7015 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z372,(R Z4374 u91 91),Z372,Z372⟩,⟨(R Z1226 u56 56),Z5457,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u109 Z2122 109),Z6286,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7393,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4747 u56 56) u120 120),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u60 Z1422 60),(R Z5615 u100 100),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2321 109),(R Z6484 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3410,(R Z7503 u88 88),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z959,(R Z5000 u91 91),Z959,Z959⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5848 u56 56) u120 120),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),(R Z6806 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z263,Z4094,Z263,Z263⟩,⟨Z1107,Z5335,Z1107,Z1107⟩,⟨Z1953,Z6118,Z1953,Z1953⟩,⟨(R (R Z2839 u103 103) u127 127),Z7082,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4454 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1323,(R Z5483 u103 103),Z1323,Z1323⟩,⟨(R u44 Z2197 44),(R (R Z6334 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3183 u61 61),(R (R Z7418 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z594,Z4806,Z594,Z594⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R (R Z5659 u56 56) u91 91) u120 120),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6578,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3488,(R Z7576 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z994,(R Z5034 u103 103),Z994,Z994⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5984 u88 88),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u113 Z2616 113),Z6857,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4254,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1148,(R Z5375 u100 100),Z1148,Z1148⟩,⟨Z1994,(R (R Z6174 u16 16) u80 80),Z1994,Z1994⟩,⟨(R u60 Z2959 60),(R (R Z7188 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z488,Z4534,Z488,Z488⟩,⟨Z1353,(R (R Z5524 u91 91) u103 103),Z1353,Z1353⟩,⟨(R Z2239 u108 108),Z6386,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7438 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4839 u91 91) u100 100),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1489 93),(R (R (R Z5698 u56 56) u91 91) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6618,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3538,(R Z7641 u88 88),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7770,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4932,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R (R (R Z5757 u56 56) u100 100) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),(R Z6712 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z167,Z3879,Z167,Z167⟩,⟨Z1024,(R Z5253 u91 91),Z1024,Z1024⟩,⟨(R u44 Z1826 44),Z6036,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2752,(R (R Z6938 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨(R Z351 u103 103),(R Z4322 u91 91),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1202,Z5426,Z1202,Z1202⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6242,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u60 Z3009 60),(R (R Z7298 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z529,(R (R (R Z4636 u56 56) u103 103) u120 120),Z529,Z529⟩,⟨Z1384,(R (R Z5568 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u45 Z2299 45),(R Z6446 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3351,(R (R Z7484 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z930,(R Z4969 u100 100),Z930,Z930⟩,⟨(R u29 Z1567 29),(R (R Z5803 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 (R u34 Z2530 34) 49),(R (R Z6782 u16 16) u80 80),(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4013,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1076 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1894 u33 33),Z6080,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R Z2786 u120 120),(R (R Z7068 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z380,Z4394,Z380,Z380⟩,⟨(R u29 Z1266 29),(R Z5464 u100 100),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u44 (R u34 Z2150 34) 44),(R (R Z6298 u16 16) u80 80),(R u44 (R u34 Z2150 34) 44),(R u44 (R u34 Z2150 34) 44)⟩,⟨(R u60 Z3067 60),(R (R Z7402 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z565,Z4775,Z565,Z565⟩,⟨(R u60 Z1426 60),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2325 109),Z6502,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,Z7513,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3741,Z88,Z88⟩,⟨Z972,Z5005,Z972,Z972⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5864 u56 56) u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),(R Z6820 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z4190,Z276,Z276⟩,⟨Z1116,Z5347,Z1116,Z1116⟩,⟨(R Z1971 u98 98),Z6134,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2928 113),(R Z7106 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4482 u91 91) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,(R (R Z5490 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2205,(R (R Z6342 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3199,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3199,Z3199⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4816 u100 100),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1468 29),(R Z5675 u91 91),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),Z6588,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3495,Z7597,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,(R (R Z5047 u56 56) u120 120),Z998,Z998⟩,⟨Z1770,Z5996,Z1770,Z1770⟩,⟨(R Z2651 u56 56),Z6861,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z310,(R Z4265 u91 91),Z310,Z310⟩,⟨Z1158,(R Z5380 u100 100),Z1158,Z1158⟩,⟨Z1999,Z6182,Z1999,Z1999⟩,⟨Z2978,(R (R Z7194 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨Z500,(R Z4556 u100 100),Z500,Z500⟩,⟨Z1357,(R (R (R Z5528 u56 56) u91 91) u120 120),Z1357,Z1357⟩,⟨(R u44 Z2247 44),Z6394,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4855 u56 56) u120 120),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),(R (R (R Z5713 u56 56) u100 100) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R Z6628 u64 64),Z2435,Z2435⟩,⟨Z3547,(R Z7662 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7774,(R u65 Z24 65)⟩,⟨Z900,Z4941,Z900,Z900⟩,⟨(R u93 Z1530 93),(R Z5768 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),Z6734,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z178,Z3883,Z178,Z178⟩,⟨Z1031,(R (R Z5264 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u34 Z1830 34),Z6046,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2768,(R Z6947 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z356,(R Z4338 u103 103),Z356,Z356⟩,⟨Z1207,Z5436,Z1207,Z1207⟩,⟨(R (R Z2082 u100 100) u120 120),Z6260,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z7318,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z542,(R (R Z4696 u56 56) u120 120),Z542,Z542⟩,⟨Z1414,Z5579,Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R Z6460 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3366,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,Z4977,Z934,Z934⟩,⟨(R u93 Z1582 93),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4042,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1091,(R Z5319 u103 103),Z1091,Z1091⟩,⟨(R Z1920 u103 103),Z6092,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2805 63),(R (R Z7073 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4414,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1299 93),(R (R (R Z5469 u56 56) u100 100) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2172,(R (R Z6306 u16 16) u80 80),Z2172,Z2172⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7408 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4791 u103 103),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u60 Z1432 60),Z5638,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2331 45),Z6516,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3456,Z7554,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,(R (R (R Z5017 u56 56) u100 100) u120 120),Z985,Z985⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5962,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6826 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,(R Z4206 u91 91),Z286,Z286⟩,⟨Z1131,(R (R Z5353 u91 91) u100 100),Z1131,Z1131⟩,⟨(R Z1975 u98 98),Z6148,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2942,(R Z7127 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z459,(R Z4496 u91 91),Z459,Z459⟩,⟨Z1336,(R (R Z5499 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2229,Z6352,Z2229,Z2229⟩,⟨Z3208,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4822 u56 56) u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),(R (R Z5682 u91 91) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2384 45),Z6596,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3501,(R Z7622 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,Z5194,Z1002,Z1002⟩,⟨Z1811,Z6008,Z1811,Z1811⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z6873 u64 64),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z323,(R Z4276 u100 100),Z323,Z323⟩,⟨Z1169,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1169,Z1169⟩,⟨Z2030,Z6192,Z2030,Z2030⟩,⟨Z2990,(R (R Z7200 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4576 u56 56) u100 100) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1365,(R (R Z5538 u56 56) u120 120),Z1365,Z1365⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6414,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3320,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z767,(R (R (R Z4864 u56 56) u100 100) u120 120),Z767,Z767⟩,⟨(R u93 Z1497 93),(R Z5725 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6664,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3569,(R (R Z7677 u64 64) u88 88),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7816 u64 64),(R u65 Z28 65)⟩,⟨Z908,(R (R Z4948 u56 56) u120 120),Z908,Z908⟩,⟨Z1553,(R Z5774 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2519 113),Z6745,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z188,Z3974,Z188,Z188⟩,⟨(R Z1038 u88 88),(R (R Z5281 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u34 Z1834 34),(R Z6054 u88 88),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2778,Z6988,Z2778,Z2778⟩⟩,⟨⟨Z363,(R (R Z4353 u56 56) u120 120),Z363,Z363⟩,⟨Z1215,(R Z5447 u91 91),Z1215,Z1215⟩,⟨(R u109 Z2110 109),Z6278,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3051 u91 91) u127 127),(R Z7341 u88 88),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z551,Z4737,Z551,Z551⟩,⟨Z1418,Z5603,Z1418,Z1418⟩,⟨(R u109 Z2317 109),(R Z6476 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3384,Z7495,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3689,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z953,(R Z4993 u91 91),Z953,Z953⟩,⟨(R Z1627 u16 16),(R Z5830 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2557 113),Z6797,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z4066,Z247,Z247⟩,⟨Z1101,(R (R Z5323 u56 56) u120 120),Z1101,Z1101⟩,⟨(R u34 Z1937 34),Z6108,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7078 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4446,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1315,Z5476,Z1315,Z1315⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z6320 u16 16) u80 80),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7412 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u44 Z581 44),Z4800,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1453,(R (R Z5648 u56 56) u120 120),Z1453,Z1453⟩,⟨(R u45 Z2335 45),Z6528,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3463,(R Z7566 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z990,Z5027,Z990,Z990⟩,⟨(R u34 Z1725 34),Z5976,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2612 113),Z6850,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4230,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1144 u88 88),Z5368,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1987,Z6158,Z1987,Z1987⟩,⟨Z2952,Z7168,Z2952,Z2952⟩⟩,⟨⟨Z475,(R Z4514 u100 100),Z475,Z475⟩,⟨Z1345,(R Z5513 u103 103),Z1345,Z1345⟩,⟨Z2235,Z6368,Z2235,Z2235⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4830 u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z5689 u56 56) u91 91) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6608,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3527,(R Z7632 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,⟨Z1006,(R (R Z5204 u56 56) u120 120),Z1006,Z1006⟩,⟨(R Z1817 u103 103),Z6018,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),Z6879,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z332,Z4290,Z332,Z332⟩,⟨Z1173,(R (R Z5404 u56 56) u120 120),Z1173,Z1173⟩,⟨Z2035,Z6204,Z2035,Z2035⟩,⟨(R Z2994 u124 124),(R Z7235 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z511 u78 78),Z4604,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1374,(R Z5549 u100 100),Z1374,Z1374⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6426,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3325,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4879 u56 56) u103 103) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1501 29),Z5733,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z6680,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3578,(R (R Z7687 u64 64) u88 88),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,Z7723,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4899 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5745,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2508 113),(R Z6698 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z164,Z3876,Z164,Z164⟩,⟨Z1018,(R (R Z5231 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u44 Z1823 44),(R Z6028 u64 64),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2731,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z348 u103 103),Z4314,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1198 u88 88),(R Z5419 u91 91),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2048,Z6224,Z2048,Z2048⟩,⟨Z2999,(R (R Z7293 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z524,(R Z4626 u103 103),Z524,Z524⟩,⟨Z1380,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1380,Z1380⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6440,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3337,(R (R Z7479 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R Z7851 u64 64),(R u65 Z34 65)⟩,⟨Z924,Z4961,Z924,Z924⟩,⟨(R u29 Z1564 29),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z193 u100 100),Z4006,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u29 Z1050 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨(R Z2783 u120 120),(R Z7030 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4384 u100 100),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1254,Z5458,Z1254,Z1254⟩,⟨Z2133,Z6288,Z2133,Z2133⟩,⟨(R u60 Z3061 60),(R (R Z7398 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z562 u91 91),Z4749,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u60 Z1423 60),(R (R Z5621 u56 56) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2322 109),(R Z6486 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3417,(R Z7506 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z960,(R Z5002 u100 100),Z960,Z960⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5853 u56 56) u120 120),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2578 49),Z6810,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z264 14),Z4102,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1108,(R (R Z5336 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1954,(R Z6122 u88 88),Z1954,Z1954⟩,⟨(R u49 Z2895 49),Z7084,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z429 u13 13),Z4462,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1327,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1327,Z1327⟩,⟨(R u44 Z2198 44),(R (R Z6336 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3195,(R (R Z7419 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z599,(R (R Z4809 u56 56) u120 120),Z599,Z599⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R Z5666 u91 91) u100 100),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2356 109),Z6580,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3489,(R (R Z7577 u64 64) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,Z5036,Z995,Z995⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5986,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2617 113),Z6858,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z4256,Z300,Z300⟩,⟨Z1149,(R Z5376 u100 100),Z1149,Z1149⟩,⟨Z1995,(R (R Z6176 u16 16) u80 80),Z1995,Z1995⟩,⟨(R u60 Z2961 60),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z489,Z4536,Z489,Z489⟩,⟨Z1354,(R Z5525 u91 91),Z1354,Z1354⟩,⟨(R Z2240 u108 108),Z6388,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7439 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z724,(R Z4840 u91 91),Z724,Z724⟩,⟨(R u93 Z1490 93),(R Z5700 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z6620,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3540,(R Z7652 u88 88),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,Z7771,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4933 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5762 u100 100) u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2512 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z172,Z3880,Z172,Z172⟩,⟨Z1025,(R (R (R Z5254 u56 56) u91 91) u120 120),Z1025,Z1025⟩,⟨(R u44 Z1827 44),Z6038,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2754,(R (R Z6941 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨(R Z352 u103 103),Z4326,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1203,(R (R Z5427 u56 56) u120 120),Z1203,Z1203⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R Z6246 u88 88),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u63 Z3016 63),(R (R Z7301 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z531,Z4666,Z531,Z531⟩,⟨Z1385,Z5570,Z1385,Z1385⟩,⟨(R u45 Z2303 45),(R Z6450 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3352,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z931,(R Z4971 u103 103),Z931,Z931⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5807 u56 56) u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2531 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z218 u13 13),Z4016,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u93 Z1077 93),Z5313,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),Z6086,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,(R (R Z7069 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z383,Z4402,Z383,Z383⟩,⟨(R u29 Z1267 29),(R Z5466 u100 100),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u44 (R u34 Z2151 34) 44),(R (R Z6300 u16 16) u80 80),(R u44 (R u34 Z2151 34) 44),(R u44 (R u34 Z2151 34) 44)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R (R Z7403 u16 16) u80 80),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z567,Z4777,Z567,Z567⟩,⟨(R u60 Z1428 60),Z5632,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2326 109),Z6504,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,Z7516,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z981,Z5007,Z981,Z981⟩,⟨(R (R Z1656 u80 80) u88 88),Z5954,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R Z6821 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z277,Z4194,Z277,Z277⟩,⟨Z1117,(R (R Z5348 u56 56) u120 120),Z1117,Z1117⟩,⟨(R Z1972 u98 98),Z6136,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2933 113),(R Z7109 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4486 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1332,Z5494,Z1332,Z1332⟩,⟨Z2207,(R (R Z6344 u16 16) u80 80),Z2207,Z2207⟩,⟨Z3205,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4817,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1469 29),(R (R (R Z5676 u56 56) u91 91) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2361 109),Z6590,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3496,Z7599,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,Z5049,Z999,Z999⟩,⟨(R Z1788 u33 33),Z5998,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z6862 u64 64),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z316,(R Z4266 u91 91),Z316,Z316⟩,⟨Z1161,Z5385,Z1161,Z1161⟩,⟨Z2001,Z6184,Z2001,Z2001⟩,⟨Z2979,(R (R Z7196 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z501,(R (R Z4558 u100 100) u103 103),Z501,Z501⟩,⟨Z1358,Z5535,Z1358,Z1358⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6396,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3317,(R (R Z7453 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4859 u100 100),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1494 93),(R Z5717 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6656,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3563,(R (R Z7666 u64 64) u88 88),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,Z7785,(R u65 Z25 65)⟩,⟨Z901,(R Z4942 u100 100),Z901,Z901⟩,⟨(R u93 Z1531 93),(R Z5769 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),(R Z6736 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z179,Z3884,Z179,Z179⟩,⟨Z1035,(R (R Z5269 u100 100) u103 103),Z1035,Z1035⟩,⟨(R u34 Z1831 34),Z6048,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2769,Z6956,Z2769,Z2769⟩⟩,⟨⟨Z357,Z4342,Z357,Z357⟩,⟨Z1209,Z5438,Z1209,Z1209⟩,⟨Z2083,Z6262,Z2083,Z2083⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R Z7320 u88 88),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z543,Z4702,Z543,Z543⟩,⟨Z1415,(R (R Z5582 u56 56) u120 120),Z1415,Z1415⟩,⟨(R u109 Z2314 109),(R Z6462 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,(R Z7489 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3682,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z936,(R (R Z4987 u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1593 93),(R Z5823 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4054,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,Z5320,Z1095,Z1095⟩,⟨Z1924,Z6094,Z1924,Z1924⟩,⟨(R u63 Z2807 63),(R (R Z7074 u16 16) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4422 u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1304 u91 91),(R Z5473 u103 103),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R (R Z2183 u98 98) u108 108),(R (R Z6314 u16 16) u80 80),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7409 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u44 Z575 44),Z4792,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u60 Z1433 60),(R (R Z5639 u56 56) u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2332 45),Z6518,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3458,(R Z7556 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z986 u91 91),(R Z5019 u100 100),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5970 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z289,Z4218,Z289,Z289⟩,⟨Z1140,(R Z5357 u91 91),Z1140,Z1140⟩,⟨(R Z1976 u98 98),Z6152,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2946,Z7139,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z465 14),(R (R (R Z4498 u56 56) u91 91) u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1337,Z5501,Z1337,Z1337⟩,⟨Z2230,(R Z6354 u88 88),Z2230,Z2230⟩,⟨Z3209,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4824,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1477 29),(R (R (R (R Z5683 u56 56) u91 91) u103 103) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6598 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3503,Z7627,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨Z1003,(R Z5198 u100 100),Z1003,Z1003⟩,⟨(R (R Z1812 u100 100) u103 103),Z6012,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z6874,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z328,Z4278,Z328,Z328⟩,⟨Z1170,Z5398,Z1170,Z1170⟩,⟨Z2031,Z6198,Z2031,Z2031⟩,⟨Z2991,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R Z508 u78 78),(R Z4582 u100 100),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1368,(R Z5542 u100 100),Z1368,Z1368⟩,⟨(R u44 Z2253 44),Z6416,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3321,(R (R Z7462 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z771 u80 80),(R Z4866 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5727 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6666,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3572,(R Z7683 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,(R Z7839 u64 64),(R u65 Z29 65)⟩,⟨Z920,Z4950,Z920,Z920⟩,⟨(R u29 Z1554 29),(R (R (R Z5775 u56 56) u100 100) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3986,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1040 u88 88),(R Z5285 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u44 Z1835 44),(R Z6056 u88 88),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2779,Z7001,Z2779,Z2779⟩⟩,⟨⟨Z365,(R (R Z4354 u56 56) u120 120),Z365,Z365⟩,⟨Z1218,(R Z5449 u91 91),Z1218,Z1218⟩,⟨(R u109 Z2115 109),Z6280,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3054 60),Z7364,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z556,(R Z4741 u100 100),Z556,Z556⟩,⟨Z1419,(R (R Z5604 u56 56) u120 120),Z1419,Z1419⟩,⟨(R u109 Z2318 109),(R Z6478 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3385,Z7498,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z954,(R Z4996 u91 91),Z954,Z954⟩,⟨(R Z1628 u64 64),(R (R (R Z5833 u56 56) u103 103) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2574 u98 98),Z6801,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R u14 Z255 14),Z4070,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1102,(R Z5330 u100 100),Z1102,Z1102⟩,⟨Z1940,(R (R Z6110 u16 16) u80 80),Z1940,Z1940⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7079 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z4450,Z406,Z406⟩,⟨Z1316,(R (R Z5477 u56 56) u120 120),Z1316,Z1316⟩,⟨(R Z2187 u98 98),(R (R Z6326 u16 16) u80 80),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7414 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4803 u100 100),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1456,(R Z5656 u91 91),Z1456,Z1456⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6532 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3464,(R Z7567 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3773,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z991,(R Z5029 u103 103),Z991,Z991⟩,⟨(R u34 Z1729 34),Z5978,(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u113 Z2613 113),Z6851,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z296,Z4234,Z296,Z296⟩,⟨(R Z1145 u88 88),(R (R Z5369 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1989,Z6162,Z1989,Z1989⟩,⟨Z2956,(R Z7169 u64 64),Z2956,Z2956⟩⟩,⟨⟨(R u14 Z476 14),(R Z4516 u100 100),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1347,Z5514,Z1347,Z1347⟩,⟨(R Z2236 u108 108),Z6378,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4831,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1486 93),(R Z5693 u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6612,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3528,(R Z7634 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z160,Z3868,Z160,Z160⟩,⟨Z1007,Z5217,Z1007,Z1007⟩,⟨(R u34 Z1819 34),Z6020,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2693 49),(R Z6883 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z334,Z4294,Z334,Z334⟩,⟨Z1193,(R (R Z5408 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2037,Z6210,Z2037,Z2037⟩,⟨(R Z2995 u124 124),Z7239,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z512,(R (R Z4606 u56 56) u120 120),Z512,Z512⟩,⟨Z1375,Z5553,Z1375,Z1375⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6428,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3327,(R (R Z7475 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z776,(R (R Z4885 u56 56) u120 120),Z776,Z776⟩,⟨(R u29 Z1502 29),(R (R Z5734 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2498 49),Z6690,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3589,(R Z7704 u64 64),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3613,Z7728,(R (R u1 Z18 1) u33 33)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4927 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),Z6704,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z165,Z3877,Z165,Z165⟩,⟨Z1019,Z5242,Z1019,Z1019⟩,⟨Z1824,Z6030,Z1824,Z1824⟩,⟨Z2734,(R (R Z6935 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z349 u103 103),Z4316,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1199 u88 88),(R Z5423 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2053 u56 56),(R (R Z6234 u16 16) u80 80),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z525,(R Z4630 u103 103),Z525,Z525⟩,⟨Z1382,Z5566,Z1382,Z1382⟩,⟨(R u44 Z2264 44),Z6442,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3339,(R (R Z7480 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨Z926,(R (R Z4962 u56 56) u120 120),Z926,Z926⟩,⟨(R u29 Z1565 29),Z5797,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 (R u34 Z2528 34) 49),(R (R Z6780 u16 16) u80 80),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨Z194,(R Z4010 u100 100),Z194,Z194⟩,⟨(R u29 Z1051 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u45 Z1873 45),Z6070,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2784 u120 120),(R (R Z7038 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4390 u103 103),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1255 29),Z5459,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,(R (R Z6294 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u60 (R u44 Z3062 44) 60),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R Z563 u91 91),Z4768,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1424,(R Z5625 u103 103),Z1424,Z1424⟩,⟨(R u109 Z2323 109),(R Z6488 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3427,(R Z7509 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z968,Z5003,Z968,Z968⟩,⟨Z1639,Z5855,Z1639,Z1639⟩,⟨(R u49 Z2579 49),Z6813,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4106 u56 56) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1111,(R Z5342 u100 100),Z1111,Z1111⟩,⟨Z1960,(R Z6124 u88 88),Z1960,Z1960⟩,⟨(R u113 Z2921 113),Z7086,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4470 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,Z5488,Z1328,Z1328⟩,⟨(R u44 Z2199 44),(R (R Z6338 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3197,(R (R Z7420 u16 16) u80 80),Z3197,Z3197⟩⟩,⟨⟨Z605,Z4813,Z605,Z605⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R (R (R Z5668 u56 56) u91 91) u100 100) u120 120),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 Z2357 109),Z6584,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3491,Z7582,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z996,(R (R Z5038 u56 56) u120 120),Z996,Z996⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5988,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2628,Z6859,Z2628,Z2628⟩⟩,⟨⟨Z308,Z4258,Z308,Z308⟩,⟨Z1154,(R Z5377 u100 100),Z1154,Z1154⟩,⟨Z1996,Z6178,Z1996,Z1996⟩,⟨(R u60 Z2962 60),(R (R Z7191 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z495,(R (R Z4538 u56 56) u120 120),Z495,Z495⟩,⟨Z1355,(R Z5526 u91 91),Z1355,Z1355⟩,⟨Z2241,Z6390,Z2241,Z2241⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7441 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z741,(R (R (R Z4845 u56 56) u91 91) u120 120),Z741,Z741⟩,⟨(R u93 Z1491 93),(R (R (R Z5703 u56 56) u91 91) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z6622,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3545,(R Z7654 u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,Z7772,(R u65 Z22 65)⟩,⟨Z883,Z4939,Z883,Z883⟩,⟨(R u93 Z1527 93),(R (R (R (R Z5764 u56 56) u100 100) u103 103) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),Z6723,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z173,Z3881,Z173,Z173⟩,⟨Z1029,(R Z5256 u91 91),Z1029,Z1029⟩,⟨Z1828,(R (R Z6042 u16 16) u80 80),Z1828,Z1828⟩,⟨(R Z2757 u56 56),(R (R Z6943 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z353,(R Z4330 u100 100),Z353,Z353⟩,⟨Z1204,Z5434,Z1204,Z1204⟩,⟨(R (R Z2080 u103 103) u120 120),Z6252,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u63 Z3018 63),(R (R Z7305 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z536,(R (R Z4693 u56 56) u120 120),Z536,Z536⟩,⟨Z1386,(R (R Z5573 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u45 Z2306 45),(R Z6452 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,(R (R Z7486 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3675,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z932,Z4974,Z932,Z932⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5812 u56 56) u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 (R u34 Z2532 34) 49),(R (R Z6785 u16 16) u80 80),(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4022,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R Z5317 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z6088,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2801 63),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z386,(R (R Z4406 u56 56) u120 120),Z386,Z386⟩,⟨(R u93 Z1286 93),(R Z5467 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2152 44),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R (R Z7405 u16 16) u80 80),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4780 u56 56) u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u60 Z1429 60),Z5633,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2328 109),Z6510,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3454,Z7520,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z983 u91 91),(R (R Z5008 u56 56) u120 120),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5956,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),(R Z6824 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z283,Z4198,Z283,Z283⟩,⟨Z1119,Z5350,Z1119,Z1119⟩,⟨(R Z1973 u98 98),Z6138,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2934 113),(R Z7116 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4490 u91 91),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1333,(R (R Z5495 u56 56) u120 120),Z1333,Z1333⟩,⟨Z2209,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2209,Z2209⟩,⟨Z3206,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R Z615 u108 108),(R Z4818 u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1470 29),(R (R Z5680 u91 91) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2363 109),Z6592,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3498,(R Z7611 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1000,(R (R Z5052 u56 56) u120 120),Z1000,Z1000⟩,⟨(R Z1789 u33 33),Z6000,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6871,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z320,Z4270,Z320,Z320⟩,⟨Z1164,(R (R Z5386 u56 56) u120 120),Z1164,Z1164⟩,⟨Z2002,(R Z6186 u88 88),Z2002,Z2002⟩,⟨Z2982,(R (R Z7197 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z505,(R (R Z4560 u100 100) u103 103),Z505,Z505⟩,⟨Z1359,Z5536,Z1359,Z1359⟩,⟨(R u44 Z2249 44),(R Z6402 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3318,(R (R Z7455 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4860 u100 100) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1495 93),Z5720,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2469,Z6658,Z2469,Z2469⟩,⟨Z3564,(R Z7675 u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R Z7790 u64 64),(R u65 Z26 65)⟩,⟨Z906,Z4945,Z906,Z906⟩,⟨(R u93 Z1533 93),(R (R (R Z5770 u56 56) u100 100) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2517 113),Z6742,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z181,Z3885,Z181,Z181⟩,⟨(R Z1036 u88 88),(R (R (R Z5273 u56 56) u100 100) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 (R u34 Z1832 34) 44),Z6050,(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,⟨Z2770,(R Z6974 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z359,Z4350,Z359,Z359⟩,⟨Z1212,(R (R Z5439 u56 56) u120 120),Z1212,Z1212⟩,⟨(R u45 Z2084 45),Z6270,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3049 u91 91) u124 124),Z7330,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z545,Z4704,Z545,Z545⟩,⟨Z1416,(R Z5593 u91 91),Z1416,Z1416⟩,⟨(R u109 Z2315 109),(R Z6470 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,Z7490,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z941,(R Z4991 u91 91),Z941,Z941⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5824 u56 56) u103 103) u120 120),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2553 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4058,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1096,Z5321,Z1096,Z1096⟩,⟨Z1934,Z6102,Z1934,Z1934⟩,⟨(R Z2810 u56 56),(R (R Z7076 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4426,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1307,Z5474,Z1307,Z1307⟩,⟨(R (R Z2184 u98 98) u108 108),(R (R Z6316 u16 16) u80 80),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z579,(R (R Z4795 u56 56) u120 120),Z579,Z579⟩,⟨Z1450,(R (R Z5643 u56 56) u120 120),Z1450,Z1450⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6520,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3460,Z7562,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z988 u91 91),Z5024,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5972 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6838 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,(R Z4222 u103 103),Z292,Z292⟩,⟨(R Z1142 u88 88),(R Z5358 u91 91),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1983,Z6154,Z1983,Z1983⟩,⟨(R u60 Z2947 60),Z7147,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u14 Z471 14),(R (R (R Z4500 u56 56) u91 91) u120 120),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1342,(R (R Z5504 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2231,(R Z6356 u88 88),Z2231,Z2231⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4826 u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5687 u91 91),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2386 45),(R Z6600 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3505,(R Z7629 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z1004,(R Z5200 u103 103),Z1004,Z1004⟩,⟨(R (R Z1813 u100 100) u103 103),Z6014,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z6875,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z329,(R Z4282 u103 103),Z329,Z329⟩,⟨Z1171,(R (R Z5399 u56 56) u120 120),Z1171,Z1171⟩,⟨Z2032,Z6200,Z2032,Z2032⟩,⟨Z2992,(R Z7227 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z509,Z4594,Z509,Z509⟩,⟨Z1369,(R (R Z5543 u100 100) u103 103),Z1369,Z1369⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6418,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3322,(R (R Z7464 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4872 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1499 93),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6668,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3574,(R (R Z7684 u64 64) u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3642,Z7840,(R u65 Z30 65)⟩,⟨Z921,(R Z4956 u100 100),Z921,Z921⟩,⟨(R u29 Z1555 29),(R (R (R Z5779 u56 56) u100 100) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,Z6758,Z2522,Z2522⟩⟩,⟨⟨(R Z190 u100 100),Z3990,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1041 u88 88),(R Z5287 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z1836 44),Z6058,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2780,Z7007,Z2780,Z2780⟩⟩,⟨⟨Z366,Z4362,Z366,Z366⟩,⟨(R Z1223 u56 56),(R (R (R Z5450 u56 56) u91 91) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u109 Z2116 109),Z6282,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7376 u64 64),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4743 u103 103),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u60 Z1420 60),(R Z5610 u100 100),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2319 109),(R Z6480 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3392,(R Z7500 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z957,(R Z4997 u91 91),Z957,Z957⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5839 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2575,Z6803,Z2575,Z2575⟩⟩,⟨⟨(R u14 Z261 14),(R Z4074 u91 91),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1105,Z5331,Z1105,Z1105⟩,⟨(R u34 Z1943 34),(R (R Z6112 u16 16) u80 80),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7080 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4452,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,(R Z5481 u103 103),Z1321,Z1321⟩,⟨(R (R Z2188 u98 98) u108 108),(R (R Z6328 u16 16) u80 80),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7415 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4804,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1460 u91 91),(R Z5657 u91 91),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u45 Z2337 45),Z6570,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3465,(R Z7572 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,(R Z5031 u103 103),Z992,Z992⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5980,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u113 Z2614 113),Z6853,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4238 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1146,(R Z5373 u100 100),Z1146,Z1146⟩,⟨Z1990,Z6164,Z1990,Z1990⟩,⟨(R u60 Z2957 60),(R Z7172 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4522 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1348,Z5516,Z1348,Z1348⟩,⟨(R Z2237 u108 108),Z6380,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3306,(R (R Z7435 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4834 u56 56) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z5694 u56 56) u91 91) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6614,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3531,(R Z7637 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z161,Z3873,Z161,Z161⟩,⟨Z1008,(R Z5225 u100 100),Z1008,Z1008⟩,⟨(R u44 (R u34 Z1820 34) 44),Z6022,(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,⟨(R u113 Z2708 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z340,(R (R Z4298 u56 56) u120 120),Z340,Z340⟩,⟨(R Z1195 u88 88),Z5410,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2039,Z6212,Z2039,Z2039⟩,⟨(R Z2996 u124 124),Z7242,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z518,(R (R Z4608 u56 56) u120 120),Z518,Z518⟩,⟨Z1376,(R (R Z5555 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6432,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3328,(R (R Z7476 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4887,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5738,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6692,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3591,(R Z7711 u64 64),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7730,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4928,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5753 u100 100) u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2510 113),(R Z6710 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z166,Z3878,Z166,Z166⟩,⟨Z1023,(R (R Z5243 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1825,Z6034,Z1825,Z1825⟩,⟨Z2743,(R (R Z6937 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R Z350 u103 103),Z4318,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1200,Z5425,Z1200,Z1200⟩,⟨Z2071,Z6238,Z2071,Z2071⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7296 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z528,(R (R (R Z4634 u56 56) u103 103) u120 120),Z528,Z528⟩,⟨Z1383,Z5567,Z1383,Z1383⟩,⟨(R u45 Z2297 45),Z6444,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3341,(R (R Z7481 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,Z4964,Z927,Z927⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5798 u56 56) u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2529 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4012 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),Z5305,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1886 45),Z6078,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2785,(R Z7056 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R Z377 u16 16),(R Z4392 u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1261 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2146,(R (R Z6296 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u60 (R u44 Z3066 44) 60),(R (R Z7400 u16 16) u80 80),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R Z564 u91 91),(R Z4774 u100 100),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1425,(R Z5627 u103 103),Z1425,Z1425⟩,⟨(R u109 Z2324 109),Z6500,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,(R (R Z7511 u64 64) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3738,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z969,(R Z5004 u103 103),Z969,Z969⟩,⟨Z1645,(R (R Z5858 u56 56) u120 120),Z1645,Z1645⟩,⟨(R u49 Z2587 49),Z6815,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z270,Z4114,Z270,Z270⟩,⟨Z1114,Z5345,Z1114,Z1114⟩,⟨Z1966,Z6126,Z1966,Z1966⟩,⟨(R u113 Z2927 113),(R Z7095 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4478 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,Z5489,Z1329,Z1329⟩,⟨Z2204,(R (R Z6340 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3198,(R (R Z7421 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R Z612 u80 80),(R Z4814 u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1465 u124 124),(R (R Z5672 u91 91) u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2358 109),Z6586,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3493,Z7586,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,(R (R Z5043 u56 56) u120 120),Z997,Z997⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨(R u60 Z2648 60),Z6860,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z309,Z4262,Z309,Z309⟩,⟨Z1155,(R (R (R Z5378 u56 56) u100 100) u120 120),Z1155,Z1155⟩,⟨Z1998,Z6180,Z1998,Z1998⟩,⟨Z2965,(R (R Z7193 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z499,Z4546,Z499,Z499⟩,⟨Z1356,(R Z5527 u91 91),Z1356,Z1356⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6392,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7442 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4849 u100 100),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1492 93),(R Z5711 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z6624,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3546,(R Z7657 u88 88),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z7773,(R u65 Z23 65)⟩,⟨Z894,(R Z4940 u91 91),Z894,Z894⟩,⟨(R u93 Z1528 93),(R (R Z5766 u100 100) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z175,Z3882,Z175,Z175⟩,⟨Z1030,Z5263,Z1030,Z1030⟩,⟨(R u44 (R u34 Z1829 34) 44),(R (R Z6044 u16 16) u80 80),(R u44 (R u34 Z1829 34) 44),(R u44 (R u34 Z1829 34) 44)⟩,⟨(R Z2760 u56 56),(R (R Z6944 u16 16) u80 80),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z354,(R Z4332 u100 100),Z354,Z354⟩,⟨Z1206,(R Z5435 u103 103),Z1206,Z1206⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6258,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z539,(R (R Z4694 u56 56) u120 120),Z539,Z539⟩,⟨Z1413,(R (R Z5577 u56 56) u120 120),Z1413,Z1413⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6458 u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3359,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z933,(R (R Z4975 u56 56) u120 120),Z933,Z933⟩,⟨(R u93 Z1581 93),(R Z5817 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4034 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),Z5318,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z6090,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u63 Z2802 63),(R (R Z7071 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z392,(R (R Z4408 u56 56) u120 120),Z392,Z392⟩,⟨(R u93 Z1287 93),(R Z5468 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u34 Z2156 34),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7406 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z573,Z4785,Z573,Z573⟩,⟨(R u60 Z1431 60),(R (R Z5634 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2329,Z6512,Z2329,Z2329⟩,⟨Z3455,Z7533,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z984 u91 91),(R Z5014 u100 100),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5958,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R Z6825 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z285,Z4202,Z285,Z285⟩,⟨Z1128,(R Z5352 u91 91),Z1128,Z1128⟩,⟨Z1974,Z6146,Z1974,Z1974⟩,⟨(R u113 Z2939 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z455,(R Z4494 u91 91),Z455,Z455⟩,⟨Z1335,Z5497,Z1335,Z1335⟩,⟨Z2215,Z6350,Z2215,Z2215⟩,⟨Z3207,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4819,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),(R (R Z5681 u91 91) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z6594,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3500,Z7620,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3824,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1001,Z5193,Z1001,Z1001⟩,⟨(R Z1791 u33 33),Z6006,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2677 u100 100) u120 120),Z6872,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z321,(R Z4274 u100 100),Z321,Z321⟩,⟨Z1167,(R Z5392 u103 103),Z1167,Z1167⟩,⟨Z2003,(R Z6188 u88 88),Z2003,Z2003⟩,⟨Z2989,(R (R Z7199 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4574 u56 56) u100 100) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1362,Z5537,Z1362,Z1362⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6404 u88 88),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3319,(R (R Z7459 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z750 u13 13),(R Z4861 u100 100),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1496 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2475,Z6660,Z2475,Z2475⟩,⟨Z3566,(R Z7676 u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,Z7792,(R u65 Z27 65)⟩,⟨Z907,Z4947,Z907,Z907⟩,⟨(R u93 Z1535 93),(R Z5772 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2518 113),Z6743,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z184,Z3886,Z184,Z184⟩,⟨(R Z1037 u88 88),Z5280,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 (R u34 Z1833 34) 44),Z6052,(R u44 (R u34 Z1833 34) 44),(R u44 (R u34 Z1833 34) 44)⟩,⟨Z2777,(R Z6979 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z360,Z4352,Z360,Z360⟩,⟨Z1213,Z5441,Z1213,Z1213⟩,⟨(R u45 Z2090 45),Z6272,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z7332 u88 88),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z547,(R (R Z4714 u56 56) u120 120),Z547,Z547⟩,⟨(R u60 Z1417 60),(R (R (R Z5594 u56 56) u91 91) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2316 109),(R Z6472 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,Z7492,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3688,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z945,(R (R Z4992 u91 91) u100 100),Z945,Z945⟩,⟨Z1606,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z4062,Z244,Z244⟩,⟨Z1098,Z5322,Z1098,Z1098⟩,⟨(R u34 Z1936 34),Z6106,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7077 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4442,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1311,Z5475,Z1311,Z1311⟩,⟨(R Z2185 u108 108),(R (R Z6318 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3158,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u44 Z580 44),Z4799,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1451,Z5645,Z1451,Z1451⟩,⟨(R u45 Z2334 45),Z6524,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3462,(R Z7565 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,(R (R Z5025 u56 56) u120 120),Z989,Z989⟩,⟨(R u34 Z1723 34),Z5974,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2605 113),Z6848,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4226,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1143 u88 88),(R (R (R Z5359 u56 56) u91 91) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1984,Z6156,Z1984,Z1984⟩,⟨(R u60 Z2950 60),Z7167,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4506 u91 91),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1344,(R Z5509 u91 91),Z1344,Z1344⟩,⟨Z2232,Z6366,Z2232,Z2232⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7431 u16 16) u80 80) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4828 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5688 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),Z6606,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3506,(R Z7631 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z158,Z3861,Z158,Z158⟩,⟨Z1005,Z5203,Z1005,Z1005⟩,⟨(R (R Z1814 u100 100) u103 103),Z6016,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2681,(R Z6877 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z331,Z4286,Z331,Z331⟩,⟨Z1172,Z5401,Z1172,Z1172⟩,⟨Z2034,Z6202,Z2034,Z2034⟩,⟨(R Z2993 u124 124),(R Z7229 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4602,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1370,(R (R (R Z5547 u56 56) u100 100) u120 120),Z1370,Z1370⟩,⟨(R u44 Z2255 44),Z6420,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3323,(R (R Z7466 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z773 u80 80),(R Z4876 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1500,Z5732,Z1500,Z1500⟩,⟨(R (R Z2487 u80 80) u108 108),Z6676,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3575,(R (R Z7686 u64 64) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3644,(R Z7842 u64 64),(R u65 Z31 65)⟩,⟨Z922,Z4957,Z922,Z922⟩,⟨(R u29 Z1556 29),(R (R (R Z5784 u56 56) u100 100) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3998,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1042,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1042,Z1042⟩,⟨Z1837,Z6060,Z1837,Z1837⟩,⟨(R Z2781 u120 120),Z7011,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z369,Z4370,Z369,Z369⟩,⟨(R Z1224 u56 56),(R Z5452 u91 91),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 Z2121 109),Z6284,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3056 60),Z7386,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z560,Z4744,Z560,Z560⟩,⟨Z1421,(R (R (R Z5613 u56 56) u100 100) u120 120),Z1421,Z1421⟩,⟨(R u109 Z2320 109),(R Z6482 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3395,(R Z7501 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,(R (R (R Z4998 u56 56) u91 91) u120 120),Z958,Z958⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5843 u56 56) u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),(R Z6805 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z262 14),Z4078,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1106,(R Z5332 u103 103),Z1106,Z1106⟩,⟨Z1948,Z6114,Z1948,Z1948⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4453 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1322,(R Z5482 u103 103),Z1322,Z1322⟩,⟨Z2189,(R (R Z6330 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7417 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z593,(R Z4805 u103 103),Z593,Z593⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5658 u91 91),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6572,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3467,(R Z7575 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,(R (R (R Z5032 u56 56) u103 103) u120 120),Z993,Z993⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z5982 u88 88),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2615 113),(R Z6855 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4246,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1147 u88 88),(R (R Z5374 u100 100) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1993,Z6170,Z1993,Z1993⟩,⟨(R u60 Z2958 60),(R (R Z7173 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z483,Z4526,Z483,Z483⟩,⟨Z1349,(R (R Z5517 u56 56) u120 120),Z1349,Z1349⟩,⟨(R Z2238 u108 108),Z6384,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7436 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4836,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1488 93),(R Z5696 u91 91),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2397 45),Z6616,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3536,(R Z7639 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z162,Z3874,Z162,Z162⟩,⟨Z1009,(R Z5227 u103 103),Z1009,Z1009⟩,⟨(R u34 Z1821 34),Z6024,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2713 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z343,(R (R Z4300 u56 56) u120 120),Z343,Z343⟩,⟨(R Z1196 u88 88),(R (R Z5413 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2041,Z6216,Z2041,Z2041⟩,⟨Z2997,(R Z7271 u64 64),Z2997,Z2997⟩⟩,⟨⟨Z519,Z4614,Z519,Z519⟩,⟨Z1377,(R Z5560 u103 103),Z1377,Z1377⟩,⟨(R u44 Z2260 44),Z6434,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3333,(R (R Z7477 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4890 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1504 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),Z6694,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3594,Z7720,Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31112 ok31112)
