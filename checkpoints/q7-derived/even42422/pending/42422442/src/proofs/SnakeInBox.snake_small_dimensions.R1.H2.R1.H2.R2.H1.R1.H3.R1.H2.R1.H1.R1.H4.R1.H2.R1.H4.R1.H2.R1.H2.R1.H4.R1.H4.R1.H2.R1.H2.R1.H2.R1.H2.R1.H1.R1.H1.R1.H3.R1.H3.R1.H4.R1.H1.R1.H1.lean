import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s42522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 135251071254566) (lf 57349)) (node (lf 10478164980977407000588) (lf 963875879145463872) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 1080949679992766492) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 1044920335634071572) (lf 1925351) (lf 1925351))) (node (node (lf 13356032135) (lf 3424633) (lf 8781695104366632828964) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 756691608480841758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 6641611585233067819048) (lf 15503909063) (lf 15503909063)) (node (lf 132506789159081) (lf 140750642962500) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1171471) (lf 1008889885857701912) (lf 1071986461069115472) (lf 1171471)) (node (lf 1062944631225090188) (lf 5829873772398985314328) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122059348295822) (lf 8855446056262632734764) (lf 122059348295822) (lf 122059348295822)) (node (lf 16577880275) (lf 8707754990291166740488) (lf 16577880275) (lf 16577880275))) (node (node (lf 810733705035423876) (lf 783720904101576748) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9002857884217955877012) (lf 1080947480969510936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778323) (lf 8855446071655795523656) (lf 778323) (lf 778323)) (node (lf 3162383) (lf 9002749779680795328532) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3244369) (lf 129755526299716) (lf 1204363)) (node (lf 855771350710796430) (lf 13086916684) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516143) (lf 7379472335485979164702) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 13154607172) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432581) (lf 107212853870620) (lf 8781532985775163473976) (lf 84122371432581)) (node (lf 57728185999397) (lf 92368641032232) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532526851584983048) (lf 7896071247040891846696) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 62129722466349) (lf 127557845606504) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911371) (lf 85767007789084) (lf 96217938911371) (lf 96217938911371)) (node (lf 855780147877691534) (lf 711652309108768792) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134419) (lf 95663149383726) (lf 14430134419) (lf 14430134419)) (node (lf 7986913385) (lf 82472767504396) (lf 7986913385) (lf 7986913385))) (node (node (lf 87421443301511) (lf 1008900880973791267) (lf 87421443301511) (lf 87421443301511)) (node (lf 1107989974287270054) (lf 6420223628153316507676) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6510321749) (lf 828747552714588168) (lf 6510321749) (lf 6510321749)) (node (lf 3473693) (lf 140747421122580) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 16375513168) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 1008923970718318659) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441906360) (lf 810734799445983262) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449944167) (lf 118758262923300) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 10939924556) (lf 9002902928456405270596) (lf 1138699)) (node (lf 828755251310133384) (lf 900815592649981998) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044953874296258696) (lf 7084333445201925619756) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175194347) (lf 101164197019656) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422740499) (lf 864777994168983582) (lf 3422740499) (lf 3422740499)) (node (lf 1369129474180087848) (lf 7084324427007554584600) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 12617996332616565440534) (lf 900818886621462580) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140753327849660) (lf 972885281047347212) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 31337759301653) (lf 95663149309998) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622761) (lf 8264916049926136627228) (lf 12416622761) (lf 12416622761)) (node (lf 15101321431) (lf 828747552983023628) (lf 15101321431) (lf 15101321431)) (node (lf 3227943) (lf 7305658333195195957270) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 135255903092846) (lf 4764803079)) (node (lf 8412490009117514285188) (lf 83572548075544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 1008893184392658974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 1107976778201088038) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 774702701744513048) (lf 118760544010310) (lf 42334217805837)) (node (lf 1417261) (lf 1008911879311720512) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 7896071249239915102252) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584161873) (lf 7305658325498614562824) (lf 7584161873) (lf 7584161873))) (node (node (lf 46732801187861) (lf 1080971123556745246) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 7896017195049270280216) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 8265042170506912530496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 135249460641806) (lf 3260675) (lf 3260675))) (node (node (lf 828746454143238280) (lf 963869282075697204) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548467) (lf 8855247889082935050268) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942040) (lf 882790748645785614) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359035) (lf 11006509092) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 12348686392) (lf 155655)) (node (lf 103914386137229) (lf 1008913531800387648) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581245) (lf 6346436652957855711262) (lf 1581245) (lf 1581245)) (node (lf 1990891) (lf 738675561106538518) (lf 1990891) (lf 1990891))) (node (node (lf 9740061028098481635332) (lf 3219847) (lf 882796791798988838) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 864777999537930270) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 7895990182247599030312) (lf 44535120453701) (lf 44535120453701)) (node (lf 1049465172316979368) (lf 1071965573368102982) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1215997189164187654) (lf 756694358065217564) (lf 1099008065946943596) (lf 1215997189164187654)) (node (lf 1433647) (lf 7379400274593406222360) (lf 1433647) (lf 1433647)) (node (lf 1071978770662473870) (lf 810743596075876398) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7852679253) (lf 1062924286098538504) (lf 7852679253) (lf 7852679253))) (node (node (lf 17044108140551) (lf 810742495423397932) (lf 17044108140551) (lf 17044108140551)) (node (lf 16577405107) (lf 6198817663272125448220) (lf 16577405107) (lf 16577405107)) (node (lf 1827037) (lf 1008923970718318668) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 828743700665794580) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3473749) (lf 13288210502) (lf 1597587)) (node (lf 8191210140077751713934) (lf 123156241842252) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 8264916051025648255006) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 1269840) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370117) (lf 94568939913260) (lf 972886383511781432) (lf 110511187370117)) (node (lf 7046766601) (lf 1080956279210246184) (lf 7046766601) (lf 7046766601)) (node (lf 128106595147973) (lf 7896107275837910876200) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175177963) (lf 1071984265065775208) (lf 16175177963) (lf 16175177963))) (node (node (lf 10671480967) (lf 963856087936163868) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176664227982) (lf 8855148807692109463576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 963865983540953134) (lf 51132995510293) (lf 51132995510293)) (node (lf 206716105818216) (lf 107761535320076) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 118207768879239) (lf 1080958476085649452) (lf 118207768879239) (lf 118207768879239)) (node (lf 1107989973884518550) (lf 756690504405811228) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6241820701) (lf 118757658787848) (lf 6241820701) (lf 6241820701)) (node (lf 3408159) (lf 101165136543766) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 15839461484) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 1080987066810892384) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 7379562407478526738462) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 1098968479434702884) (lf 7986864231) (lf 7986864231))) (node (node (lf 2885804043) (lf 13087408212) (lf 1062957271447371844) (lf 2885804043)) (node (lf 1044936279962468488) (lf 1008901983707070510) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5167996939) (lf 7895990184446622285868) (lf 5167996939) (lf 5167996939)) (node (lf 16175194287) (lf 14496628744) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 900806791724818462) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 8264916047727113371672) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 963869282075770932) (lf 119311441748119) (lf 119311441748119)) (node (lf 210014103650366) (lf 1044912086343876620) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1261038683667218452) (lf 1008901980485435427) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12416524441) (lf 7379481341585722294300) (lf 12416524441) (lf 12416524441)) (node (lf 14967038111) (lf 118757658820620) (lf 14967038111) (lf 14967038111)) (node (lf 3457327) (lf 891795194960723990) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3309933) (lf 6789149506826970382372) (lf 2617434119)) (node (lf 10846892702916925472774) (lf 711654512695427100) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1026930679425286276) (lf 8265105202209998159902) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 101165472284728) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743115) (lf 878297595049787416) (lf 1107994367903793222) (lf 95117487743115)) (node (lf 7315234853) (lf 1008916277358231624) (lf 7315234853) (lf 7315234853)) (node (lf 100344827885064449117683724) (lf 7896107278036934131756) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419363561) (lf 7231952413996934955016) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 86321931657363) (lf 864783498371137576) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973740197) (lf 864774696439644184) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509769) (lf 1008911876090331200) (lf 123709622509769) (lf 123709622509769)) (node (lf 3482023) (lf 118756785913870) (lf 3482023) (lf 3482023))) (node (node (lf 972878684850667656) (lf 1080962877555081268) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564843) (lf 7896071240443822080028) (lf 1564843) (lf 1564843)) (node (lf 843877) (lf 1044920335231418382) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 130852890460196) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 130854232637496) (lf 1106053)) (node (lf 990895282651873428) (lf 109964249628744) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 7379454321087469649950) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 891797948437413910) (lf 1990819) (lf 1990819))) (node (node (lf 9740205152083657170950) (lf 3408255) (lf 1044926379995037734) (lf 9740205152083657170950)) (node (lf 7046766631) (lf 963857191340261406) (lf 7046766631) (lf 7046766631)) (node (lf 44535120453641) (lf 810740297004122152) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960491) (lf 14496170011) (lf 7449960491) (lf 7449960491))) (node (node (lf 96216999387275) (lf 783715955829489692) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049810447) (lf 8264843990133075312664) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192777) (lf 7379562416274619760686) (lf 62128917192777) (lf 62128917192777)) (node (lf 134706416615604) (lf 140746615816200) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47830836371463) (lf 900814488306475052) (lf 47830836371463) (lf 47830836371463)) (node (lf 12416508055) (lf 7084261378811794538524) (lf 12416508055) (lf 12416508055)) (node (lf 1827027) (lf 1080981565829988436) (lf 1827027) (lf 1827027)) (node (lf 3375385) (lf 8560172037099036901396) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 130855172161606) (lf 1409359877)) (node (lf 417827) (lf 131948912148547) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 7379481342685233922078) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 15838961772) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261177481) (lf 95667175841838) (lf 1062950674377605176) (lf 110512261177481)) (node (lf 128104447402149) (lf 900814493138354220) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 963862685006004264) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057823917) (lf 140753461534830) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 79724190736521) (lf 1080953531236483100) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583686701) (lf 7084306412609045069848) (lf 7583686701) (lf 7583686701)) (node (lf 12544308438262509879316) (lf 8855401021365870575662) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248985325) (lf 129751768203276) (lf 17248985325) (lf 17248985325))) (node (node (lf 14429642899) (lf 864786790262095907) (lf 14429642899) (lf 14429642899)) (node (lf 31339638497305) (lf 8855193845887406506012) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810589) (lf 1098963530357309448) (lf 1810589) (lf 1810589)) (node (lf 3178789) (lf 129752439291926) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 2097368) (lf 11074183301)) (node (lf 99517145063557) (lf 711652313672171544) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 8265006123018195828766) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 882796796832153638) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 123158389719136) (lf 140750642348100) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 98965710864436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 810742496027377708) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 134149546344456) (lf 1974385) (lf 1974385))) (node (node (lf 15944596496403) (lf 107212987531294) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308936883) (lf 7379481339386699038744) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 1008905279020630068) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248821441) (lf 1062968268711362572) (lf 17248821441) (lf 17248821441))) (node (node (lf 84122774184073) (lf 1080959579020197934) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288604825) (lf 8264925057125391384604) (lf 106115288604825) (lf 106115288604825)) (node (lf 1585320401457348688) (lf 1098963530625744908) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309873) (lf 1098960780235767830) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 7231952429390097743908) (lf 10134560903)) (node (lf 11745435815) (lf 810733704497758236) (lf 11745435815) (lf 11745435815)) (node (lf 12027664485213765386246) (lf 6641602578033813061672) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047028777) (lf 891820488761327684) (lf 7047028777) (lf 7047028777))) (node (node (lf 95118293082253) (lf 878307490654584856) (lf 8707908146763358076998) (lf 95118293082253)) (node (lf 130303739125925) (lf 123154966773836) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681671) (lf 963864884029259820) (lf 16040681671) (lf 16040681671)) (node (lf 140753663541484) (lf 8560117987306438590472) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99516339658901) (lf 92369916166184) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 8855301930079440338968) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866687688) (lf 1080969471202066496) (lf 123159866687688) (lf 123159866687688)) (node (lf 3178761) (lf 9932767252) (lf 3178761) (lf 3178761))) (node (node (lf 253979) (lf 900827140743299136) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 7896107269240841109532) (lf 1400987) (lf 1400987)) (node (lf 876647) (lf 10403086356) (lf 876647) (lf 876647)) (node (lf 3506497) (lf 101166210285606) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 108864805060676) (lf 1597573)) (node (lf 10551960965571011592206) (lf 1008916280780783688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 8855193846986918133790) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 11007123492) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499207) (lf 3539327) (lf 7305793459875714990136) (lf 110510650499207)) (node (lf 3825541157) (lf 783718703803252776) (lf 3825541157) (lf 3825541157)) (node (lf 57729259970569) (lf 8855247895680004816936) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 130852286480464) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 864776894858919964) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971431) (lf 6420178589958019465240) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078755400) (lf 8265006131814288850990) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 974935) (lf 8707908112678497615880) (lf 974935) (lf 974935))) (node (node (lf 10256777031044749778950) (lf 107213927055404) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819161239) (lf 7895918118056491204636) (lf 12819161239) (lf 12819161239)) (node (lf 1728667) (lf 698139315229851656) (lf 1728667) (lf 1728667)) (node (lf 3522841) (lf 1044916484390387732) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 1769552) (lf 2483134469)) (node (lf 1466531) (lf 123151745450019) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 8264925058224903012382) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 747687708499165220) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454313395251101828) (lf 107215269789760) (lf 8707908139066776682552) (lf 7379454313395251101828)) (node (lf 101716168319113) (lf 1008900884195442732) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906121) (lf 8265105207707556298792) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 6124994647185017716744) (lf 1957999) (lf 1957999))) (node (node (lf 9731948680) (lf 878294296917508126) (lf 9731948680) (lf 9731948680)) (node (lf 4362444841) (lf 8264898033328603856920) (lf 4362444841) (lf 4362444841)) (node (lf 47834326425623) (lf 864790090139303988) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248919741) (lf 7231862344203410636812) (lf 17248919741) (lf 17248919741))) (node (node (lf 14429642887) (lf 900815587818102830) (lf 14429642887) (lf 14429642887)) (node (lf 4362543145) (lf 7379472334386467536924) (lf 4362543145) (lf 4362543145)) (node (lf 6510338079) (lf 698140415009931276) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 6125057705276382412822) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3178857) (lf 17181769832) (lf 1105927)) (node (lf 125906229502117) (lf 810731505474502680) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128261) (lf 8265042151815214858270) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257863) (lf 1044926383417786406) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957888523) (lf 734172511369134104) (lf 140751985475652) (lf 24740957888523)) (node (lf 11745452171) (lf 900825488254632000) (lf 11745452171) (lf 11745452171)) (node (lf 59928551710733) (lf 8855247897879028072492) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211049) (lf 7231862342004387381256) (lf 7584211049) (lf 7584211049))) (node (node (lf 29139004497941) (lf 963877533244899358) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 8264925054926368129048) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 8855446060660679245876) (lf 122609976533143) (lf 122609976533143)) (node (lf 3187075) (lf 107761669537806) (lf 3187075) (lf 3187075))) (node (node (lf 101715094446217) (lf 900818886352986164) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 810733699934355484) (lf 516147) (lf 516147)) (node (lf 193520556802128) (lf 10403037198) (lf 193520556802128) (lf 193520556802128)) (node (lf 3391797) (lf 91270471270436) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 8560172045895129923620) (lf 11208351879)) (node (lf 15503532199) (lf 85771571331100) (lf 15503532199) (lf 15503532199)) (node (lf 14430052551) (lf 774711500521963560) (lf 14430052551) (lf 14430052551)) (node (lf 128108608430249) (lf 1062957274601717828) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 774698310208405636) (lf 83567984533528) (lf 17181638736) (lf 774698310208405636)) (node (lf 130303739076749) (lf 131951059927124) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907023) (lf 1008900880974118956) (lf 14966907023) (lf 14966907023)) (node (lf 7986913395) (lf 9002893888271801679880) (lf 7986913395) (lf 7986913395))) (node (node (lf 702645114753925252) (lf 1008898681950724136) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 6936804533563976614036) (lf 963853888912982040) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159866572952) (lf 109956800544840) (lf 123159866572952) (lf 123159866572952)) (node (lf 3326217) (lf 135249863294996) (lf 3326217) (lf 3326217))) (node (node (lf 1269899) (lf 105564055699520) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 963856087936237596) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 882790749048438804) (lf 1925349) (lf 1925349)) (node (lf 3195205) (lf 14496874534) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 17181229094) (lf 90117)) (node (lf 10478164998020038606868) (lf 963877535526600768) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 8265105201110486532124) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 1071941933398343700) (lf 1990887) (lf 1990887))) (node (node (lf 1122313) (lf 3449251) (lf 7231952430489609371686) (lf 1122313)) (node (lf 1384489) (lf 774706006990356510) (lf 1384489) (lf 1384489)) (node (lf 14430036103) (lf 7084333443002902364200) (lf 14430036103) (lf 14430036103)) (node (lf 1080992019110461640) (lf 108862053679174) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 25840603750411) (lf 1008913529116033048) (lf 1099008059235991632) (lf 25840603750411)) (node (lf 1062952877763674252) (lf 6346382606463792283672) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130855441318030) (lf 7084360467899201519662) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577880243) (lf 9002902895471056437256) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 878297596391964716) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 8265105198911463276568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778315) (lf 117653516222540) (lf 778315) (lf 778315)) (node (lf 3211535) (lf 747678907372978196) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3375445) (lf 134153572876356) (lf 1335435)) (node (lf 999886538786652302) (lf 117653516156963) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516127) (lf 774706002426953758) (lf 516127) (lf 516127)) (node (lf 7852564549) (lf 13288128539) (lf 7852564549) (lf 7852564549))) (node (node (lf 92918464454789) (lf 107212988088350) (lf 9002893914660080746552) (lf 92918464454789)) (node (lf 57727112224777) (lf 92368641097768) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532530700077023240) (lf 8265006128515753967656) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13429734148749317144652) (lf 130856380489838) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671480971) (lf 107212853313564) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176664260774) (lf 711652309645639704) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309182611) (lf 963865983540887598) (lf 16309182611) (lf 16309182611)) (node (lf 7986913337) (lf 90169349013516) (lf 7986913337) (lf 7986913337))) (node (node (lf 10671562903) (lf 1008900885470511148) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974287270038) (lf 6641584557038233780252) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510321741) (lf 882790748243132424) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 140751985082388) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 16509747280) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 1008923977362178134) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 7896017198347805163550) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 1044925283906158628) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 9664299075) (lf 1153030369411907652) (lf 1006739467)) (node (lf 1044936279962468516) (lf 95667175915566) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044953874296242312) (lf 7379481350381815316524) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507192090799) (lf 107761266884616) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 864780749256523806) (lf 10134659219) (lf 10134659219)) (node (lf 1369155862459154472) (lf 7379472332187444281368) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 12618104422856248672278) (lf 8265042163909842763828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 134156258083004) (lf 8707745985290935238668) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 31337759301641) (lf 963865983540641827) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622745) (lf 8855211860285916020764) (lf 12416622745) (lf 12416622745)) (node (lf 1843423) (lf 882790748511567884) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 747680006884605974) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543626759) (lf 3178861) (lf 17181818990) (lf 1543626759)) (node (lf 8412526037914533249156) (lf 963853892805378072) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125357748953282) (lf 1080950779504328734) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577781959) (lf 140748629696550) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797121270128132100) (lf 774708756306296856) (lf 1062958370958999622) (lf 9887797121270128132100)) (node (lf 3020251149) (lf 1080969473349779520) (lf 3020251149) (lf 3020251149)) (node (lf 59928551661581) (lf 8265006130714777223212) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312605488510992464) (lf 747672310303211528) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46732801122309) (lf 774711505823563816) (lf 46732801122309) (lf 46732801122309)) (node (lf 93089501971846011145191444) (lf 8264952076524132401176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076770979996205891734) (lf 8855337980866691924032) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293443) (lf 17181032462) (lf 3293443) (lf 3293443))) (node (node (lf 972861642219094152) (lf 1008905279020367907) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548459) (lf 7379562406379015110684) (lf 1548459) (lf 1548459)) (node (lf 140752589668572) (lf 891797947900542990) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391803) (lf 14496858148) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 14497022008) (lf 548871)) (node (lf 121506572181645) (lf 1080969474624847936) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 6420223629252828135454) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 747682760361295894) (lf 1925315) (lf 1925315))) (node (node (lf 9740205143286557491204) (lf 3416479) (lf 972885282792177702) (lf 9740205143286557491204)) (node (lf 57727112241189) (lf 900806796556959774) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 8264925063722461151272) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110232232) (lf 1098987171132375110) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1215997190170861578) (lf 878294296783290396) (lf 8781713156148537688168) (lf 1215997190170861578)) (node (lf 3154436111) (lf 702645109854011416) (lf 3154436111) (lf 3154436111)) (node (lf 53331750395977) (lf 7896017207143898185774) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852433461) (lf 1071931485487497224) (lf 7852433461) (lf 7852433461))) (node (node (lf 47830836387863) (lf 864785690750451747) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819308711) (lf 6346391615862070296604) (lf 12819308711) (lf 12819308711)) (node (lf 1810643) (lf 1080981565829988428) (lf 1810643) (lf 1810643)) (node (lf 3162391) (lf 8781478922788425629716) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 14497136710) (lf 7158066364012550996100)) (node (lf 303139) (lf 123151745384515) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 8855211861385427648542) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 1769499) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261111941) (lf 94567664214060) (lf 8560181064089500958776) (lf 110512261111941)) (node (lf 57728185999369) (lf 783720902826508332) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 8265042157312772997160) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873069) (lf 1071986464089030764) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222791) (lf 1008895937198424092) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 6346436649659320827928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 1008901980485746734) (lf 64327135043605) (lf 64327135043605)) (node (lf 206716105818168) (lf 108861046964236) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 14429659287) (lf 1080971124496269356) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 756690504942682140) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 1044920334828765192) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 107762206408726) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 15973679214) (lf 10000375941)) (node (lf 99517413531813) (lf 1080987063388209219) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 864777994974527518) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 1107975678689460260) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 117660831580246) (lf 1071964470836330564) (lf 9597722763)) (node (lf 1044936279962452104) (lf 1080959577745129518) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1925323) (lf 8264925065921484406828) (lf 1925323) (lf 1925323)) (node (lf 16040943791) (lf 127552476479496) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 900806791725080606) (lf 14161207443) (lf 14161207443)) (node (lf 11289920812058490978322) (lf 8855211858086892765208) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 122610110881991) (lf 1008905279020564532) (lf 122610110881991) (lf 122610110881991)) (node (lf 1720439936224313406) (lf 1062926485121794060) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10330428896601853558792) (lf 1008901980485607470) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703145) (lf 783712102170083356) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826975) (lf 1044920335097200652) (lf 1826975) (lf 1826975)) (node (lf 3178801) (lf 118757322784790) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764917767) (lf 3342701) (lf 972868789983297572) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 756690508969213980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125357547602052) (lf 8855401012569777553438) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 118759605100600) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049483) (lf 810737553325326360) (lf 140750776565830) (lf 95118293049483)) (node (lf 7315234829) (lf 1080973871396290632) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947084) (lf 8265042159511796252716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419347177) (lf 7305739390291907379208) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516071190675) (lf 878307491728326696) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 864774696976515096) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709622509721) (lf 1080969471202000960) (lf 123709622509721) (lf 123709622509721)) (node (lf 3514795) (lf 90169885884436) (lf 3514795) (lf 3514795))) (node (node (lf 972878684850651272) (lf 1080962874132160564) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564827) (lf 8265006121918684200988) (lf 1564827) (lf 1564827)) (node (lf 876645) (lf 1071941932995690510) (lf 876645) (lf 876645)) (node (lf 3375425) (lf 134151425392676) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 134152767569976) (lf 1138821)) (node (lf 990895282651873420) (lf 109956800512067) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548461) (lf 756691603917439006) (lf 1548461) (lf 1548461)) (node (lf 8929278100447367282850) (lf 85222218137622) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205152083657170948) (lf 3441023) (lf 1062940778772955174) (lf 9740205152083657170948)) (node (lf 31338833174537) (lf 1008893187614048286) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 810740297540993064) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 14496784464) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 783712101566103580) (lf 9731956875) (lf 9731956875)) (node (lf 61026049777679) (lf 8855139800492854706200) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791060552) (lf 864786791067549742) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2023543) (lf 1044953869933412360) (lf 2023543) (lf 2023543))) (node (node (lf 10256524826167014998022) (lf 900827139401121836) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16577405095) (lf 7379409283991684235292) (lf 16577405095) (lf 16577405095)) (node (lf 1827019) (lf 1080987063388209236) (lf 1827019) (lf 1827019)) (node (lf 3408153) (lf 891794095449096212) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 134153707094086) (lf 2483101701)) (node (lf 1351843) (lf 131954482479180) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 783713201681711134) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 15973179502) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261243017) (lf 107214061830190) (lf 1071957873766563896) (lf 110512261243017)) (node (lf 101716168335497) (lf 94567664287788) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 1008898681950797864) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175177901) (lf 630578719991365640) (lf 16175177901) (lf 16175177901))) (node (node (lf 79724123619464) (lf 1080949679992627228) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362461225) (lf 7379454317788934766616) (lf 4362461225) (lf 4362461225)) (node (lf 12544308434414017740820) (lf 8855446057362144362542) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17248985309) (lf 134149814779916) (lf 17248985309) (lf 17248985309))) (node (node (lf 10671546503) (lf 864786796906020910) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 6420241642551826022428) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 140747891343368) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 134150485868566) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 129757942218856) (lf 13221666949)) (node (lf 125906229469349) (lf 756688309945958424) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 8855301933377975222302) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 891803996086911014) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 131951059927075) (lf 1044953873959944260) (lf 13624270987)) (node (lf 11745468587) (lf 963869285968166964) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 810742496564248620) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856946281) (lf 135249057988616) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004465171) (lf 86867056287774) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466515) (lf 783709903146827800) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 1080962874132299828) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303419248833) (lf 8707908114877520871436) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 119307280507029) (lf 1080971124630487086) (lf 119307280507029) (lf 119307280507029)) (node (lf 864792845361676440) (lf 8855220867485170778140) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 193520556818524) (lf 1107970729880502284) (lf 193520556818524) (lf 193520556818524)) (node (lf 3162419) (lf 140747555340310) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3309935) (lf 8560118002699601379364) (lf 11208302727)) (node (lf 96218610196615) (lf 864776900026302492) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736542807803314182) (lf 7084324435803647606824) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807456308923179341512744) (lf 107762542051396) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95118293049477) (lf 900803493190197272) (lf 127557845188688) (lf 95118293049477)) (node (lf 130303739125901) (lf 131951059927116) (lf 130303739125901) (lf 130303739125901)) (node (lf 13624729743) (lf 1008900880974053420) (lf 13624729743) (lf 13624729743)) (node (lf 140753663541480) (lf 882780299124572168) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 99516071190661) (lf 92364614426664) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025317) (lf 900803493458673688) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159866687640) (lf 8265105220901695832128) (lf 123159866687640) (lf 123159866687640)) (node (lf 3211529) (lf 14496727060) (lf 3211529) (lf 3211529))) (node (node (lf 1286299) (lf 105564055633984) (lf 1286299) (lf 1286299)) (node (lf 855787295240175770) (lf 8265042150715703230492) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 876611) (lf 738675560972320788) (lf 876611) (lf 876611)) (node (lf 3522881) (lf 107763280150566) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 13153992772) (lf 1204359)) (node (lf 10551960982613777399830) (lf 1080973874818842696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 6420241643651337650206) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 11141341222) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325703) (lf 89620399390744) (lf 882806687403638840) (lf 92919001325703)) (node (lf 2751766537) (lf 810740301567524904) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874249) (lf 7379562412976084877352) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 134150821412944) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938927759) (lf 878307490923020316) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971407) (lf 6641539518842936737816) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 8855301942174068244526) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 1153049057083326472) (lf 16577880279) (lf 16577880279))) (node (node (lf 87421443301523) (lf 94563637682220) (lf 87421443301523) (lf 87421443301523)) (node (lf 16577454231) (lf 8264852999531353325596) (lf 16577454231) (lf 16577454231)) (node (lf 1663131) (lf 10402988040) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 1062930883168305172) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 15570108496) (lf 4630618117)) (node (lf 1351717) (lf 123151745450051) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 8855220868584682405918) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 828752501791981604) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793297612932) (lf 109960827043907) (lf 891820483728162884) (lf 7379454317793297612932)) (node (lf 128105521160357) (lf 1080958478233501740) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874296258756) (lf 8855401018067335692328) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584210991) (lf 7305586267904576503816) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731932296) (lf 774708756708950046) (lf 9731932296) (lf 9731932296)) (node (lf 7583670313) (lf 8855193843688383250456) (lf 7583670313) (lf 7583670313)) (node (lf 52232641372183) (lf 7896071253637961613364) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443613405) (lf 7231952416195958210572) (lf 16443613405) (lf 16443613405))) (node (node (lf 7895918115861830975622) (lf 900827139535339566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 774704902915325980) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 10403020812) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 7305649325995941199894) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 130857722298476) (lf 1006706695)) (node (lf 125905692565637) (lf 864774701003046936) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 8855337962174994251806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257831) (lf 1062940781927301158) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932939) (lf 702645109250031640) (lf 8707908145663846449220) (lf 42333143932939)) (node (lf 15772016811) (lf 105562780565568) (lf 15772016811) (lf 15772016811)) (node (lf 51132727140421) (lf 7379562415175108132908) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211025) (lf 972867688592605192) (lf 7584211025) (lf 7584211025))) (node (node (lf 46731190542357) (lf 1008893184392585246) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579221) (lf 8855220865286147522584) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 900825483691229248) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 9530114062) (lf 3195139) (lf 3195139))) (node (node (lf 119307280490633) (lf 98961147199523) (lf 119307280490633) (lf 119307280490633)) (node (lf 516123) (lf 810733700471226396) (lf 516123) (lf 516123)) (node (lf 141302345490649) (lf 738675560569667598) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424565) (lf 101166076067876) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 8707745998485074772004) (lf 13355835527)) (node (lf 11745419399) (lf 963856091828633628) (lf 11745419399) (lf 11745419399)) (node (lf 15503794375) (lf 7895981175048344272936) (lf 15503794375) (lf 15503794375)) (node (lf 132506789388489) (lf 1071964473856475204) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 774704907479523466) (lf 83568521404440) (lf 1062977062656868432) (lf 774704907479523466)) (node (lf 130304812884109) (lf 1008923973939626070) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040648847) (lf 1080958476085788716) (lf 16040648847) (lf 16040648847)) (node (lf 16577896691) (lf 1153029265873731592) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733705035423890) (lf 1008913530189774888) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9002857885867424759972) (lf 1008889885857775640) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778333) (lf 1080973869248512072) (lf 778333) (lf 778333)) (node (lf 3178765) (lf 17181081620) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 105558753960000) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 1008892084881031196) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 891797948303196180) (lf 1990885) (lf 1990885)) (node (lf 3227973) (lf 127554489745446) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 107764488110136) (lf 548869)) (node (lf 10478164998020038606860) (lf 1008911880586788928) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 8855401011470265925660) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 1107970730417373204) (lf 1892547) (lf 1892547))) (node (node (lf 40133852209159) (lf 3539321) (lf 972878685722312742) (lf 40133852209159)) (node (lf 2751782949) (lf 783713206245113886) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 7379481348182792060968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461608) (lf 1044943975603830854) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 25840603750407) (lf 1080953530968047640) (lf 140753326932048) (lf 25840603750407)) (node (lf 8707709974640019669132) (lf 6420169582758764707864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783528078) (lf 7379508373079091216430) (lf 130856783528078) (lf 130856783528078)) (node (lf 1108019665060905138) (lf 1153030365385375752) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 17044108140563) (lf 810742494416699427) (lf 17044108140563) (lf 17044108140563)) (node (lf 12416606375) (lf 8855401009271242670104) (lf 12416606375) (lf 12416606375)) (node (lf 680011) (lf 123151745450060) (lf 680011) (lf 680011)) (node (lf 3244303) (lf 8560036929110215540756) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3391829) (lf 135253084520516) (lf 1597579)) (node (lf 999903581552459926) (lf 117653516156995) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581247) (lf 774706002963824670) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 13288824902) (lf 7852564517) (lf 7852564517))) (node (node (lf 110510650499205) (lf 92369916657704) (lf 1153029269094957112) (lf 110510650499205)) (node (lf 3825541129) (lf 963862688898400296) (lf 3825541129) (lf 3825541129)) (node (lf 12101532530700077006856) (lf 8855301938875533361192) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 13429734148749317144620) (lf 135254427000950) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745222795) (lf 89620667334684) (lf 11745222795) (lf 11745222795)) (node (lf 1071952929991475342) (lf 7895918115857467949080) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1089988771729391762) (lf 1008901980485681198) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986815033) (lf 91268860657676) (lf 7986815033) (lf 7986815033))) (node (node (lf 118208171548823) (lf 1008913530458210348) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107986675349635222) (lf 7084306414808068325404) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510321693) (lf 891797947497889800) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 1153049057888632852) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 2097232) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 1080981571400237142) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 8264952079822667284510) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1062939682415673380) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 13087408204) (lf 118760409792580) (lf 2885787659)) (node (lf 1044928033423917192) (lf 95667175981102) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 783720898263105580) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 108860778528776) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 864777994370547742) (lf 12013707411) (lf 12013707411)) (node (lf 1369155863667130412) (lf 774702703892070424) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 103367511432038389123694614) (lf 8855337974269622157364) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 210014640652382) (lf 891789697402585100) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 31337759285257) (lf 963865983540813870) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526441) (lf 6641611578635998052380) (lf 12953526441) (lf 12953526441)) (node (lf 15101321375) (lf 891797947766325260) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 7231952421693516349462) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3195245) (lf 135256305746036) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 1008889889079164952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 109964384813188) (lf 1008893184392724510) (lf 109964384813188) (lf 109964384813188)) (node (lf 16577781927) (lf 882806692436803640) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797121271134789636) (lf 783709901133471768) (lf 1071965570347958342) (lf 9887797121271134789636)) (node (lf 7315234859) (lf 109960827076680) (lf 7315234859) (lf 7315234859)) (node (lf 100344827939109294114947140) (lf 8855301941074556616748) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507192107241) (lf 972868788104249352) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 83417800140907063963435012) (lf 878296496611885096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337364) (lf 8855247886883911794712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 105558754033728) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 1153012773601722382) (lf 3350935) (lf 3350935))) (node (node (lf 972878684850667668) (lf 1008905279020490804) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548443) (lf 864776895462899740) (lf 1548443) (lf 1548443)) (node (lf 140752589668568) (lf 85221681266702) (lf 140752589668568) (lf 140752589668568)) (node (lf 3506491) (lf 127554355527716) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3375433) (lf 127555697705016) (lf 548883)) (node (lf 846763051944411276) (lf 1080969471201927232) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 6641584558137745408030) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 828747553654112278) (lf 1925283) (lf 1925283))) (node (node (lf 9740205152082650513412) (lf 3359103) (lf 891803991053746214) (lf 9740205152082650513412)) (node (lf 3825541159) (lf 86871082893342) (lf 3825541159) (lf 3825541159)) (node (lf 40136939708425) (lf 7084360464600666636328) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992018976014504) (lf 1107994370387132486) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1215997190170861574) (lf 774708756574732316) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7449468967) (lf 702645110390882328) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 8264952088618760306734) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443662517) (lf 1098953083654373384) (lf 16443662517) (lf 16443662517))) (node (node (lf 47830433718279) (lf 864785697394393132) (lf 47830433718279) (lf 47830433718279)) (node (lf 12819308695) (lf 6420178592157042720796) (lf 12819308695) (lf 12819308695)) (node (lf 1810635) (lf 1080987063388209228) (lf 1810635) (lf 1810635)) (node (lf 3211543) (lf 7305793440084505690132) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3539285) (lf 127556637229126) (lf 1089541)) (node (lf 319523) (lf 123158389325900) (lf 319523) (lf 319523)) (node (lf 1564831) (lf 6641611579735509680158) (lf 1564831) (lf 1564831)) (node (lf 15638241477) (lf 1769627) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001391241) (lf 107213927612460) (lf 8707755016679445807160) (lf 92919001391241)) (node (lf 101716168335525) (lf 810742500590780460) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906183) (lf 8855337967672552390696) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726061) (lf 1099009161364930670) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745353871) (lf 1008892084880957468) (lf 11745353871) (lf 11745353871)) (node (lf 3154485289) (lf 6420223625954293252120) (lf 3154485289) (lf 3154485289)) (node (lf 12544308438262509879364) (lf 1080959575597416494) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716105719864) (lf 9395896332) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 10671546515) (lf 810743593928343587) (lf 10671546515) (lf 10671546515)) (node (lf 35737953542169) (lf 7895963154052764991516) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843421) (lf 1062934733338279944) (lf 1843421) (lf 1843421)) (node (lf 3490079) (lf 10066984982) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 16376332404) (lf 11074117765)) (node (lf 95119098552453) (lf 1080987068958376032) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 864777995511398430) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 140748495478820) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 123154966773795) (lf 1098986069003206724) (lf 11476770955)) (node (lf 1400875) (lf 864790094165835828) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 7084360466799689891884) (lf 1663115) (lf 1663115)) (node (lf 16040911023) (lf 129751499767816) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 900827138461597726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482931) (lf 6641611576436974796824) (lf 1482931) (lf 1482931)) (node (lf 135804653084887) (lf 1080962874132234292) (lf 135804653084887) (lf 135804653084887)) (node (lf 17248952545) (lf 1071933684510752780) (lf 17248952545) (lf 17248952545))) (node (node (lf 1261038683667218440) (lf 1008913530592428078) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115288703129) (lf 783712102706954268) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843297) (lf 1062934733606715404) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 1044917583902015510) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4765048839) (lf 3162479) (lf 8560036937906308562980) (lf 4765048839)) (node (lf 10847144904496058220550) (lf 774704907478728732) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 8855446048566051340318) (lf 1630279) (lf 1630279)) (node (lf 7584161865) (lf 1044936279022436408) (lf 7584161865) (lf 7584161865))) (node (node (lf 86321394720901) (lf 864780748853870616) (lf 1044953874094161990) (lf 86321394720901)) (node (lf 59926403915789) (lf 9664364620) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 8855337969871575646252) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1153054011731837160) (lf 828737103596027912) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 99516339626131) (lf 900827139132686376) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702322573461) (lf 7896071238244798824472) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441666201) (lf 963875879145603136) (lf 119311441666201) (lf 119311441666201)) (node (lf 3547567) (lf 101165002326036) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 900825489529700416) (lf 1269787) (lf 1269787)) (node (lf 1466539) (lf 8855301932278463594524) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 1107970730014720014) (lf 942181) (lf 942181)) (node (lf 3408193) (lf 135250937036836) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 135252279214136) (lf 1204357)) (node (lf 8117414155484147122316) (lf 963880277192015939) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548445) (lf 7895963155152276619294) (lf 1548445) (lf 1548445)) (node (lf 1876069) (lf 1044920335768289302) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 3473791) (lf 1044953871946678310) (lf 84122371432583)) (node (lf 57728185999399) (lf 1080950781652107294) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 7896017203845363302440) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 127553751547984) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365063) (lf 878297595318222876) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943849737030778894) (lf 6198817661073102192664) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1513271052884082760) (lf 864786791604420654) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 974963) (lf 1062968268442927112) (lf 974963) (lf 974963))) (node (node (lf 10256777031044749778962) (lf 94568939356204) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 16577405079) (lf 711654508132024348) (lf 16577405079) (lf 16577405079)) (node (lf 1826971) (lf 8855446079352376918102) (lf 1826971) (lf 1826971)) (node (lf 3424537) (lf 8560181044298291658772) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 135253218738246) (lf 4630585349)) (node (lf 1368227) (lf 117653516222531) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 783713202218582046) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 16510050422) (lf 15906676901) (lf 15906676901))) (node (node (lf 6198790635083801870468) (lf 105562780467235) (lf 1098979471933440056) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 94567664353324) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502109321) (lf 1008898681950863400) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676909) (lf 81372987424776) (lf 15906676909) (lf 15906676909))) (node (node (lf 79724123619464) (lf 1080971123422527516) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583686697) (lf 756688305382555672) (lf 7583686697) (lf 7583686697)) (node (lf 12544308438262509764628) (lf 7379562419573154644020) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17248985277) (lf 135249326424076) (lf 17248985277) (lf 17248985277))) (node (node (lf 118208171532423) (lf 864786790463569966) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825639449) (lf 6641602571436743295004) (lf 3825639449) (lf 3825639449)) (node (lf 6510338135) (lf 698136016963354636) (lf 6510338135) (lf 6510338135)) (node (lf 3227941) (lf 135249997512726) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3228003) (lf 130857453863016) (lf 13221798021)) (node (lf 125905424130181) (lf 774702708455473176) (lf 125905424130181) (lf 125905424130181)) (node (lf 46734412161093) (lf 900806792530427934) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 91269867634726) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 131952335257712) (lf 1062968272469459012) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 1008905282241953844) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710789) (lf 7896017206044386557996) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211053) (lf 17180983304) (lf 7584211053) (lf 7584211053))) (node (node (lf 46731190509587) (lf 107212987596830) (lf 46731190509587) (lf 46731190509587)) (node (lf 1990835) (lf 783709903683698712) (lf 1990835) (lf 1990835)) (node (lf 135804250415255) (lf 8265105214304626065460) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303352131776) (lf 90169483231246) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 119307280507017) (lf 864790095440904244) (lf 119307280507017) (lf 119307280507017)) (node (lf 516157) (lf 7084360458003596869660) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 140747891376140) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195187) (lf 1153049058022850582) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355786375) (lf 3342703) (lf 8707691955289546227748) (lf 13355786375)) (node (lf 127005338443943) (lf 900805697045331996) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 7379472340983537303592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 118760410406980) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6346382602072256233604) (lf 900827138058944536) (lf 129756868477008) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 117657408553044) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040681615) (lf 1080958476085723180) (lf 16040681615) (lf 16040681615)) (node (lf 140753663525096) (lf 972885280778911752) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 99516339626117) (lf 107213658685480) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025301) (lf 8855337958876459368472) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311374549144) (lf 8855401031261475225664) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227913) (lf 129752305074196) (lf 3227913) (lf 3227913))) (node (node (lf 1302683) (lf 105558217089088) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 8855337961075482624028) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 747682760227078164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 108862791794726) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 14497120324) (lf 1335431)) (node (lf 10551960982613777399822) (lf 10939433036) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 532543) (lf 6641602572536254922782) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 12349300792) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187370119) (lf 107212585435160) (lf 8560172056890246201400) (lf 110511187370119)) (node (lf 7046766629) (lf 864783497096069160) (lf 7046766629) (lf 7046766629)) (node (lf 12101532530700077023300) (lf 864783492532666408) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1071986469458493610) (lf 135250333057104) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10671497359) (lf 900827138327379996) (lf 10671497359) (lf 10671497359)) (node (lf 131404458746023) (lf 7084261376612771282968) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839167571) (lf 900815588086579246) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 1153051256106614792) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893331) (lf 963864889196724268) (lf 10268893331) (lf 10268893331)) (node (lf 16577257623) (lf 8855148809891132719132) (lf 16577257623) (lf 16577257623)) (node (lf 999920077649821850) (lf 738675560167014408) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3391773) (lf 1098959680724140052) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 15838576720) (lf 2483200005)) (node (lf 29140078370853) (lf 123158389325908) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441922748) (lf 7084360459103108497438) (lf 140750441922748) (lf 140750441922748)) (node (lf 9003074085041038983332) (lf 882795697320525860) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454317793767399558) (lf 109964250185800) (lf 972886384317087812) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 810743600102408238) (lf 128104447385737) (lf 128104447385737)) (node (lf 972888033719779464) (lf 8855446054063609479208) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449927727) (lf 90169080578056) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 774706001822973982) (lf 1204243) (lf 1204243)) (node (lf 7583834157) (lf 6420241640352802766872) (lf 7583834157) (lf 7583834157)) (node (lf 65426780905495) (lf 8265006135112823734324) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753864851644) (lf 828739302619283468) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1253401) (lf 95668450983982) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 774704903452196892) (lf 3825541145) (lf 3825541145)) (node (lf 6376054815) (lf 738675560435449868) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 8560027923010472411158) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 3228009) (lf 135255768875116) (lf 1543577607)) (node (lf 6641602578041397330052) (lf 900803498022076440) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 86867056361502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 1071947981182058534) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888517) (lf 711652308504789016) (lf 8781695121958818873412) (lf 24740957888517)) (node (lf 15771984011) (lf 105562780631104) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162629) (lf 864785691555921964) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194665) (lf 8707601867903835865096) (lf 7584194665) (lf 7584194665))) (node (node (lf 46732801155093) (lf 1008913529518686238) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 7084360455804573614104) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 900825484228100160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3219847) (lf 14496677902) (lf 3219847) (lf 3219847))) (node (node (lf 119309428007061) (lf 98966985867316) (lf 119309428007061) (lf 119309428007061)) (node (lf 11584834534455200006170) (lf 7896017197248293535772) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 141302345474265) (lf 747682759824424974) (lf 141302345474265) (lf 141302345474265)) (node (lf 3506485) (lf 107763145932836) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 8560181053094384680996) (lf 11208417415)) (node (lf 15503581351) (lf 1008892088102420508) (lf 15503581351) (lf 15503581351)) (node (lf 13490512007) (lf 8264916056523206393896) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388457) (lf 1098986071620747332) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 774704907278172292) (lf 963853888912908312) (lf 1071984262045827152) (lf 774704907278172292)) (node (lf 846771849111306380) (lf 1080981567977685078) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845455) (lf 8265105209906579554348) (lf 16040845455) (lf 16040845455)) (node (lf 16443662547) (lf 891787498379329544) (lf 16443662547) (lf 16443662547))) (node (node (lf 810731505810817156) (lf 1080956280485314600) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 1080947480969445400) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761939) (lf 1080973869248577608) (lf 761939) (lf 761939)) (node (lf 3195149) (lf 6789140490831622602772) (lf 3195149) (lf 3195149))) (node (node (lf 33537050976269) (lf 107215269298240) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094074925) (lf 1080949679992700956) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 85222083919892) (lf 1876163) (lf 1876163)) (node (lf 3293509) (lf 130853024677926) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 108863999754296) (lf 90119)) (node (lf 85837127663780156267462668) (lf 1008911876090257472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 8855446047466539712540) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 10403102742) (lf 1892515) (lf 1892515))) (node (node (lf 40133852209157) (lf 3187075) (lf 8560118003799113007142) (lf 40133852209157)) (node (lf 31338833174565) (lf 810734804009386014) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 783718699239850024) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 1062958374113345606) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1215988393071165446) (lf 711654507528044572) (lf 140753059381352) (lf 1215988393071165446)) (node (lf 1062952877763625100) (lf 7084252369413516525592) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783495310) (lf 810743595539005486) (lf 130856783495310) (lf 130856783495310)) (node (lf 2007157) (lf 118756383260680) (lf 2007157) (lf 2007157))) (node (node (lf 47830433718291) (lf 810742501865848876) (lf 47830433718291) (lf 47830433718291)) (node (lf 12416606359) (lf 8855446045267516456984) (lf 12416606359) (lf 12416606359)) (node (lf 12765570287955020955674) (lf 131948912214092) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3195157) (lf 9002758786880050085908) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3424597) (lf 17181474884) (lf 1335443)) (node (lf 999903581552459918) (lf 123151745384483) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575599) (lf 7895981169550786134046) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 655387) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001325701) (lf 107213659177000) (lf 891813886658396216) (lf 92919001325701)) (node (lf 7046897705) (lf 1008898685172187176) (lf 7046897705) (lf 7046897705)) (node (lf 119310502125765) (lf 900812289551695912) (lf 119310502125765) (lf 119310502125765)) (node (lf 110016382146554406048989228) (lf 1062977065811017832) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96217938911367) (lf 85767544659996) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664260750) (lf 8264852997332330070040) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 46734814781461) (lf 1080959575597350958) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852597305) (lf 101164465455116) (lf 7852597305) (lf 7852597305))) (node (node (lf 10268893319) (lf 1080958479508570156) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974287171734) (lf 7379454319987958022172) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6241820749) (lf 85221278613512) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 90170020102166) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 15571026024) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 1080987063388209187) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 8855247890182446678046) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1071946881670430756) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 9664364611) (lf 1044942872669454404) (lf 5033271307)) (node (lf 8560118005452542083208) (lf 963865987433283630) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7181279307) (lf 783720898799976492) (lf 7181279307) (lf 7181279307)) (node (lf 132507192058031) (lf 9127460872) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 878307491057238046) (lf 14161191059) (lf 14161191059)) (node (lf 1369155863667130408) (lf 7895981166252251250712) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 119311441748167) (lf 98961684267060) (lf 119311441748167) (lf 119311441748167)) (node (lf 210014640521278) (lf 118756651696140) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1261021641035644936) (lf 963877534318641198) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953526425) (lf 7084333436405832597532) (lf 12953526425) (lf 12953526425)) (node (lf 1827031) (lf 85221547048972) (lf 1827031) (lf 1827031)) (node (lf 3244331) (lf 882787995705966614) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 17181884534) (lf 4764852231)) (node (lf 1368103) (lf 1080947483117223960) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 1080950779504394270) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 891813891691561016) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720907) (lf 783715955561054232) (lf 1098987168514834502) (lf 86321394720907)) (node (lf 3020201997) (lf 963880281084444744) (lf 3020201997) (lf 3020201997)) (node (lf 100344237589254090412032012) (lf 900814488574951468) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 141303419363565) (lf 8707610875103090622472) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 83418980840614172431630340) (lf 783718705078321192) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593222676) (lf 7379562404179991855128) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798001593970114710) (lf 963875879145537600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 8707691943194918322190) (lf 3449251) (lf 3449251))) (node (node (lf 7969822186296669536392) (lf 1008913530995081268) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564851) (lf 864776895999770652) (lf 1564851) (lf 1564851)) (node (lf 140752589652184) (lf 118757658837006) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522875) (lf 129753378816036) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 129754720993336) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 109956263641123) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548469) (lf 7084306415907579953182) (lf 1548469) (lf 1548469)) (node (lf 1990851) (lf 882790749182656534) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 118758396526630) (lf 79791760605869319544422404)) (node (lf 2751782921) (lf 86871082958878) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874311) (lf 7379508369780556333096) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 140750777180230) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 774704902311346204) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449468943) (lf 7895909108658213191704) (lf 7449468943) (lf 7449468943)) (node (lf 62128917192781) (lf 8855247898978539700270) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443547829) (lf 1107960283043332104) (lf 16443547829) (lf 16443547829))) (node (node (lf 47830836371475) (lf 900814494413422636) (lf 47830836371475) (lf 47830836371475)) (node (lf 16577454265) (lf 6641539521041959993372) (lf 16577454265) (lf 16577454265)) (node (lf 1810587) (lf 1008923970718318676) (lf 1810587) (lf 1810587)) (node (lf 3277079) (lf 882786896194338836) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3359063) (lf 129755660517446) (lf 872488965)) (node (lf 352291) (lf 131952334995532) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 7084333437505344225310) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 15570526312) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187435657) (lf 95668451541038) (lf 1044936275599687736) (lf 110511187435657)) (node (lf 92919941079177) (lf 864785696119324716) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125705) (lf 92364614500392) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175177957) (lf 1108016360619688046) (lf 16175177957) (lf 16175177957))) (node (node (lf 6420178585566483398790) (lf 1008913529384468508) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362461229) (lf 6641584554839210524696) (lf 4362461229) (lf 4362461229)) (node (lf 12544200348022960848916) (lf 8265105211006091182126) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206715971502136) (lf 14496661516) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 118208171532435) (lf 810743601377476654) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543157) (lf 8264898035527627112476) (lf 4362543157) (lf 4362543157)) (node (lf 15101304989) (lf 1071941932593037320) (lf 15101304989) (lf 15101304989)) (node (lf 3522847) (lf 14496743446) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 16510550134) (lf 13221601413)) (node (lf 125905692598437) (lf 702645114417414168) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 7896071241543333707806) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 828753601303609382) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 123154966773827) (lf 1107993268392165444) (lf 13624254603)) (node (lf 3154485291) (lf 98965710798900) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 7379508371979579588652) (lf 15772246155) (lf 15772246155)) (node (lf 1080995317913796782) (lf 130851011411976) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220629) (lf 86866519416862) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 7084333434206809341976) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 963869282075836468) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248952513) (lf 140746884251660) (lf 17248952513) (lf 17248952513))) (node (node (lf 1261038683667202056) (lf 1080959575597105187) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 101716973658265) (lf 7895990175650529263644) (lf 101716973658265) (lf 101716973658265)) (node (lf 1585320401457348688) (lf 1071941932861472780) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 1062931982679932950) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597689991) (lf 3244399) (lf 8707610890496253411364) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 783712106733486108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504451858498) (lf 6420241649148895789096) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7584161833) (lf 1071957876786708536) (lf 7584161833) (lf 7584161833))) (node (node (lf 95117487743109) (lf 864774695835664408) (lf 140751985492038) (lf 95117487743109)) (node (lf 95119232770189) (lf 117657408553036) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 94563637755948) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507124990184) (lf 972878683709046792) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 86321931657349) (lf 107213658619944) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447589) (lf 8265006119719660945432) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622395033) (lf 1008911876090396736) (lf 123709622395033) (lf 123709622395033)) (node (lf 3383707) (lf 107762072190996) (lf 3383707) (lf 3383707))) (node (node (lf 237595) (lf 900825483422752832) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 900805692481929244) (lf 1466523) (lf 1466523)) (node (lf 827427) (lf 698140415546802196) (lf 827427) (lf 827427)) (node (lf 3440961) (lf 17181212708) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 17181376568) (lf 1335429)) (node (lf 1302559) (lf 963880284506996808) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 8264898036627138740254) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1071941933532561430) (lf 7315726437) (lf 7315726437))) (node (node (lf 92918464454791) (lf 3506559) (lf 1153049059096592422) (lf 92918464454791)) (node (lf 57727112241161) (lf 774711504548495400) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 8264952085320225423400) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 129752774836304) (lf 16040943819) (lf 16040943819))) (node (node (lf 96216999387271) (lf 864780749122306076) (lf 96216999387271) (lf 96216999387271)) (node (lf 96218744414351) (lf 6346391613663047041048) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890756680) (lf 7896071250339426730030) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 974951) (lf 140751984984072) (lf 974951) (lf 974951))) (node (node (lf 10256777027746147745798) (lf 94563100811308) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12013854871) (lf 711654508668895260) (lf 12013854871) (lf 12013854871)) (node (lf 1728715) (lf 698134917183275016) (lf 1728715) (lf 1728715)) (node (lf 3490073) (lf 118757188567060) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 17181491270) (lf 1409392645)) (node (lf 1400995) (lf 117660831105108) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 7895990176750040891422) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 2097307) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379382255801213173892) (lf 105564056191040) (lf 1044953873154637880) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 963864887921655852) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 1080956277062533160) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218402152620) (lf 666607517010395144) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731948684) (lf 756694358199435294) (lf 9731948684) (lf 9731948684)) (node (lf 7583834159) (lf 7895963151853741735960) (lf 7583834159) (lf 7583834159)) (node (lf 1761367) (lf 864790089602433076) (lf 1761367) (lf 1761367)) (node (lf 17248919773) (lf 17181016076) (lf 17248919773) (lf 17248919773))) (node (node (lf 14429708439) (lf 900815593925050414) (lf 14429708439) (lf 14429708439)) (node (lf 35737953443865) (lf 7084324429206577840156) (lf 35737953443865) (lf 35737953443865)) (node (lf 794719) (lf 698139315498287116) (lf 794719) (lf 794719)) (node (lf 3260709) (lf 17181098006) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 135255500439656) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 783709907710230552) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 7896107270340352737310) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798375) (lf 118758397141030) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 131954482741360) (lf 1071975471724216388) (lf 1155085)) (node (lf 15772000427) (lf 1080962876280012852) (lf 15772000427) (lf 15772000427)) (node (lf 42336231399437) (lf 8264952087519248678956) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913489) (lf 6789140484234552836104) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15944596496389) (lf 963857187447791646) (lf 15944596496389) (lf 15944596496389)) (node (lf 16308920467) (lf 7895990173451506008088) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 8855401024664405458996) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 101164599672846) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007063) (lf 864790088998453300) (lf 119309428007063) (lf 119309428007063)) (node (lf 499755) (lf 7379508363183486566428) (lf 499755) (lf 499755)) (node (lf 193520556818512) (lf 698140415144149006) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375413) (lf 8781713111068560949270) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 3457393) (lf 7305793448880598712356) (lf 10134610055)) (node (lf 11342766215) (lf 85771571265564) (lf 11342766215) (lf 11342766215)) (node (lf 12027736550504384708614) (lf 774711499985092648) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404841) (lf 1044942876092203076) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 702640716170477700) (lf 89620398833688) (lf 130856380121168) (lf 702640716170477700)) (node (lf 130304812884133) (lf 123154966773844) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040845511) (lf 963864884029325356) (lf 16040845511) (lf 16040845511)) (node (lf 1990771) (lf 8707745983091911983112) (lf 1990771) (lf 1990771))) (node (node (lf 6641530511650192507012) (lf 963877533915988008) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 83568521478168) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905540248) (lf 8855446067257749012544) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293449) (lf 134150351650836) (lf 3293449) (lf 3293449))) (node (node (lf 1269907) (lf 107215269232704) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 85767544733724) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 828747553519894548) (lf 1892581) (lf 1892581)) (node (lf 3178821) (lf 11140726822) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 127556503011396) (lf 1597575)) (node (lf 105014031999119) (lf 5637767235) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 7084324430306089467934) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 13153894427) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111943) (lf 89620667826204) (lf 8707746009480191049784) (lf 110512261111943)) (node (lf 31338833158153) (lf 900812294115098664) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101424440460528091144) (lf 864783493069537320) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1941613) (lf 17181139024) (lf 1941613) (lf 1941613))) (node (node (lf 11745239183) (lf 89620667269148) (lf 11745239183) (lf 11745239183)) (node (lf 131403384938639) (lf 7379409281792660979736) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 8855337970971087274030) (lf 16309215443) (lf 16309215443)) (node (lf 135805928259798) (lf 81373255860236) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118207768879251) (lf 963864884029186092) (lf 118207768879251) (lf 118207768879251)) (node (lf 855785096216887446) (lf 6346436651858344083484) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1810525) (lf 747682759421771784) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 1107966880113098772) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 15972810832) (lf 4630683653)) (node (lf 29140078338053) (lf 131948912214083) (lf 29140078338053) (lf 29140078338053)) (node (lf 140750441922744) (lf 7379508364282998194206) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 891802896575283236) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793767399556) (lf 9664299043) (lf 8707755023276515573828) (lf 7379454317793767399556)) (node (lf 128105521160329) (lf 864786795630952494) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044945627757707400) (lf 6641611587432091074604) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503521126143666995246) (lf 91268592222216) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1543675923) (lf 878297595452440606) (lf 1543675923) (lf 1543675923)) (node (lf 7583834153) (lf 6641602569237720039448) (lf 7583834153) (lf 7583834153)) (node (lf 12618104422856248672326) (lf 8855301945472603127860) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140753864720572) (lf 8707691942095406694412) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 13745439023113) (lf 107214061273134) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 7895981168451274506268) (lf 12953526453) (lf 12953526453)) (node (lf 778271) (lf 747682759690207244) (lf 778271) (lf 778271)) (node (lf 3211559) (lf 8781388851895389683734) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 17181802604) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 83572548010008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 963857187447865374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 1098969578946330662) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932933) (lf 878294296514854936) (lf 1153049061109858372) (lf 42333143932933)) (node (lf 8633859947400709554314) (lf 963875883037933632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 864785692092792876) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194641) (lf 7231871349203642138632) (lf 7584194641) (lf 7584194641))) (node (node (lf 46731190509573) (lf 1080950779504255006) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864357) (lf 810731500911099928) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 7896107289032050409536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227907) (lf 127552879132686) (lf 3227907) (lf 3227907))) (node (node (lf 119309428007049) (lf 98961684193332) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564861) (lf 8264952078723155656732) (lf 1564861) (lf 1564861)) (node (lf 123709958095064) (lf 828747553117241358) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522869) (lf 108862657576996) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355901063) (lf 3408249) (lf 1044953871812460580) (lf 13355901063)) (node (lf 15503515783) (lf 1080949682140479516) (lf 15503515783) (lf 15503515783)) (node (lf 118210990497927) (lf 8855211866882985787432) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108474212521) (lf 1107993270875504708) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 774704907479523460) (lf 1008889885857439768) (lf 1099005860212703312) (lf 774704907479523460)) (node (lf 1062952877763674276) (lf 1080987065535823968) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783528134) (lf 8855401020266358947884) (lf 130856783528134) (lf 130856783528134)) (node (lf 16443662515) (lf 972886380290555912) (lf 16443662515) (lf 16443662515))) (node (node (lf 810733704834072708) (lf 783720896249823267) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002839869819446395028) (lf 1008889885857841176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761931) (lf 8855401035659521736776) (lf 761931) (lf 761931)) (node (lf 3244301) (lf 8560027921910960783380) (lf 3244301) (lf 3244301))) (node (node (lf 10478020865789331144716) (lf 963875884313002048) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 1008892084881096732) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 118757658886164) (lf 1876131) (lf 1876131)) (node (lf 3342661) (lf 134151559610406) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p42522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11cc93ec1090f0a201293dc6570d0949e62cb85930ab949de342861305b61b0c19351d1a3a21ef28e2c65300da47123c5c8870f15119e225804f08cd49d634786a6844b08949025273827e065a918c659089a12b491852718c0a181c0155263888a48fc92a9249a4922022438c44d0c52013c2548466900f18b4931478f8f1e21c44035193889a195c2569192a4df192c239526d8b5a46a2935c6ff07e549a62f491cca4cf1964254862d0d1149961ba87108127008407e409181220004049526389521a0a930c443006a117a929c44b24a5497e32991cc8ab315642ce525d823e04e292dc2db07e5475e27d81388ff3475c3fc5259841205fa92bc22d0ca209b2929c05324a54956116865304d9494e2598468a3c708b40e191e301214946185826aa49f1fa440591eca49b45b440151c5a38a1f12925c37502f9492642187c28a9f182436745498a9e15242ce5247a3722162922c30d04d547163f4880b08e5201e222880708e1159622684ab2389158e2b185910ac9490e2bc84790ae5490631b91c6a25f112c897523f8c9e14f423a523d811e1dde4218776a477075491cc07101750e9e331807509090e961d283e7074d48de0218131240548d63158688a34b08ac8d2522b845a48aa919c7c10f0b21ec3c252318aa61212917c011037548b6116829304d64784047522b8c8e01a4136522990e21e3a1c1c2bf097202f21bfc38307c20dfa913c5c708f21572912c5c30bc5488e91192251fca0a7c806522585460aac7ed52239d963b041508ebca44308cc026825ca43f0ef41dc8b5ca43b16b43a685e2a437141c27f80d3025d486631d8264a42f1a4c3675215824600aa909c6b909fd4846215839ea41f1844015520d828606ea905c5f7241317e436748618fd221821b6c36d02ed0916115803905da0912903c14302f94816065812ea407032c07c52018df61c428c2c44b230947fe21391788bcf16242c684fe88d7112c23542258b9608922f2c5e70b1217923f3c3dd0fea1f9a8fec44b0c6e11aa8fdc2ff060e0b5407b4227885e089a109c1f3042547e62e285dea3ef032c07b51f583f207cc07b51f3846e0b5401551cd80c247328f8c427086d200608c81388eb31d644008472a3df007430951ed8ca611ce222847288c7112c23151eb8b2a14028f4c34d07e5479e1f283f105f9479611a86610c25478e13691e1a2561dc28efc14b0a9214928eec5c30a01476e159866100e60a028ecc08d0f671ecc8ebc8890ee51f3e43d87cea3ab19cc13591d3a25621628e8c8870f95473e8dc881ca39b1114239808d239720044438770911b22344478822a3930b4c19048279106209a8e3c44b096a47160248468a387410c8e0c721208146fe32a8684a37b08ac8b18248a377211c2e9488187f610ca3b3c76711011176221845c88df111423751b9910e20028dbd1b71ff60a147f251b7853a0a447ec51b5845609128d9c071016d46c603780750a0146be32a8682a35b110c30d849508b946ae3bf87b4a353170c2ef51a78dfa16728d2c35d0c3a00f412351a385a6034409740ff828605e207dc0fb002603fa898c42d2261468638c87448aff213442787f089df07d411244e989d215fc277519f8b42173a220c54322ce1eaa0c0c73f0e821bec318861282f705ec00a8180887f08cc023863906e60ae413140bf88820f7c21f40bd817e004405e475d80a611923adc00f0eba1d6a8cec5d523371d248ccd11f10891e564418794a32f18b423151958c3a09128c9c551090946460688317025d463e3158684a31b0d541f9518b869a0e828c4c44b0466015401551878c66118a8c2c63308d5460e16982fc8f0f22243c3486d910e21b26f5cdeb0b39460631d805508cd1ff642187fca2f722243d947bb828a0fca3b2c7650f7503560fc80d48edb1ebc2ea876d10a11e9e8bd87a6a2ff1ae419347a38b5e1e8a8bec12d064d45ee4478844a2f30b4c19342278b9607d40968226a2ef101c21e51758ff61dfe43d877ea2e7102421e516583e645923c4c8710f11219e43d88668fbf1db43ef51718b5a45be2078740a2db22243fc516b8016000430f86a708ba219c43d87fa905f223c41751698f3a211a41ac84f1069459e3b38832a2b307cc8ac5165880e084a8b1c7fd10861ee28b0c4052291457e3ed88830f3d45662d89158a2bb1fe4444885aa2b70cdc5605159882a084a8abc41d084234428aac2d3064521de32b86828d1b411c393900a8d171a2c2fb868c8ed31da443b5153880a10da8a8c3cd2235453e1d4914d87da0caa8a5c23704720fca8a4c2d30605451e3f6879d91161e728a2c24b08160bf28a1c7ed0fb3222c3ec5141889e11442ce513f8a3a14c289ec51d0a8544ee1a6913985a6102c1f95137881a05c4108476f8ede20bc2a151358426083c206817ca2670f240f4513183ea068c112512f8c6e11a2896c7b12257221c3de47f38eda1fca429c75910a617d23e4c8790f9144a60a1802aa24f07d411351258fd6448e44787a6a243225c3d6c84f0f59447e447888ca23b10dc1f083a0a237100c21b511988160bfa88bc88d111e1faa3d1c41104251dae3b587a2a22b3d2c36a8f4ca22718242fc84150b6208443a181710e2108460f98210a22307bc2d283fb040517660f885b90836086a2ebc5d90af6175a887c69d07e21672886c4cb09fd) (q (ReplayFast.packedGroup 6 0x21642f586bea61b0adc05d5309a6120422981c5930bc548ce1859232a60301d424285f7238d4ade7aa8fe303be4adc985930d00864c0498180ad012a4c7c7ed8fd9051a4b82981c1df262e3f7c7ed8fd9051a493a980c1df00863f7c9808073263a02b47ed8fe10a0619847f282810d924c0a991c6c905014c7603980671fc202e41418fe50c8a1b8423991b910b24bb4339931d1fb94c060ef9300a643101c108531f8cb60a049888502a63b18542344fbb9f7201947dd8fbd0522498a95bc075074e223c7f181df256e3f6a98dc34f02991e1e3c3878ca6231b24345530b9fc24c4498553198dd21a0a98bc2b700e602e298ac65725194c4e11a802aa6234c340218464a61f08d4015906d86a60532834d06d20e60a44834530d9e463f8497f930b1fba137c98652e3a5c64b92986c13715c925262f4845c820f041c4a49308a6174c2c7ef84891fb94c2e03a888f1fba12547f253098f0a1d7a983c5930bbd4c1641087faa6070a9c656c6e119593dae032822d1ed63c8c7d3813f006e030c3ad53019fb23f6c98082951fc94c069278fdea5ff012423252fd80ea223a978c04925e14bee71f859ca29f10ac8a752f987da0ea297bc4df08b94a26944845ca5eb01c48d052e38eae1fda8e9d15d25d941f68e992eca0ef4b8c83e849520ed4bce976861b007e216c8b6845ea5e318b423452e7a5ce465a977c0650616191c13552ed8c3619ca975c65f09094ba632286e108e64b9e8e78516a1031b8436d908086b70d6c3e352e589be46b2971c48f091241e2970cf551fbe3f64961c06724c5492e9259196a57318cc23451d59eaa3f947ef80670c8a1b848ea52b79fca1c947f652ad9fc607542ba52a58b22165c2805275899a00aa937c0e70055498e8cb86530616492a92ac5c5224d49462d7820ea4670424919826aa497202c3e2826aa47f1ba4345506d854e0a34836522da352170c96c51e38cc20a028eac473100a208428b85cd0aed46860dd9195885a172c89351358cce1212447c6590909222e8a092b89113017c91648878526478a441c1f3226921ee32391d490f3185c952485783ea4b0a42ac65d256d1a36346904c909f0774925484d80b64ab2421c6d524e9210602f9250907f01b4931483d888a48fa1b6c14506d920ee11591948feb16ec8d0420383de080a10ec1f10439090e1158242849308ac124424184560902123c22b048d08160f78204840f07bc10341ff83de07fa100c1ef0401116e221845a88c3110c230421b83e2086a10cc1f1043109be116826e84d308b41344475888a11d2135c22d04d511de22284768f5f1fd43d747a58fea1e923ccc7f50f311f5642787d49057213c426481b909e20aa3f4c84f10351e5e42787968ef31fa43bc476390861d8a404c8431011206643c8818902321e4408480f9106203a3edc8830fb51f4e44587d28f8f222c3e34815911620523f1c88f0fc50b4643d82d0904321ec410434b91120d2a3bec8890ef91d8644387608eaf221c3ab45f590ae17d241cc8550be9161e4208586906f20ec2c347e5907a161a3f1c8370b0d1f5641f85868fa720e42c343dd8fca0f723e3c7e307b90d2e3ea834a8ec31f4c1a542d18f8e0b42007c761001d1d7e3af800e8eaf1d5c00747638ec6003a90cc06724dd0e0e0ef8382a3db01b492a43a7889a0e9a8efc2332431476e11a91da848b188412251a588a2477a8cbc06d23d90a8615091a48ebb112c3ae5153884e454a8c3c44b230d4646225919690cb01e48c847a383e61e8a0a6c1f702990b7e11b82de850308d4140420d83e60832107c1f3041d08560f9821484cb08cc13242638466098a12fc23304bd0986119826088cb112c2324485889a1212292c4510a490976119825c844707d4111422983ea08a2110c1f50441198e3318864a303112c8c052df87da0fa41d052dd8056181414052db833600aa183c10f00550c0618083e3060d4b662c68504a5af1b2437752d18b0e0f74968883ea3ab0a448ea52d5895e11342a883a6a5a716242c6850088cf18cc233513b885644ea968c84f0fc94b3e11a91db06320c7496552cd86b205f23e2c7e90f894a9615392a4a56b0a5495a52cb870a0fca964c65d0e3d4756116830d0db24752963d1d30ce54b16349910ca33b16dc8ce52c3885a0882960d2470ce54afe3c58858a57b165c2b352bb908e20964458824a573469c2ce814b0a494ade2a7871e88bf110c22f426d845a09b295ac22d0c8e09b2959c40f07e54ac632284728bd717ac33952af824a00aa922c22d248920ce29f85871066220c41d52ad8c8e4942955c61b0c821b6433947bd910e1ef491552a98df618dc93248618ef2218433952a790c21de2952c6dd0ce54a6e0ec929aa5474784044523180fe48c2950c4f90b392196226807f0ab61212283c88910c9140e28185930a0d1e06443878090df21ec437527585d6187c2719274a53f47441a152998ca601b4116830d25314a760ed929b808a02ea94cc68f04d64a5e35f88758f8a1fa443a52538c5a494a94ac2eb09c6038a949c11f01791f8644787e107b94a460de8574900f19644035251845a0a3c928528f8d1e1a92946c6fb0e3d4a2e31486930dca1ada944c5e908e511c62228470a50f103c1bc528583b6011405b524f80da495492787c4a50718ac940c6e9237d11a62258468a4ff) (ReplayFast.packedGroup 6 0x51663a69434a8af1d342f254558e321d1aa29c5af28095146078820d06060bf40b7944f8c6a098aa26c17106f9512e125944728931cc417f544784960deaa22c405282d510e0789158a8831c2c395543f8902184aa1ec58b235150ee2b591a8a87301e401554378ad6120c0d48562a86316bca1854358d661d02a05c2b9281550ce08f91fea8631d4c912542f8b8a44c2a16c421084630c2a15c409282d50462179410a853108c3a39427a2420872a12d1a70e21508e0ac8202a8430e04a0fc3ed05fd5076395941b8ece224a3f4c7e9112d50663ea8896a82f109c21e541587fa169c070941382c2081aa08c11b24a9503e1e880bea81b046c193540b808e02ea41ac835112d502631c825ea80f1d9c397540581e2084aa01c42522370efc88d5401a2be0d9a9ffc05104b94ff60c1871307454fee13883209f8318bc12f4ee18b5e084a75dc425078e10ea75ccfc11d7601b40358eb89d773f0477080691d753f0602e805f00c23f029fcc62726ed07460e8920ca7ef18bc9fac04704c14fce14c9376a5fb12c497e53f180b602229f7c1c526ea1ecc04853ed809605fc0f9820b0b3944a603b9128a7d7194c13553e98e224ace1a692b2a7cf47649bb53e5806647649e253e38c8e017c13653e18c8e18743708672a56b4ad43b953df809a04ea50ac52b14294cde03c9336a7bb182438853db809a09829ecc7c3090e1ddc04653d7853618941b080890f66091a9cfc051273d4b3631392cca7ab172489353d3827203ea92cc04b24b14f4631d805526a54f3e89d8280a79b014431c837704c54f2e2da851d10654f260278464a78f129c23453c58c3a4dda9e1c63b2783015423553bf884a45429dec7cf06854eee32284930066187443053b985be0fca34cc69905bd4ede01a808ea76b18242fc8710a767187432086d926be4dda9d8c02f275f016c04653ad8aa6129c89a53ab805e190436b886190c202322a5c54b0a8e16720b3c167048d3e9e3208fa6a753189c8da82e124054e9e029912e8fcb13ac40c87e4a74b0b9c1a153a38c4a4dda9aac2b126a94a8627992a0a48b193492253a18a2a20843ba539f857618bc1b88262a7330d7c9cc539d8c561a0a9cdc62708b94e663128246a72f0d7464752f78c4e4bda9cac64b005e47323c4c34d0745059e3c48166a727050c277539189661a229c7c659095248d29c6c08d23c209aa9c5c659271312b434453878da21a129c2c07d26a94e0e3338280a703192c030802f239611ca9bfc4870d11472e8e5808a85eb0dbc17a537d80e602ea9bdc6e1091e19ca8d9c1d523654de626f8ca6a2bb11748ae8672a6ef00e417391b4a6eb00fc1ae8246a47712e402382bd24754dce034826c906f209c41b53718c72098a9a4d34910b54dbe1a6842b07454db62c48560a6d7102c8a453698c5e12c49b3c6590d114d960cf814ca6c70af4023807326a94d863178260a6bf45ec42d8672a6bb18b42b2535b8ffe1d94123535980da194c922535799521ec22accf6b0ce5155e2ab855885eb0bd412e53198caa4c629aac65b0c5e4d4e1408263227609829a8c63b04c54d3e1978a54a69b18ec130534b808e09729a4d17b048d4d1e03a84b101711ede2e584ee8f131e243db5345809212dc05c534380821874339885b22f646d49a0c2e1246d4b3602092cd048d3eee3238fbaa67f191c14b826aa67b17343aa533b8ca601b4186924aa673199c08f8280860f050c183920ca66f0c7c8f151d3a3a6315a99ac42d07451c0e291870302994cce09f81c103253d561e38436820f041c7aa533187e64cbe179869525c94cb62128438a65700ec26f881ca653174c3e98846903b145440f881d22da46e4944527d80ce4864187927ca64f0d341bc530b8cca0a0295ad16d08b94ab616d861291e70c9c1f682d900560534086c5910b2e1412085c10d000e042a083c1071fc24ab4479932700ce121c7f28fe303be4ad497448f391e6041c985932789723f8a985cfdb1fca1c943938fed26163faa992c5950b361402926d24d24314c7e18786bea63b11b4281530b8cca4a32980c69925cb033416f52e398ae137c8e752e19ed64bb2960c429087923ce7aa8fd9255a041c24388f2a2eb187c061803b05d6038c8ba845ca55b4ab408352b78caa18a43728684a56b17342b951ad89ba46b2956cfe3095e3f7a8ead1ad239f4c1428a4513a32e473c289507d8c521a127f4c79d22213efe03492b49f7b109c21d4fbba5de1b8483e4fa788e61b5c9604f6b90b232a68dc9196820f041c03992b719520adc05e80bb008604da654d2b72616041c03991351fc247547f14c5780764b92608c6fb2591041e7aa8fd9020e4c2c479d19710161f14329806711e52856311845e91e70c2c1374107820e4bf47ef45eba25609b2083cf55255a4c2c0838fbb256e17ac8db88f28bd7041c985828325c1041e98592b7255a3f8403a92eb0bd602ec01680490086011408348f390ae3042083c8571f4e018c4798a1518ae252c0c3810701863c8a50ac0631fca3f640c2818b1e463f741168a1501864b8a479c06311e63f647918fe91ed6030c1898783021130465998ca9031630422f5cfe1255a4c2c03a92eb090a18fc14185eb1f7a3f640318fe51fd23f7430d887a9f7b4c047f14fb9861609aa2f5cfbd1f723efc03283130dae09ac3e0912b10de))) (q (ReplayFast.packedGroup 6 0x4c4c7558e45061a00e472d823500561814a9e82811d4e0a0ca9c5313aa6226542cd81f70b2a07e42708e9909fe0c3422693131ca954a6a9881f703f237346e7830d1b7e08d4015844b2a95498e931952f1b99498e17382eb1c8937ae6f5830f061639726f5c59b0b2a163c2cc8ddd061a37aa74bc3e507e20c0c0fb83eb03f254dc74b952906425554aa382332312553c015844d2ab636fc6da8dc31b8a0194931848b091a372c15e8d96aab70bacaaf9530aa8f0fac1f283f1060654dca9483211d2e07dc0fc955b05d6551ca98802b0896557e4ca84e32abb39441858de0aab736fc6da8dbd06160ba4a9855479d2e0bac1f283f106063a5ca9495372aaa258c2ff859b0b2a14044ca95472a955556a9b9554aab31134280554f83ee07e4aa755578506555aa94ce9707ca0fc418195372a52555614195552aaf36fc14282911b7a4d846e5555583ee07e417589952a9613848c48e55050a3f82a94c4fb03ee07e4a9482eb132a552c270844b23123954741802b1fc2194c03685ff048a11a43d88759890e1d62a94c1f703f207d46e386df2aaa36f417489952a96112c01586110bfe181c3068963134e11a43649529016204baaaac4fb1b8a371c0fb81f903ea08cc8c4802b1b86552c244896f146628443648681025e02c425f555381621a0425f5551a3c20232aa7c261046617f4015554d883610ca4cac1f703f226544cc802aaa97552c27084dd1b85552e6e384e31ce55526aa482850536367aaa4ce39051e3672aa0d541053a0a4471c55419c860a1472c4e9787ca0fc4181953703ee07e46e68e5b1d2e00ac11985ff1c8a0b9c14289632a8239e4aa38e870ca637341198e4505ce258c01c85ff08d2121c45491cd016236b2aa3c469095612a4162554187ca0fc418182331c8a3734173953f13293a5e1f283f1060654dc6e6844b1cf23a5caa08e449d2f396c2268e870ca6112c73c803b0bfa09841418e971d4e0af46d6848d23993a5e1418e5b089a3a1c0368653089639e4245861b1d2e20242394e978ca6217c9bd8e96aa8745b450a553783ee07e411a802b089611342fe95371b9a39e4743803b2a8639141308283055e0ac46d68ea70932551632291ccaa87112c73c954185ce2664a9fc4df1d2d54e62258e790c4e0b9c01d844d1d0e259415b8dad091a54e2a9ec8ad089a3a1c2258e7909160a7441d899312ca1ee405887771b5a01840465537aa6e54d2a9dc29d26be20eaa9bc44b05d22664a9b8dc309ba371aa9bc44b2a6d54e603093e6aa6b17f4226844b2a6a0bac4cc953789c61384739553583ee07cc6e18dc51b7a187c1308283055a0abc1588dc11b2e372c01a849900c21b74322867310be1ddc04781bd038a05e46db55339b9e373430b83e507e20c0c0fb83eb03f236fc191830d2a620ba46de8233231200ac6e1844d1b8a01b4245887aaa6307dc0fc8983130200aaa97c2e91b794f46333808127a1097e1b9825eaa5b0384102552b84e20f2416455298d020b14119802b04aa184aa93c6970b39549611b82350641548e2d29422aa43456402594ccaa3f06bc0da802aaa3b16dc0f785a50fa5546e2bc8562aa330ddca73551785b20c9aa8ac6af0d52184aa89c70d0e1e184aa88c42d0b9206dc277550f8c0617dc388550da2b216c420a8211009611ac8fe86af0e85542e21681a3044154262e481a50445541e2e481a509dd541621681b30441540e2cb85930ac1540610e94ff8f4e174aa7ed11f2246108ca5f821d0d72040428454fb8b8e4af428454f984e20c92a7bc1190906140aa7ac0d729e7040409b54f184e20f4aa77c097027153b6370872ea9d7105439f549b8b62526aa66c5b1299953a6056813aa9cf18e413254e58b6244daa71c3c904ee0b02194c5c709061422192c32907d20c92a5ac40d2969538608f86c9064d51d62de84230a3a169c3859474a9bf09c41d254dda34e1492a6dd2df064553662b594aaa9af06a40f454d58c5e0992a69c747283651061d79440a9a31c6489e54cf8b5e44daa66c415042152462d69490a95b16b4a5654cb8a420532a64c4090ea23aeaa63c4090e8153162d69224a9871aeca5f54c183560e8aa5fc4230b7e1d22a5ec70b0cde1cbaa5dc16b02e600aaa46d48d0e5d52e61fe823d07660d9aa5bc4cd01a952d60b8820ca967109c8a854b18ea21cfc3a094af8c624f769ee86b6a95b1d443a0454f8c06153aa55c5af23511c063808524a95316b43a89224a94f1caca0d8746a2ff04048bf54a58c6a097aa51c5af2449528632e86cea93f1d3c05f549d8c7218d43a1549b882a1d02a4cc1170271525e364811f0a0952560a7852ea92717042f154918e9a4892a47c5810a6152363ef8884a8d71334a35548b8e620c02a44c27b24211aae35886ab0c25521e050813aa90b1074a2ac5bb28a9520e38c9481883a1d1a7aac4251ea951fe08f8320a8fb0e7c1d081ab10a9150e41a8542a8f70f1421b547984960d3c1bc5451882203c4106816902de025405691f328a151de28e94758e3214c44468746a8b3104ca2c546d81de51b2a39c24b06f151c632d8682a8df1aec3a4546d81d200aaa35c11301a951a612582c0a8cf0d341be54658e26060c1d254638b5e1e8c108804b01d605a401554598b5a5162a30c5af0421514e2089452a8bf1b24191545d8f4a20b2a2dc7f31109) (q (ReplayFast.packedGroup 6 0x196c1c9916a90db163c2cd89150b2a166488783f107d61af4191824505061f4414d82a9054a381419383e50606552c175886c90d321a43fe845ca2d7184c74bc25f0e09381600b801907de166402a80531b7a390c71d8df30cb618b41c989bb0c261c1491a938f090e4e0471f47d1848a0a0c1f883eb0d7a0c8c2c785950b3616648878915002e00641f787d11c0a114c753829d053236ac6d0865b0c5a0e4c3098705271e13fa702c7d11b2e0bac1f283f106060fac35e83271b46138c436c11f15651f461f883eb0d7a0c9c08f89150092091471987d11d4e0a7414c8e771cca0e0c73a47d187e20fac35e8915008e498c0248045048a0c8c184802d07ca0c0c3e88dbd09c62aca3e8c6d50532552c3e8486b9ba20e04295836119a51f4630f868f03e62eec353886310d221ac43687fd0eca1afc23082490c9205846fb83931c0909161f886bd061224541f283030fa200b474b86d5048a365c02480471b86498c6de861f068646d47d3d17b0f99091636a82eb06861f34283917b10860914753cea700aa01246ce4ea79b46011c71e4e979b9e36bc17580491cf6138c63b8e7981462aca3e8c3f107d61af41918309122a00b43e892631cf218848da87b50f9e0d0c36a86df1d311f461f883eb0d7a0c8c48a83e5060601440fc81f723120c240168e971f4e1b548b58ea705d60d0c3e687d10a0e1ddc42180891bf206fc0e291d19c1e0e44732516b8daa07e40fb9189011a1dcc3ba916d0f9e45aa7d3cdcf1cf60bac271827118ed3a5e0fc81f72312001c74b8fa701221dcc3ba916d0efa1f3c8e88dcf252a39ea8e8c6d522d70d0c1758dc30c3e552c22e4fa780ba01840fc81f7231207d40de8fa722d606ec8e883911bf6071473351d180ba45ac1c891d10aa607146ff516b8daa1a3c6dc916b1c1d474636a868f1b8239948b5c2eb09c645aa7d3c05d1c06385c0e283911cdd3a5e0038ea71d2e39ec24b8e989d4f370c24b8dc69d2f1b5417583430f9a1df4aa580e29cf300b49318dbd1c8e1b541a187cd0fa2141c3be8777108638f40298df31376022400380e31b9b13847f049bb838a06fc71d83911c111af64dd86bd1c312626016859b0b2a163c2cc8989011a018402e92fb1c1248c47204989a4c600b42cd85950b1e166424389890112018402e92fb1c1244d40d58fe109c22d124c4c1c5038637cc7208e0900a648c471e848d1c7d214e953808c8d7b3a5c4dd86bd0506552414d829d0502196c6d546bd9d2e366c35e89bb1c661a3c93186d50c4209143da88670d4e13843e787b906860c3470d954b0456498c48a802d002e00641f283f10606166c0f9859500a637f427f86670502214c5e180db1312121c25493b31d2926264d481f317861ddc676913513122d2c0a880850ec526260de81ab0112017470948538cce37f42c785950b36166488783e507d60fbc37782b50c5a1a044478e6906f2184c1ae81c50e36530459f46f78b72540235ece9707ca0fc41818915137638cc36a92630b1e16542cd8599221e00b46de8d970c420a6c8da87b12256373435e8dbf00be491235ec68f0daa36f4310802d053646d43da88670d4e45ec42d87b10f1639e46e5865b056a552c6e08dbd0456005c00c83e507de014c3168db706f2184c1ae86f7131232fc35e88529cf3190433984870932124c6e18dc51b92014c9d691351b6e36e429b805d037e49ca6e6c3e507e20c0c6e68c7f1cf236fa74bcdbb122a01241f283f1060626ec71986d50d1e498c74b8ea70c4209143da88672a961a9a755c30f06853a9e02481f903ea38f42718cc518ee0c3c051812f1bb53a5e02486d505063a5c71e84e3198a33d41868e791c713a5e1418049053a0a1474b84e31cee36b47284e97850a188414180450daa1a3c01681f317761a9c67a886b15661d940508e7904922d140ac8df49d0f138c63b4e5b82b62d124ddc9bb1c6536b632d8280937707e40fb9189122a011c01683e507e20c0c34786d51b5a396c6e18d970c3e26ec6df82810cce196c6e28dcb091a01841548fa71b8d26ee14789ba9cb71b541758e5b09c6187c4218cc519ea21a418687fd08ba39e46cf84971ca939e6140865b0ddd396e1758da31b9a394414086670cb639c473b80610926185c15493ab1ce53736186828f18dd36b636a8051008e07e40fb9189005a0a0c1288dad05d637346d18df91cb63944186864d00be0d0c8e8826a9cb70a0c0fc81f723120ab41588e651cee07143208e4510f24a9c0484e45893639ca6e6c2eb03e6138c30f8843198a2eec6688869061a1ff422e846102c237d46cc82b1093238026d6c2830daa1a3c02381f903ee46240168dc31b2e26ec6df82ad056237046e584990c8221e46e3885b22da46b24ddc30d0c9a017c94b826a922b0f941f8830303ee0fac0fc8e971c8a08cc11d91892a9e00ac2269313122a0baca9a8dcf1b8637146df953306461b541868dcb13a60af43408d97091a26ea48ac44d07e207cc1f58dcd1d5639e47438dad0646396c18689bf01c224526d6c64b00760a0c15782b11b5a3a9c2468061011a1b6495392eca62738c41f283f1060607e40fb8e45132a08cc015823b1d2e0faca9a8323262654a2722ce9707ca0fc418181f707d607e493189951c8a0c8c11a802b0896552c2258dcd2a7e39e2722d263132a07dc0fc95312a52) (ReplayFast.packedGroup 6 0x37e473d93c50c8219cc30c8e7d27ba04ec55453dd8c6a094412693dc9c2f48047074de783f207dc8c48e931d3239cc36c952e9157366c45595391c32385c6f3538f9b360aa40a886d1271e00bca948ca72a8a54e6154866b0b3616542c7859925f64f949d9805f00b601747448e531bc63844a9bd33707220b2aa9ace71262638f2653c02f055219ac0fb81f9231212fc65395451ce1329e0178ca71d0619140308852994f08cc0fb81f303f2315c26f91d30ffe28446538bef0c8a1de40158251012201446a081591bf554a66cd8151271e0aa433581f703e607e422695291d26379c7208233231200ac73a84c300a2315c26f8dff0ffe2fbc6bc815b0ef202426f3c2a927ca4ecc02d8ea309f6379aa94c1511b364e3c70b95291c3154ce06c8756aa5319ac0a88d9b271e54a437986d11c2e113415481f703f208cc8c4802b00a254bc73d8df90c824f1433986191cfa1cc40a853c5805e216c42f916d0eee024443581bd24024f12a97c44d005e0aa4a97885b10be45b43bb94c118ae024443581bd2402384aa97d2ab25c63a62a94c6d11c2e113401782a903ee07e434986e70cbe4eec3b9877722da217c72682330c6a4624a6086131d02315c9768a150c863a6c37d8e9ca98307dc0fc8233231200ac0288dfd18ae37e29e2c1f703f23824709918918ae383a9ddc02f01224ec404681bd00ba48049dd4e1785524f149f293b30f72016c02e8777012206f49008e17277713ec6eb538f8da20aa46e48dc7264611349bb8dbd0c3a00cc9bf877710be4f846df8235271e19cc6e186410c86129c6e792730aa24baa9c7c6d105520f942c792ab25da373c31f86430d261b9c0c09272a6ff024404681bd00ba4dfa9bbc2a9264611340fb81f9046618d48c4802b1b8600b40288db726ee024443581bd26ff48046dc53778ee61ddc8b6885f142a4aac9768dd11b9e190c32386931ba636fc37d91e4a64707dc0fc8dc52646191403091891b8600d4429c85325d922ae01788aaa64736f46e2931380c24eea95ac08d00c2389294bc59b0b2a13fa94ac06d10f549f6061927ca50313ec09a5277853a4f12939c2a91ba6392c9f293b300c2016c7578e8d09f637b223ac06108e949c60fb81f300a205e2931c69323c9495e74787311d15483e0fb81f302f1472e8e5883ca40307dc0fa85530375473e12b82fca2eb07dc0fc860f241d45ae2438468a21f07dc0fc92709d2f166c2ca8e878caa196427f4e798c52396e37286829b9b202423b491589be2aca455c2a92a8905460a88e3090d701740df80888d7b0f940f983ef177633bc63b81610d7a33441e783788d7b396c5dd42458186038a0a8c3e507e20c0c48a824502a2366c35e80491c42011402382eb0c3e138c3e88df31bfa1b7c67a8ab3014631dc1428df50cc24c8a3e8ce790fa2029455947d18fa2339c02381f3177600b463b886b168a05640ad84610ffe1d9433882491c8521ae0508ab28fa3011c022886b0caa1f4491a486b83e62eec1f283ef0702373466847d183e62eec022804707ca0fbc05382bf168a0de40ac8cd08d7b00b41f283ef1b2e012402380451b86498c6de86bd1b9619543e8954b1b9212e491a80a7057e2d146e08379076a33423e8cdb71b7a370c1f283ef10d51af614e883b0f721ff48d68dc68683473c22e41519b760d041758083048a245401683e507e20c0c35e87d109c2552c74a8e8300aa0aa47f0822b278a1ec43dc877709f604d46f2805b02a24fc23e8c2eb01060f941f883030fa121b624d84fb1d091af61a082eb010624541f283f106061af43e8c13b15651af603084e12a963a5402a86dd05524eec7f04151805a07cc5598a6d11561384aa580db00a61d5c0a88dfc86830d04122891510da0a6c31093770f6a1dfc175802d0d7a038c00393e7090e18ac175808307ca0fc41818ab3026a13ec98c8e9f09223a3a35ec29b0c4200b4270954b2322121c25493e700c23a0a1a0c24505d6245401683e507e20c0c0fb81f906821af414187d1231201443178251057621b474384e31cca39446fc81c500be02243b8912b24ae480473f4e87850619541f2858f19a21d04374939d090e3a1c6fa8df91bee017c30f83b5256a0222743c1f3177637360b08cee8fa30bac04183e507e20c0c6e68fe10fa21b7c67a868109f6339c2488e3e931311743fc808c8d7b0d0412286bd10da18ac9408e4c90db0f942c787428d7b09141f283f1060607dc2c781f9231218bc35e886d04be1d0a436c2eb1c9e39941478e868d7b0bac152898886830bac122891507ca0fc418181f703f21af4152886d06824624317898998ee4a042718e80868319541408309054a0eac17583e507de2624726877525061f3c1bd8341075e31c2436c6bd048a0bac041891507ca0fc418182b10fa20a944c4877509f620847f08e3f0dbe138424885148d7b1af415882b51c751af6122865505d6245400b801907ca0fc418183eb266e0a04436862f0d7a182493b4e0589c645d2436d33701061f461f283f1060604d47f084e115651af699b8655003207dc0fc91890c5e479435e8ddf1cca138c9bf91748d7b0fbc2cc83931d2d091648a801700320f941f883030b3616541f5858f07de166488786bd0646091414187d105360aa4152916b10da391c7548e051cdd45ae1f785991b7a372c6e08e058c5e)))) (q (q (ReplayFast.packedGroup 6 0x377c99b83451cdd17b60de81f903ee462473281f508ba17a423a92710a6e37dc0dd81bf1c1914a68b6928888b707e40fb91891cca08cc0f9808d18ee2ea44b78773005645b4028825708b637dc0b08c908a4f0ac415d91971c9d0d1636d851483fb054426881e703fa0392120d28b1c8d07f6170859b0b2a064e94584fe81cb07dc0f981f91b9636ac74a8e85005e12442228061032603941738e430466462425f8e7717de283c50880d90056014470081fd0ee60234045828f054a06fc72c95191cd907f68b6875b02aa116a072cdcb1b563a54742819300c2124401781f703e607e40728e430466462425f8e7717de339c508802b00a2095c7008d4102b2058404587f908b503960308491005e03920c9c061092200bc0fb81f909be39dc8c48e4301cb0a6c063d26927cd031602e813f037e022c3b987710eea45b43be878b0f9e117422d80e301ca065c0c983450bda17bc294852702c2031c06281fd0b7a106c3b092d083cf13440f38e2e845b125c4c8927e83cf08b40a883f107ca18a40f386930dca4adc158824090830ad495b41e782a218a4116866707e20fac0f38841056a0e449c1938b07260c9c99c8da90d0a1bac74f4da99cea16542cc85611b923a9426f871915dd21060a88629045a199c42084871b52079c4208db31d02125c74f4d7b9cea125c7494841908212b4716484183ce054471d8d971b4e36bc6d186db09be21046bd4e3b8b2a166c282822d1c760ac475382a51c3938ee0f383f107ca0bf471d92311b7639041738ce71cea137c7494e3b8b2a166c28293911b760b9c71d5391820207d41f583ef18420e8c38992a38b7e50a271dd3bb1fc2391c71d8e091c7a1b6c0e184df27420242753d3831b33047c54f41e782a208b41f283f103f207dc8c482fd1b3212a489a8537089a08d40158053005a079c6de8db7053637249188db900ba04fc0df886b1b431dc43c5819683cf16542cd8505095244d40fc81f7089a08d4015805323120f941f78da127060ad41bc8e631c8237fc73582e7038a0d7459f81ab03cd398e1f583ef232648c41d14da1823e12a40fc81f7231218a43338da105ce39346d4c6eb0d0536863148271152e0a6c9c88e409b3307e40fb844d046a00ac029918908a6365c6d38daf1d4e1b6c17392671b320f941f782b51b420de41ae8cd910831bac6d9422d908208b41f583ef1b5222ae8c992310751090617e86b6845b05444208629045a0a0c147938b1cad08b642081510c5211341f881f707ca07e41168dbf00be090445593dd011a1dc489592451cc6373a455c241045a36fc02f81f703f2462445593231b9e49ce04691e1248909061168dbf1b8e21040fb81f9092e370c6e491891156494c91893231b9e36dc6dc81bf0d0d08b6116844d1082196412048ab908249cc0a84241890e166c1f8859507d607e40fa8241064622ac28252819ce638f436d93a49d5b395424b8e508d0f017c95192448483054431483f103ee0f940fc86930dca1adc34382fd049a08cc015422d90820544314844d07e207dc1f281f9045a0904731c6930dca1adc17e82330056093495b4241805e196422681f703f20904119802b00a2398c02f808d0ee61dc43ba916d225620849228e991cf6380c26f8a151d5a3a8c256939d0da21452731c24103f207dc2268233005601440178e551cba39446fa86db09be4e844358e0b2462395a120c02f048239547288e3927f226468b192f6848300bc02f808d0ee61dc48bd912b248a391c9fc8e7a845b210432c844d02a20fc40fb83e503f2462425482fd24e608b402f8240845b07e40fb91890c5208b4120ce551cba38e436d82e719da1bac731422d805e02343ba88210ee244ac3b9917b03f207dc8c481f3045a491472382e7048226444c78bb90056014c701868302a61b443ad80db0a2a3a62939c6e5100d210626883f103ee0f940fc8dcb1b563a5472c828f2a7a3aa44208e7723120bf472182c505ce4a0454b4841aa7a3aa402f828f005e137c24b808d0ee61dc48b6912b08ba17a44209272aa7b017c147802f03ee07e436d830d248a1f043e187cf0eee0d0c04682e7092e390c8c48e76aa7304cc54c552f83ee07cc028837103ba05daa94c2a51cd954661c88e14a98336fc72e8e5324fa37729eec02f006a370a9c7c65b271d4f2e9e593dd155e0cc457153dd865e0cdc55d53cb95562b2c19e8abea78b192c8e653bb85360a9471d538f856a1a129bfc6290d6e180434151aba356038a9bbd12d24894c8e019802f1b7949fe14d93f8a4e713ec6f44e4580a254626f3c0c324fd32b62438cad091a46bc7424cad890e46bc73b44d182a213442439187194f329c24c8e44994f369c24a8da2915704ec09744d1a71e366c154815103da22ac6e48dc70dc24c8c9bb846d1b7a1874019937f0ee61dd43bb916d1042217c33986410c86373c939855125d6129c27d8dc30a2e145409a845f0b4213449e58afc9157366c4558cad194e1b847144cad83f207dc455918902a218d41198d9b005e4e3c154844d0056379c34986b7049a32b49dd877322da53049e286e11ce63a7c50a87311d354f169408aa8995b19ac74984c31959379e0fc81f7115646246cd938f0cd6379c37093c51cea130c26f8d7aa78b366c4558de70dc207e40fb8233089a00ac028918904764e3c15481512a5e) (q (ReplayFast.packedGroup 6 0xb402285ef05ce137c721908123a917be0f98dbd1b96373c6db8627053a1b8432092f32556216c6e4917b095e091c0b08ba683fb166c06280e502a2165431482b70cb607f427f44d19b8e0b9c7f042418482370a003c4df000d079e37586848327386414c8e1c81cb03140a883f107ca0fac0c982fd103a0394191929703ce0a0caa086291d2e07f6258868883cf079c2f78dba83cf1fdca9840e581ca05440628e2903260f941f882fd03ce13440fe483d8b3616542c785991b8a0b9c97d481d81ca079c1f283f103260bf471480c502a220f4268881c907b07f440ece1b061a38ca0fec59b0b2a163c2cc84fb1b8a4bec74282e724ee1b843dc87fd18ae39c4747877f0dce269a072c3e507e2064c17e8e29018a05440fe80e51bd64a2caa0852905ce1e2c93b87b90ffa207462b955c903b18cc024877f1152038c05884688f1737a41858e588a5338e41858dda81cb07f41f583f106420f940c982fd03e603944c0891101c226f2072ce2903fa0fac1f8832103ce0f940c982fd018a05440fb81f90efe14a4072802b0f1655043fb82e71c7a125472147f79556028c637478b8b36165435e477f83ee07e42258049005514a60fe83eb07e20c840f383e503260bf406281510b3607dc0f9859503f2039401585292a821af694585048a531d843be80a3190907f61f881e707ca064c17e8e29018a05442cd81f70b2a07e46e28dbf1b6a36f422682850a0a14a401580491b8607f49458fbb1b9514a61f583f1064236fc6da830b026e22ba0fecdc3251612546e541e783ce11b41f283f103260bf471480c502a207f494b84d10a521af424784891ced1af6aa081f30d7a1d843be80a326f238823becae514ea03845584761815602945358aa101c22a5a35ed54103ee07e435e802a8a5355040fb81f9009200ac29486bd8d7a386417380e3016222a235ec98f0bdf0b9c70c4529890e4ae2268c15107ca0fc40c982fd251507f66df8dbd050a07f222dcf6b27c107f60fb81f903fa370c319804908d200ac243860d26761adc6e786e71ba907f632984892676373c9458dcb0dc24b820f3c3e507e2064c17e8e2902a2112c00c85fd0c161adc36881e71b8636fcaab84890ca64cec6e7928b25c2372a0f3c1e70c160f941f8819305fa05442fe86b71c5203141f5945f03f909061738e3c83fb182c2fe86b7089611b42cd859503f207d409784ff25161b9caa08e8109be122450880b112dd079e2cd846d23d5064e71481f903ee08cc0628047005603946dd81f903ee08cc023802b2312388426f8489118a2844058896f1c360a4471784b91c5903962268e2481c707dc0fc896312ca00aa063c46d252d03160628da703ce3a0c03082411b8e1344072859b0b2a13fc2808193068a395499b80e30506031c7f0419383ce13440728151090e07b2062c15109a2079c07286290b360fc40fb83e50b2a07e40628193048213fc28086e525160bf48c48cad01c607f426f8e711ca20d16147925e83fb37146df865303f909060fb81f9264646249ee41fd80c24734239828f05360a944058dbf1b7a37043bc939f0722022c6db81bf1b71064e06284d103ce03940a8859b07e207dc1f2859503f2365c26f8da323120bf40c940c582a213440f380e50b3607dc2ca81f9018a365c6d281fd1b3a46246d1803b09124a5c2808db30e6236c4311845d0fee46e48cb8d9f01c70ac499b4007891200ec28a932b103e001c3be80e2845b0f3c16041fd83ce166c2ca84ff07ca0fc411d82fd02a213440f3928b01c907b631481fc818b054426881e701ca18a40628487092207b474481fd8dca46ba0f6c59b0b2a484a062c15109a2079c072862903ee07e40628dc500c207b4141828f053636fc6de91890bda4f746e186d1103907b603081f703f207b46de918927ba370c046877322da49a422e41ed80c205441f883e5047600cc17e808d0eea20841a2928b1b9d031626881e701ca05441f883e5005e031411d829b045a0bf40f68e7125164e5473d41ed83fa031414d83e507e208ec17e81e7132a014c35e8dfb053600bc03080c6818b07f426881e701ca05442cd83f107ca16542c78599018a0bf497d81ed2a924eec1c883931c12159c725853d19e107b69ca8240818b07f4017815109a2079c072862903ee07e48c4845b1ce2031414182b11ca6017c046877322da11743119256818b07e40fb823303e6031463b8ba912de00ac02882571bf632440b08cae818b07e40fb91891ce200bc0f6828f054a394c733865b05020e449cf85ed061238446fd86d10189116e01784d103ce03940a8806108b6202c3bc808d050614a2293ce7b0a4e3782294c59b0b2a4adc27f445b80c207e40fb918903fa00bc26881e701ca054422d82a5011a1dcc8b6852905621d82294c1e7154204d42cd8595232e11cc2f484ff08ba149e99b8e5088b701840fc81f7231200bc293845b0a5217bc3b0d19708e6252472845efa73e01840fc81f7231218a41c885ed0da21b949958e7b1bf2383c0df93808a534e7c03081f903ee46243ff8779011a022c14785ef07220e4c2948e0f107a39fa2f7c1bd03ee07d46fa81bf1c160e540dd8e610a6e193c23a452980c2149c314865b0a5117b632d86848a534e1c40e445b80c207e40fb9189005e399422d828f1c9e14a43b9881f011617b43fd877f048a) (ReplayFast.packedGroup 6 0x367e062877f0f1601e471886e71d1e36d46cf83451cb136d632284930fa247326d9c61b08b936c634986e70d9d283e50784931b3f124474a4a0f9d0a126c741483d9bb64864723478ba64a1dfe06280830fa238c41f883eb010201ec190878b23ce0b1409a876515321dfc54b833115511ef672c8e5d255639423c5c083018a020441e82c900f601fc02c80110f7a121c04187d11c621e2c95c8ca68f17372c70a8e590f1600bc5078ea10ee254bc4358e008f7b01ec04080590fa21ef46e58de91cb21e2c6cf47bd80f601fc04080590fa236c46ee8dd71b6a00bc3de808c9b6302043e88db10ee244ac9778e1a9b634ec46dd47bd8f7a1dc241ec0c500f6020404187d1107a1e2c6d8807b08fa04d454f4db1893639541858de4907b0fac062807b07e2020419080832a711f4671882831b6636c43e8883d0aba031404082831b6636c441e855d018a1f4403c8db10b36165428486931b660a0c1f785990fa236f4154829b1c8618d42ae80c5003e00448f2826306e60e4c3824dbd855254a26d9c59b0b2a3a1c6de8db305061574062862903261a249e1847d097936f614186290b36165495b8689095a13fa2aec04d0ab936ce0c982832a92196c6de81e71b6536f60c9954905060a6c32d8e4d03cf18a40f34db18326366a41ece19054638ba2aec63505f209820c9cdb11c3601cc2ae8283018a20f40c94db18aba0a3470e455d8aba077c71645ef826203122aec2830b3616542f7855d00de01cc03a80711c160a446d8455d8bde0a0c0fb81f5018a010c05d883d1b7a381c0dd83950ab936f6aa083911c120a7470a483d85f220f26d8ce15256e14222aec5950b3212c425c855c8bdf17bc6d7c011008603120a8c1f703f205426d4c1f703f2182c306802a8bdf36bc6d48183050616542cc80bb016a031409885ef2a8212c425c855f1cae0a1408345ef8b3607dc2ca81f9046a17ba6d7c59b0b2a46c26d4c2830b36165431a826105f236a26d5c59b0b2a36a68d880c482cf18941b081669b3f367c9d84da585764e2a6d1c28f0616070c9f88d9fa3c209a26ced12d2369365e1f883e503e607e407b80fb009a0bfa656c48d08e532460fb81f9046a02040154c7f8c4e01048ec91b498f30a240464a0fa25609a24bac5bf043921b6248886c9217185c14b867290a7329c4298e7291bf3a649228e54914f4494219487981024e0a40ec48f25d11fde71782911c351f4614782a91cb11dfe3738e368ecb166c2ca85048ec30c2c54c4527a54e21e2268c30d253e4912120c6d9143507f602086270fa24fe20a8c5fd0bfe00aa072c06524650316062815101ca07f412084d11d2a0adc95b44d1818a039411a877f048239cc0fb81f90a4e1344023802b089a3a0c2458761054e39a41c9843f1d3a1c8474d476183e6242c453896d015e237c4ba815b24e237f2268c2411b8e039429380c5046a1dfc73983f107ca07cc17e84d11fc20a740718c770ec231d422a8c788a4f031407282350efe0904739861b1b8e05440fe869307e207dc1f281f905060acc1578e6905fa13447f093f322f6216c293802b089a17f474186b70916191436892ec8a4f3f8473483e507de01140518dfd06f20d745564241818a039411a877f07e207dc1f281f307de07e46dd852705060adc15982af05fa1d94226802b008a028c05580a706f21df43fb8495048237e45368a5502b22ab23fbce771c860b9c48a47658eca39dc7218e8509be00ec1738627236a12243e8d16308b91d962cd85950b1e1664370881d0fa2315c8e987ff0c8a1d9493b92fa8fa339c471e864524ee18749af4527818a039411a877f0fa21fdc293881d891e125473845278fee1f4407281fd0cc20a041848dbb0d72031411a877f04ce207473885270c8a019c6f3481d83f207dc0728235103a00ac0fe93371b76137c09b88c4903b1f44370815101ca031411a877f03fa4adc6dd83f107ca011c17e92e310391fde3e8815101ca031411a877f03fa198495b82811b760fc40fb83e503f21134015804705fa1fdc40e8c570ffe1d9493b8e18903b011c0f98241141e1d8463a47f78dc212543648241141e31fa3e8c15101ca031411a877f03fa4adc99b8dbb07e207dc1f281f91cee137c992844d0056011c02282fd1c86380417386270fa117beaac802a83fb031407282350efe07dc0f981fd0bde0a0c15982af0fee20746de8dcb1b9e370c6e080410c3a1254955885b22f6091c15083591b6e01140bf481d818a039411a877f03fa17bc14182b3055e1fdc1f283f105fa166c2ca84ff055e08d43bf859b03ee07cc2ca81f903ea113401580a301561df4282812f0612324448a849510391fde6e38e731d323a547348fe12766122c7498e8325aa1c9474e45ef83fa0314072823503ee07e43fb85ef1b8e3a6474a86d9252e11349c1802b0612011c7f0829d132b49dc4c8d3bd0f6917be06280e5046a166c0fb859503f217bc02389908bdf031407281fd0fee08d43bf83f107ca0fac17e8995005a011494b938306120c9c2f78c91023e2452648ce771c7a39ec50792811f4e49da2f7cdcb1b8612542f74a0f9cee0a7471e49958b3607dc2ca81f9132300ac4a4c44d09fd1fde170883d0fee134241ec0472a9d1fde11a877f04821fdc24a8dcb103b0b9c72147f7846a1dfc12081f703f2031c41e844d0056))) (q (ReplayFast.packedGroup 6 0x2136030808d0ee244ac06280791c66491470d47ff8b3616543ff86ce908311748b191b48fff04ac280477f90da071491e87b8863f1dfc94b839d1082196c3bf8e310b3616543ff831f0a012106420877f00220314026804f1c620e743e883f103e60fac7288e391ca6018424692970caa1ffc190811f18fe0b8407d484180be1dfc0168e31073a1f4442092970caa1ffc184884d141e3a34328938c941f194c925484d9c621f443bf839d10824a5c32a80170c520064349861300220314025804f005a1bec02f808d068a1dcc7388dfb2a863a2a420c011018a013c420848d092e3a0a420ce71092239ca3bfc011018a0e743bf8841232648c41f783eb04ce0ea2420c04f1cea013c6bd805f009a00b43e88e31011a1dc489592451c823a8c63f82e125151ffe34986e50d9d1dfe718839d00220314026877f1c361ffc02787d1109a210473a8e411cd626ee31393ee90db189c9ba485390a629640ad8a7090a705840ae8a4e908300443e88e3107e207cc1f582b5108221e41939339154629ac0ad816114a60f0c54d484d802203140258df08fff004431487ff1cc51dfe00880c5009e1dfc756839d00220314026804b009e00b471886290fa2125c6bd8dfd1fc248c43ff86271c2639a443587b326e91ffe15a938a8eff0044062804b009e37e43bf87ff1ce91dfe00880c5009e012c6fc839d090e00b43e88d7b111e14dc9188e0f00ba21ac09f8da0873b020c718877f073a121c2338ca71c5d1ffe0de81bf1c2d1ef6119804d00550e761ce8e2e8ef318cc229c04f08d50e763bf8e3103e607e41ce8453005a00cc07e82f91fc1114e1ce8a0f0efe114c3bc8853089a1ef23bcc77f141e0e74229844d0ef21ef6648804f1ce51de6507839d0ef21f440fb81f90f7a46247f08e991caa18743ff47798fa20164040807b109a3952229c779073a283c22988539caa017c3e884fb109b3794aa8884c88a71de4229839d0fa21ef23ffc05f10f51ef60418e990c821b6472a805f10a51de63e88a0f089a32443bf804b009a186c3ff839d010607cc3bc877322f61ef427d8fe110760b849e94779889a3244025804d0c361ffc046877909f61ef69558e988ef3016c6f2439d941e1dfc3e88d9f10da013c025804d0f7a1b841ce84fb0ef2186c3ff92ab25da391c701864327de3abc1c98e6e8fff004442d885f22da45ec3bb845f011a024402e81bd0ffe37bc9008dfe8fff36f44dd47799c7a37e430e8e7b0c8219cc42d885f22f61ddc150886b23a10e76370804f009a012c22687d11c620e7471e8df91bc2187402d808d0ee61ddc8bd885f048e19cc1b086430c8239f473f8db91cf50e76370804d0096113404187d11c6207cc1ce813901f60b843bc87730eee45ec42f883b25564bb46f98643142a36ea3bcc08d00b637621cec7ff22da1de442d808d25da016c02e86431bae0e746f64dbd82ba091a6ddce471c9639246dcc6930df618c48f247bd90da00446cf8a0f0fa21ef4046809100be01740de8e0b2402395a3dec77f10da012c02780171b3e283c6dc877710be1dcc8b6844d0fa238c472887bd1bea1b84349865f142a4bb472f86430c62398437d86129b731f443b8912b27c521b6507844d1922367c3bf87d103e607e407e82e110da20ec3dc8777011a36d602f8e1a90db38c40fc81f301fa0be4170844d19221f4471c86e100be13440468e470ee244ac426886c9b3f283c226877f010638c40168035006600c464891851b3d21b627d886c9b3f38f46fc86350aba0be413283710591283e3bf8e31252e283c0168035006607cc0fc80fd05f2461471e4a0f9b3e1f4450787732569283e3e88e310b3607cc2ca858f0b3207e48bd80fd05c20be441d8a0f25f5367e71886931b3e013400887d105c203bc6da917b107638626dacdb510064ac47124db583f207d4030805f00b6394c6f1831f025d367e026804b009e1f446cf8773011a018402f805d1ce237ec71f8e531c22186c9f783911ccd367e3e88e3122f6367c6fc95351c7a1b4430e82470d6e0d843188e7c9b3f45ec8b687d11c62186c22f8a0f1bf638fc50a82471d160d640ae863101221c4435b87770df61b4442f8e8d0c864bb2507c7d12a89221e17080fc90db07cc0fc8ddb0f170be407e477f8fa203143bf878b00f221b450788871b7e394c9ca8e5c910f1f44062878b00f221b43bf8a0f1b3e01dc02c86471b6a4f7401780311b8a36e46dd8dcf1b6e4a5444386191b824aa46e84db5818a01643e8808d0ee244ac99f830d0fa2191c8e68e889b3f031402c8dcb1cb23aa4017927290db03143c580790efe21b46cf8e851b96396401783449b3f1dfc3c5886d018a016400887d11b3e1f0c3bb808d012200bc01881bd241e36da6cfc7d10efe1e2c6cf886d1b6a38c434980c500ee01e400e801f07ca163c6de8645239a00bc6dd865d1b6206026dec7d10efe1e2c062807700f2394c9158e109b6b031403b807900b20c2408b8dbd1d0a394c6da933e9b7b031402c84451b7a372c72c802f0ca64e326dec0c500b2020c0f98dbd1b6a4cfc6df8e0b27ca1b840178e391552234c53f8aeb011a0b2426087710eea54bc3e78df5068604fca994db5818a01643e187771b6a02326decdc71caa00bcaa8933e90db21b474a84931d0536ee6e58db91b7e374c249883e9b3f367c6dac02f1b75) (q (ReplayFast.packedGroup 6 0x486606b81fea42b16a410152138d66221a908c59b0d39483e06b92009ca7102c7298378a403092c18051f58c6a0e028f7c7432a2647ae16d8e86a3cf3a0c2af51df88f212f28ecc40f289503d602780f4a3ab1ccc8a09512a3a745040c051d184a20de28d8c17306f1397e72f8898a35f11e42815189835211fc2b144e988aa13a28bfcdc722eb448410d51739b8e4ff410d516384723a1289ad4bf22fe25d2840c4e321353eee16b83f29f731ae43774fa783424b6a758c06f01713abe09492149d5b04ac9574ea983ee0d3c89c4121824e0482753c25702e60dfa752c5931cad3a8e12b91f69d4305b40ba802a9d3f1c1c3954e9d8346370a74dc41b0776229c6d54e618d02398274cd12504393a5e1dc83bb16713a5634982fe9b53198411a87ff0c260b5c1f98305009636a2749c3ed07c60fc47404e8f87da0f8c1bd4121824200aa746c16b00553a2e1a887049d130dec1be805104c1268e4d189a50c251e5e3cb87f09493292452686129d0f132c34e4e85869e00aa741c59709fd3a068a592ad07e539fe02693609cfb084c108804b240539ee7fd90010e423ffa73bc35107e539d61a883809ce7394c1c04e7187e6452c16b86129293113c4a44e678816399a737c259060139b606882de9cd7095c1804e699c6e44ea733c2ff1ccb0da41f94e638776405a730c27101660b2272fc7f30865397620d821c9cb710b41f94e598496221c1bc4e5785ae1a72129c2530595395616c88de9ca70fb41824e518d821b143094e4f869a4cd2726c40d0421392e12582ca9c93171c2824e4788160964721c2d305fd1b0e36186c70c2539066dd94509c7f00f49eb4e3d89364eaa71dc48926551a1e14786869b47017c6d1490b8c8e242a71cc5a10a6138ce14e93e49c3b19149bd4e1b85624e1270bc49523a5385624a8fba9c2718dc2314e11884251ba656c0611959026e04d94e29c1f045ca77486b806221aa706c40d2899382e1ff94229c13102ca234e03853a4eca6ffc2a3262537ee01c92f69bf301947dc434b84620d2a168c22f05a137462008dd09b8f16fc6e34df780824e6a6d8c65d1b6137d603693ea9be701fc900425f8c72097a50ac03f1429074603881d09bdf1044a024ded80a64f1a17ac04d05e937ae03f93ac9bd30a449774de78852495235fc6d50c960c3c34786be9b87172c6e148418c6a210235ec6370d7932462268c909bcb01549a64de3881252b26f0c5b129d5377e15e93f69bbb12dc9784ddb810244d26ecc05523bd37562119123223e37526ebc4292a0d37562df8dc704361c4c0c185609ba7168c28785d49ba316aca964dcf8b5610cc8a3952c9b9716941ff85d322d2548a6e4c2132a4203e26e3c4230e8d371613892109b8710bc09682289b8316dc2e94dbf8822518a6ddc0f1296936e642285d29b6f16d42d285d29b6b06dc42b44418882086a6d7c3e907be0bfa6d5c5bd0316086a6d0c5b90baa467442286b9224647fc080821c9b3f1d3c8b94d7b8b96329e08e9126941f174c4dbd1990e8d237e21593fa9157068c216839e910f0fb41f0824b05fd21c61918327019650e2436c40b283e0dea3b6c76d0439210602682f904c91ffe31892628127012c104809324b11ef602f933e8f1718d417b82608ecb45ec96646bd80a611aa2f7c1f703f21ef22f4d2c704d50fae03785ee80b30164716439da3ea031218fc627073907b63138041063d016602c81ed00ea12bc2268daf1922443c242855325aa0fbc1f583a88a5302dc05c81df058507b602c8daf1b5607b48fa439d808221020f6c59b0b2a07b218fca1506c24d6a0f6c1310a01016602c8d9a818f010431391b480b338c41ce8059090e07b494b839d1c62166c2ca80c7018a01ec4438504818f01642438e3108ce113418f8c91073a0fac1f780c700f622ac6bd40c780b2121c718839d0cb218a472d876480b301640638e2480b317a418f839d0fa238c42268c9110e201642948db51c42113464881f903ee00ac11986bd006a02343b8912b248a13ec43646bd8f163942294c44d063e3244294805f00b63772294c3eb089a0c7c64883f1064207e40fb8059005608cc8ba85e9073a38c443887d10d7a14a46f08e511c7a0c2c01989b7011a11e43b8912b25923ee43288e7e8a531f4418f844d192208cc3c58035011a1dc489581f303f203f41708c7f0a5209a23c5c1f303f21ffc71c40598bd20e747188871089a0c7c64887d103e607e402c88870f161af2443c6590c521b9423e86828d7b21b435e8e7311be00d4aa8486d83e607e47238e7b0fff221c63f46bd83e607e436d888709a238e463f8e508bd338c41ce859b0b2a03143ff807b0bd2479c35e47ff8fa2031c06280591c620e746e2802f011a1dc4895932500f2394c92287ff1d1117a618f80c5003e0e74648807f00f617a41f783eb073d17a671882bb256e1d92063c39d018e00bc01885e927ba36dc9298dc88bd338c41ce831f018e00cc01a86290bd211ac71e45e99c620c7c0f981f90f15031e2f480c6909b0ac42ae45e9863e17a4718839d0dca19548fa8e310d2611b42cd85950d9e047c280483d803e47ba2f4c46d1c620e7406285e90fff1a4c37286550ffd17a603087d1011a1dc48dc912b1c620e74314884d10da196c8e685e90c96373c9f3883d05621a143758eb090db11b4a608deb27d5) (ReplayFast.packedGroup 6 0x9c4a3f5601834e09ec1d255ffa4424ffc10655fd85a657ee1f983850641474e0f985b123a51dfe01a877eab935724afd8612ab2703cc0b7820cab07564cac140b5808e02d2afdc83d004a04baafcc2c3058202cc34155f7879e094405382c0abeb04ac19255f384fe0e92a09c3ff282557c611e8ca2a82716a4a0955ef83de07c45cd431b833a0c6aa0dd41b0e5957b60d4806f03d156060bd95811ef557ae21487b6abd305a4a665581ab5a560458855ad82b256b2af3ccbd047a3402af2c23d1fdd578e1e39016a8135024a52873ca8bf1c1ca2f55e1836e370aaefc625236957768ac95211b92480ca8b53879d5e4e1c01555db8a3a115429655d982ba44faaebc3d1293d57560808502aba7132c35b53e788464f9ca2a55d1802600840be55cfa99a54840be5591820256422c9c42b04e2108c2df8dc50b260e82960c4072581573620983f2a5df19f4977520580f24812aafc3ff2abd572e336903aaabf557cab155c9804600740975441a8822ffaae3c0d705f957163358083058955861ff81592ac2382aae1c6b32aba1cf2ae0c355074156fe138842b24d14b662c492d8ab7b09c42159154aa531074a9455bb8a461c12adcc523029956de1ab83f2ab6b448c88f9134ab6704b48ff55b18306370aa3dc6b90e8906661fb959c832b1094a3d4009833200240ca55af88f21302ad6c15d17fd56ae0ae8f7aab530eb49d08e0aab4f08cc11a82c2aabf0584aaf55a582f6056c7b655a3808603daad0c3530745567e202843cab3b1074aba559b8fd6566688f9454ab2f371c4ba94bf04361c4c08086b9030655ea195d123223e25d4a5f810106553c7e0b08f1eab2b1a0437a5571858655c41645593875e0ed45b7559183061c4c35c914e86571ae4195558f91225152ac6c409086d562e213840928f5562634f94c6ab0f10243a7957f884a55faac2c51d0a5d560e69e83bb16c556060ac816116fd55fe1e28438aafb10a46cf557b84e2453aa6dc42b04e20f14abd87ad112e371ca5f87130d72536aabdc3c5084616fc4ba821b0202060cabcc8df07da3712abbc6c929f155962159564a85350a43cf5575875e10ca18dc3531b89034618d80d0aae70f1405f511d84e210a488e5571808e539aab3c6352acd55be13d8320aadb0d4c1f9556b8d721fd2ab4c04d0c5e098aab3c04704c55596891911f22e60fb489a556387fe16a40b08202a26b108c89a535180aa4d42ab0c79f0fb60d8aaafd15f06c9557618182ff2ab701349b8555985b23722aabc04b07015556026804b06f110ee207869908754f969f287eaaaa3109c6cf554b8b964502aa4c6810595551e0088178aa8b103c7448742aa87103c00c95132a830df4028837aa36309448d8553f8b7e108c10d4975884625d2a9ec67508f612fa9fdc40d27f554e6a60804706f154d62438df6a7f705c49fd94b4aa67100c8f855319cee184aa97c47924af171c92b5339825a4ce2a96c6b902020c92a94ce5f0e91546616c94b6a9d708dc11a8322a9c752fc21185bf284d53061bc93f904c152b636586cd0c25523e35c94bea8df06cc0d6802aa8c7012c026837e8d334eac6f040d181a21a62a2fc69f0e79514634086f2a89b20d429f54478a4216728e8c40d02ea4742915c5cb228248aaa1fc425086d50e63d594298f2a0722a11c7130e51507e2828503099650faa02ca29145a00aa9fdd3f927b60de28b9c5bf0846448c88f9172a7f30de431c837ca7ef1c4c2b353f3902a209427393ef8b0a14b272dc34d1cb54fae0a794cc9d130dec31a8e88a7cf225c3d68daaa7cb447c6e353e38d02130a9f0c1b725ed17ae2f587b0a7af16a49eb53dd89ba37da9ebc15b0a694f4e3cd879f223e209ca478748838f020c0e353c790f2140a9dec5cb22614eee3b5889681a7034c26593b8852b0a547608ff1052e40329d9c6b30ea94ec60f9913aa75b0eec48153ab86ea53329d2c4eb0b0a14c29d0d14708654e6e02591faa72b1474220c5bd08814e0e2d49382a723481400891f6a71b16c4a6683750e854e1e0d08856a70b16a41fd938382b6080a9c0c1a729114dee1f6836b05fd4de6205830106ee085274bce9719460ef45b74e678816399c17f858f06e61d0a9bac15b227d4d7e23593c3009e0bf29adc40b04ae4aa29a6c019005205e299fc6610d9d45fe205870f0d6a1cf22c9c713030645fa06ac59301d6035299cc6c906494cd67578856a6571c64951532388f6140a989c6ab25f73a1c309475f85a21d7a8bac4230b7e45d4a5f5269884649a297bc34d073d4bce22a90d8844b07d41128220a5a3102c96852ef8cee184a8d1d1a3240a0c0a974c47925c3171c27f52db87da0bf28f3c5c723cd4b4612c862b06f54b3603c8280a58f01bc05c8013025d4ad6292859c850f0a1c14f82931fb10a1e75f82871d790a5695a829505263b2a95acffb05563afa957c42128a94ab61a681a311560e8c332828100f20882954c04305f91d2e389874aa53f1a7c6cb526985a60c848aa81010d7249a44ba529784b221b2944c8250f254a0613e8322a4ff01cc9855121a2423842939c6b922fb0b4c217917ca4d34484a5f523d85a648f289cc42f2271391e3588e46a47b10bc91e525f830608a292cc71303060ea292bd2a50abd48660a79218a4970fb41c0523d8d9245f2919c3fb07f22f02915ceaf224d))))) (q (q (q (ReplayFast.packedGroup 6 0x1df407d86eb2c3a2452b1dc74f2c75425614782a921295a5630d9294a09b40e4764904b1ff24134823805f0936186443d5659a0723b2481584912c9158ee009963aac83103c9c6563b869a103c2e685791c1a04047168ec92c3204b421583f3062e3fe41478a6b15022a742d2961e9c1b4564a9092028027004c34096931c194d2675781ea9217411c76490491ff23f8c30b890b00664d22aa5c52d1ce7206c3f84e0d80261a0470684bf0dde5a0412896589c1b500c2e680130d021bbc27984f908f239cc226869f00b2040420796810e6e1cc426192b524860f3cb3082c91c1a0df4757963b10ca0fcc20b96430b725404966c5a50b4616845fb4e738d3e016412882cb058a5904029840f0e6e1cc495a8380824701547394013a59a004c09186b30dde102c35985e70e861c34387867526f65a548fb840b06064dac1f483f105ae39c4aa595c8ad2b102c2f3874326f61c3438785cd03e611ac25e8e4d226e0ddc2b982ff0b8e0fa4b4a537b88164deab4bc5a30b422882b4ac9491ce14b3600981230bce4b3425f840f2d021d0c387846aa59b004c09186eb0cea19ec3a785e708d612f420787430e1a5a542b6931507860d34a6081d307460e9421592ccad2b17342b985c71292443430988a9114a0ce445b56938d661bbab48c5b70ba6501ea0388488027048c00984bf00a6015420786ef0e625a3e1a683808027048c2f386eb0cea004c8f5968aad1b174c422884722461e744ba96768027179c00985cb221a5a2e00b80192d13103cb42d5130e85468e1f484ee82eb16dc5074123ad0a59fc0ba847909f213cc20781230dde1a7c35986af0e6e1cc402c8261256a3a24235838103ba130a091c40f00f6113437584ad24ce47dc06283c303d2468c0919688a34724549b591a2ad133e9c10f914aad0b59fc23c84f909e6103cb4286ef0d3e1acc39b873100b24ad41e18e88ad0f16942d08a78ad0b59fc0b984ad078607aab41c01704ae399c16b951328414ad61a792b4acff13e42798479090e17349218ec9207259fcb3e9184ad031abc235567da4ce59f401a901cacff40e42078e2d090e0054016967d0dde130c39b873100a6015495a8380acfb1b443759267209240741a0c4dd0c3e0d0295ac351256905d6a7285cd248605d2835c40d22c60df41bd82331d4105d60ba906b230b1bbc8c284c2a0d711e427c84f30dd659f276dd06b1dca0a1476d506b85360a3c835567d881a53742d8816d1c9905d62e6924302ea1034b3e86ef09861de4106567d802a103423c84f909e61baca6ec1f32cf216c4a6e8742acf7108c37b567983e616c42ce42c7846608d4163489b916e0eec44d5677acee2a0ab30c2332cc159de5348dd115191df607d8ec920723cbc823849b0ef959d6aaa80fcace712bc09c5671926e587c4b4566f983e37445c8566d8c6a4fd29b2c34f26c9321e82590391d9241247fc901d051e0c3426e8c86acd71c9c80456698bae211489181012c6a16e410e841b083e2afab33ca8306722a22009c013002204bab32c3012c312b0654f8ad906662b02738c40b1ce10a1e1438ec105363f6aadcc19d2b71420684090b0acc702c409c4e8d80963a32b30c2350581597e921813b0ef212fab2ec79d1ba1596e34084c3278659661e082caacaf438487984931e0d50862059420acab051c9505653a08e19148155557aaae03f2b28c0451d1a02eab27c34f0701473681c8ff9205640747648497239959360228380ac9704ec22984bcac93412c7fc8fe320560a1499d51cd806a0a3c8e65633a07240747fc902b1e5e01b471d5621ac4258ca18fc31f20920ba47f156238dee588a9c8c40b2402092c7219390ac8f01d402380b88f4f1e9c10d564581f62452a7fc5b929fe086a758c6eb0cb21a2424384ad1eba41247978e0520393a6620d8e989ccb011c758436f86de3992757c17302d63aba83fc50b15410a2e83f964505160a8c77256459db60a5c835507fa0fe3c4c14490949ce7102c02780531ce5590eb188a88ac830f3c1598573098558fe1e78e08ac7b12143018524ac7705ac0b98eaca49747ec18082ff0096492a48ad0491e5e40e480e82eb122958e603b807925ed58b6b0f962cac6f2b0cb0dc32f15655866b0d96189d0b452c74283f29ffb0c3c1858ffcac4f20ac2ea5619957e5864b138c72845b092c1165635950a2a241998a80ac47588cb19cc0f185e0cb460f563195060cbc542562f8b72106c3b6562d95060ce4540562b914e0872b14c41f0ded589e1968a9cac4b03c409d431f9ff23b2480e90491fc640e4147849709ba0c7ab11d61f2c435884605832f1811588619983391835587e2dc841b2a0114262cb8508ac37586c5558339153158763409190ac370cbc1998a96ac330cb45575135a23e448c169842b2269585e08e9508ac2b0474a8556138c1e17f4388560b815a04e2b03c42d1af557f60c5841f2c0d56267ed8fc1201955ceac09572a89f0c0c028944eab03101cb075573ac1655cc21295811ab2325c204958908720cd468695fd0676335aac0d581075602fab08c7130a36159aafec11f2bf956262c795890fa1583e212843cac1b543c36755e384fa1b341925581abc65602b05d57328562bfc5648335154d48268df86552411557e385955eac13062cb03d4391b55329e2e58429194d58162d58e0aac07) (q (ReplayFast.packedGroup 6 0x58741a8856d035603d434443518b9a103c1a6961d0d6615c425686750bce0a04b57870d262a4c4c8c584170b6e174ca80884512b224fc88f92ae81eb171c32c86571d05004e71e835101ea004c2e686c10d8a1ba437392430af24b4c25f96af2d1647f271ed4e51c7939d62dc85d3108a447ca5f4e3d86a21b2437486b9232a1d3cb4d85b70ba62114423911f0f3a38f41e18e4b297e58d271ed4bf2ced283e20d8daa910301f49064667829e07821a8c35101ea004c2e692430a050d461e183508987106c4404351898646540098e3d058e392c164874f29ca140c08686ef089a199c39896872a2a0d44382871329f2590c2dc8423141d38f6261840f0dde1cc4359834d1d11226e18789748aef129c2bb44c381ea004c2e6886d0cb248c42568e3d113607840b9816b0ae2130c2ff96610d1138f607a801310da12b432c92d90dd63a9444dc0f5002621b425687618b9a15e2261c44d1c92120c93a40f58e9e130c07a801311361ba436486c51c9638f40f48e2d0ec201f49e74e3d898603d444d86e91c96402c77792fa913703d4009877dad26102c375886d25b23a8c22686591c7a5a241f892108987004c73a84c311361df273ac0130a06130e75884c30efb1df436286e701ea40e4b41968c89873ac43be80f50dce1b1473a968309851d867ae8ff91dca1d82797d1b70fee0dbe177836e9d6339d4b4980f49d4b0f3c91a96ae9ceb03d420586eb1d46004c7168e3d8dd24b6432c86eb089a5a94752968891371304436c6e90a051df607a840b0d664e322afc5c70abd03d63a78e3d01ea21b40f5817111361df271ece3d0d821b1436486e71136130427b84f11d6138f643680f5113607ac0b8877d03d605cc8c2489b80261ba428180f510da1bac0f58171113642dcb22489b890e1a04764967d207114262c885088c2f01fc24242dd847241fa07ac61701ea1ba4373886d1dde42dc16e82cb0efa1a762d894cd06ee5aba30bc0f50d821b1436486e90dce130427b84f128063ac216ed0471d92407424c8a9e81eb21b492580f48557392424240f5a3de21b400990471d92402c81c849b0556226c07a8ad90776297207acf5d1d92016c81c90470a06113496c932308fa130c07a87311ce903d6825840f2d5e4124a89861709961a7471e82dd1e5e245407a52fb953a0eec52951ef8026140c43686eb0cb247bc925c403287d47be281844d25b2103c7ae900b20960c3c44d91ef14ae0eec55f507f87da0d4497d486d90da1d3c36483c12c313ac623c84c329ba03ecb2d93c32cc921b6009850310da1bac22680130e6239d41e0904720723b24154907e9ceb4c8c73a84c290db21b4377840f271a4644b22486d8dde12a443683751d62162472696449d631bbc254867b0d02004c282858d24963ac2436c01310da5a8e2c496aeac670b7434e486d8a0a1634b574259aa26102c751886d06fa0964b194eeb9dd2122c77550aba13a1234855412382461192989c61305ae4c4a84ad6a321295a96359840b0cb21414751858d0996475284acef52d4a3c4a772d0951e260a4477256818bee121273ac40f2d024f0c00b80531cea5452b57c40f0e85589eb138896936f26dc2ea56a78b6e5202b19c3511ca158b60b881eaa3ab103c8ea54dd881e5a1401394dca32b004c8ca51d5a3aa1d0a9c8c021002a03e2925c5050a06132c26686592d1603e2796c4e31e59004e3a780129cfb051c0bc496b850a0a6c7714129acd225aa009c01302521ba473e8e4b266e0a54373840b1d4613f436086c509f613d436486b92d0a492c387870d23aa07d4ae4524b9c9621b496693c3097e2a6483f842123393a8e11996ae825339f4205801309fa1b0436284fb0d921ba437381010da24e34b4184bf259a04a49c8962c8253102c2e6938d1d460fa409484ef2496075c2bc4ea388160bfc7518302a49707d4205938d1cce452c8ea96330816492ab19c25904ae092c17793532c655a0e225840b27860bfc8fd83e900a65a0a9a4c5b10e8539f600981012d4e39f49a45685acf216c42289684ad6b4f0c25f5349a59a4d22b53c0d1081e373ab34c41d23394dae7368dce9cb712648624dcf83ea396a485c4011b9d0a2e145890a917b231428588bc80271d3c00949159d420842009c9150d66004c08096a729ca4b34b5a939126d658b6b169668a6d7102c09282d326d60bfc02680f6ad6b4ef4b534ea78816095c753937b06f15ace06b96b187f60812b51d6a321a6123487656a7922a1accb5356af846e0bfab53c0132d4e5aa2b56c79d0fda5aae20e8432ad5317342bc9038ad4f17342bc86ef23225a32b52c48b1dfd5a8e249849921795a862d185a11ac95a7e2d185a11a41599eb338a80921740e476490470936242ab4ec35920723b248238ff909360dbc14b890aad1b40747649049092e1374572562dad3a142c545961f15b13abe34f8058922b173400989152c5a3abca7292cd02024d262db968c9d5f0f3cb3085cb12923abc9a481e1034a15c29b2c52126c95a76b3d8a8cad37168c2d08aecac5b1d3c48a94e5259a0404b0c812d2c5a59ec544569983564bda757c5cb12923aba741ce830acd58ee17482e71e9541fe83f8a9ea16f4604231875d0c6e0dfa777ceef054a0a9c7894eef9dde0aa485b4e7d881a16c473e561d8c5618bc1bd49158b9a58ec00985791c1a) (ReplayFast.packedGroup 6 0x4e3601d938c8f8b018401881c5011d09be3e2826ea8c7141c351544b8cca1c7a9e7c8092561498630d849924c14a9e33992a723dd4ede36a84d0a753129c8c0538f805e02329c6c4e308b94e2e2439180a6cb12649db45658c7615929a6c653050a37e498fd12d018d4476204911ca6030ba48da45e980ca0a4418585e8a5f701cc02382af01714b76203820ca52f122426e861f08e6000422e527595762aa419c8ae28bd3191c2f4526782b650a49c1524b8b423702909c6bb233948462e2842909dd466e313919aa1df0dccaad4875a42243ba146c30f051a19341358875263d484686c848921f121a6017886898f300cc63c51ef80be21a6147808c9087138c01d886910853e261b08f888493010412451ebac4e52028ead5e71ab147362dc85d52332371a8decaeb0a162bca4dbc5b7136d466e8de846095cb1444572519580e60a028c2c01b2a8d44763a8873ea16f1024848c751087941fe3918432a0d710147aa504d886615fc2eb504b847a3f827aec6770ddd3cbe2eb857f2b393ac621194549d4b0fdcaba496f8cde40321a8c5b50ba50aae1ff820281eb01e46d640e38556140a069c42102e9004e071840d01a6004c375938c8027038c20680d300261b9c9c6401381c6004c06980f50dde1cc44b783c106a139861e2911c9c2b0f24730481d80ce20726d0c2911c290c6e1e4831a990f18ac9c7497187fe548a365c1252a310d5e1ab95ba87e31b2c8f543e587e2016434f83e5060524260198fe091e754944794871884636823bec5ad29611a7602093a88cf753ac438463d8b7e53f230bc5bb28ed0c1e03b830686d31074a69435181da039c377840d0b9a15741a68381027205b408f81192a1a3bbc12c904c863f17f43444259a4860962071c0d301ea004c3a780e3027603bc1e086b3259a0c7c37486c90d8a1b041a8813909f64cdc26084652ca647321a8c6b908163a8c2e692430af212fc22593c32d120bfc96983e9266e3cbc30b431f8026038c20585cd01a61acc75183c101ea04ec077877d0dde047c08c8dad063e0d4433d967f2c950d462328c86863f15cc92185790b8e44342f3867512925a22071c0130d1a038a145c3fb1d49038e00980f50b9a1d3c09c81130232047c09d80d3069a0f044b8835101c61ba46d6828b248615e42b985e70cea171c07e869d2d150a2eb2c9267063d038e1a883c1069a04042e686d106b21bbc36286c109f613f499b930101c60e3c1c691b7051615e42b984bf0ace112c2c5968912121694b384351809a03f2071c40f07e618f41a8836900b2038c1748e1892e3103c398855d2aad25b614e828521211fde0fb95b68d3b17e49c5910c86d30da4026954f07e50d468db87f71bca5a7412cc4bf0af1034e00980d32c4a0d44373801301a603d409d80ef0d3a007c00d817904b11a7606983510dd21b2472586c505020a543a792cd0d72185a346c11d02710d4600980d32c4a034c20580f50d661bbc751868d06a219dc9098e0904961c341bc934d26250d4600980d30d661bbc2e6877d0232047c6d6868d01ea04ec077846b259a04742058ea30202321c1a892430af2171c97485e70cea44342cd91d48d1b18ac94b40d38026034c35c86e70dd21b14360840f0d1a07cc09c84f509fa5a1411a966122960a5420b89710b4213e2346c0d30dce1b0436286e900263d7408980d112da04ea30bc4f9083a108464144f98b6e466c2e942dd8aa6185a163c2c701f9034e00980d30d1a113409d81390232044c27984f9081e0b742d89521299a59e448a950d20d6412c0b686fd0a4a17fcb30873123be1a2437742dd85ba1cc4a3180fc85bb11343778659081e03f4b3a94630e1e0b72346c0d300261a7437587310d191a7637785e72d5e18ac207813b0a06044c08c964b216e41fc34e8e4d20961a2414190491fc60ba4758507f869a59d2825c6050c0e3a82772cef5092a3c4a163c02102f1034e069801301ea1734375965f0af1034e0098f5d023e047408080f50b9a1bbc3a79243081e179c2bc85732d5e1a0433a867b0b8e4ba43868949221a166c16e861301a6105cb1185a30b422872094c401040903d61e180f50dd23d747728e4b266e0a5420586e71d46004c163962d09f6130408981190d72412c966812929760962825c40b1ea93b96163962d00260b1c7ae811312de07ac0b980fc92df04ec0094259881e3a8c36086c504b125b6207967501fa0f9c31e42c781ea1b0436286e90dce004c7ae811309ea13f44b683cf058e392c1658251081e5a1407e813a92db0f0c4b6463d881e006400b804f2d160134a89858f0c7a54c24b6cf5d01ea4cdc00981130232047436486e90dce1ae4825840b1d461d3c6dd8295020204ec96680ef1dca38f42b6802b025325b44b7850b0251412e07a8f5d0026047436486b90e9e53949668e752c413d7609c80129ddf08d496e4ee58b6e174c4229123223e0a544ba8c15255e302a07ac0f529ca0f0c0f5816b069a004c09c81190276032c207967505c21acc75186ef28da587422686050bce592cb57868906ee0a0c226844b1d6340e47f1902b203a3b24030848918fd3a969d082049c7b05ac9b240f58b9a103c009813b29ca04e40658101023a047c08c92cd069a0f0cb3a86b31d461bbc07a86770d02512c704857107e20b5c39985c723a903d61e1840f069a))) (q (ReplayFast.packedGroup 6 0x53340eb897b27a1075e4d18de10b62075c504932106ea02fa0ebc97b13464eb40eb822d29361acc4d283f92d55075e4bd93ad003200a4012801f280a268c51e85a71206378438381d7089a112c3f687ef104a1e543b38535039e11540418a19097e2736335872e934759c4116874f1412268c4e687ea934759c44f3822d0e9e282420e897b275a10542d8860b0c0a17f4307843307f2268c07886b326f21d0a4e6c41d223e51544e649e7845a1d3c504841d21ba279a4bdc22d12f616c44688f87226e53344f381dd147a584c3858de120261d3c1d78a0892f72344497ca3d125e075c5248a0907f600640148025003e50142d582030f3a1fb43cf88270f36447c4bd8a1908aa14d42978581083a41fca40497b83ae292450483fb04061e743f6822d2aa625ec1dc96aa9f0f21d49808a189c031acc6e44a43aac65174298495d8af221d2220c44121563bc2116c22d125e380452195e712ba1c64a728a3d13ce584cace495d845a24bcb3885cb1206380452193e712b93e0638987889c0308b449785c72ce1293622a901a939b171c521422d949a38044688a4914120fec0eb860b0c0a17f4014801f0032183c0128337067e0cf44e6897b134602b4a0285ab04061e743f68f81075e09c411689e69c0329345248a0907f6240c9d68f810fda1e747004f818c1618142fe860f066e10ccaa689cd082e257419f833d11a225ec4d1811b04e24722700ca4914120fec9c18a3c9493500c0fd8029003205fc5248e012806279c0eb86050bfa007c00c83c512f6098c1408f8b2c263e1c1428f809f671d3c35994c69f171c2c51e4a49a93e183c2fe86050c1629242048e01139a500c4f381fb03ae00a400c86cf0d763d544818177076a3e2a7c2c2d30715380670084272806367cab94f7f8d66390a700d4032b1607ec4f3897b076617f400c82630c16181430784090e9e2924342866f1c02454c839823d1349380633781d7005200641e3833b02ee26947bf8e0105a60a141c58f8483af075c81985b11f654cb61e580be9f67053c0eb8903147a05747d951cba8b61cba84cc6b7293528b620e8a2ca06754044974fff877e4cb27d9ce4d13cd3bae201965e8a87103c1be44419dd6124c24c909883af23442a18a092cf2053c0eb8fb303c2060c7ff8a190ada290c51e851d0346257420d871908813ffe24381ab0ae13ece30285fd015e02b450c897b0d1219c4768c3b92019075e0eb83c313cd075eb3c81df03ae06f42fe844d0032183c1ac9625090e28f438883c90e16058c76890331f6625ec13191cb1fd6419414483931ffd58960ef9625143159fe2468ecaac4b0d642fe860f147a1c44385844d0896566e768959b206556763859064ab37123481150dd8b8e290c516c3f72b3656722a1c54308121d3c75d454391a228b49f5892f0c1e17f4302860b149259e40a78a3d02c2279c1e694b3139a1b3c35d90dd0ada02bcb128a4303c2384428e87190306150a86ec60f0bfa18143058a490896286434184550cda4372b3ec3cd017d59e643a8a1926022342b38c1f30b624502443c8871c11599686884e31e9d597e1a683bf06f959661a683bf084a0e7ab16d1690bad588e48e8a1101c2264ab0eca110a1e286aaddc66f0e59540651e815b12054f5621084f8a6ef10740ba5301889a112cb11439d803e00641ce529988524f5286bc3e905f9422e21391c89deb188498048759dea113422595bb05065874a8082b726ee422cb1688750da2540437486eb21ae4a6486a534d85d24d32b29c589042158b6b169653208d58b6b0e848b08964072b0ec44d205556ee226902b090e18142fe868908965406a8090c5091643caa80c48f0912434a18fc605063d435e87b848921ad4f46014801902f9466e020919aa17b0ddc1804ef5889a112c85e8ef51dfe122478350bd889a112c9e88491092e42f29e8c44d0896431424690e09293170c4a44e258b861672710c44d1c424f447168e25091258b29e8d3d11c42113c22893770bb617742ce5377889a597c9bb9500a7a35964b1690509c43112c8138e212b7640722a6c54d2bcd4dde2269029208a587424684870c0a17f4344868326320a0c375903f1d8e40f415f82bd056e187c8048fe11fee0104036937727a1597e244902aacb71134225965b2032123c80f565b891212548165659889a112c8138489206d594e243964b8c0a17f4341428d80ca0a32a39c34d081651cab22c3c32d311f1e11782310f8d58b671495bb208958962df957512b9588e05784bcaaa711342259552ac3b112c80d55e78c0a183c38f55bb8bba176c8a05575889a113c2e59574ab6f1e7c413852eaaeb0474280555b87720a2a965c4e1204137e624d861b006a11743fc953087170e2c96546a78bee180435b45f19bf217c43535557890e18a443b554f82ba05645d5554799262e8c0ad8b2ea53701cc94d553180b6126c046551980ba5462a91c61d0ce5546601981c3053e023a434c05f10d21fe49c651cb80ba472aa86cfe305363b220fec4df03f94e3630f938caa03411c81c848f205553f631093d0a9bb0a7414c900ca9a7187414e8e1c9957534c65e866d1955534e33786711b0152ee020845ea23b16b488e53d185d20a648da53b780aa32449e852a780be0a3c9db4297852e191c37092a6a963077c05d47bd861a1ef2a3bc0672561) (q (ReplayFast.packedGroup 6 0x4bc4b08935148a25d42d29123108a0d42097d55303ae143c00f844d0216140c08f8101089e13fc2d980250a9a25444df912112e90096653801faaa6075c46285a3003e3bbc2a688d70032042c2db85d5108a447c70895b31165007eaa981d7118a168c2a690991146006400f8025135621c409749abaaa6075c46285a30a9a426446b8019021647fc459841f2425266642285d69307042c226844f0b9613fa2fec4250bf925961df918a919316dc70848bd8842484a456c42722a91b4e085844d0a05183e07882fc8a9b006408586b30a99182e9c188c88c0b10049c145fd877e1e2227ec5c70acd0f462118daa863f41a414c829d050a421a176c11f06490906226844b0d0202cc25f40f988123d52014c4071ea90066aa981d70052006407c8431117a516c302801f089e042c0718101089a13fc2e3811f2aea404ca1686f7129903e627e961c803303e481e860b0bfa1adca4f95530c1617f435b82410dd60bb40148a0900320f444ae42ed80520c7c12040198032009407e96231e9d090630585fd0482377c35b424181f200a4085844d0896438c88090c921f6122c6ef824081f30bb4014810b0d3e183c83980f88c1f1d3c37642ed8d3e042c176854d8e9e1bc2176c0292c9503e64c98a110d42286a014c60b0bfa113400c844b004a121c014958b0d6e22b425f82ed1fc209841578283016203e42a686d30c1e431c4218f488da7042c7a682eb12c9183e36988d68a9b042c226844b21c6440486490fb2d2a424a176c60b0bfa562c35b802905da113422588ad2b1600a40858019004a153430790c721fa0ba44d589990d76138c4c18f490a06047c07c460f8a9a562c30749658216112c8658019004a26644b284e3016203e47a6460f85d21b744d5454d8896182c2fe958b0d6e00a48648627115a43ec0859101089a438c71884bb090e286488187332282183c85887250a9a4172307c733115a182c2fe958b0d6e00a487d810b2202102424380190c1e0094932821101fa380c7a54a198e4e1c84858905d07264a5484948adab1600a4456844b089a12f430585fd0d6e121c3028019004a1a1405880f92b390bb600c844b004a526c88280fd2cca0bb47a748ad9432006401280f92b1600a48ac8019004a03e430585fd0d6e042c46288ad1142235c07091149433562caa9810b089e55cc2d892e9143155ce00c802501fa55caac5c74f2b155676085844b218a43d487b88431e8d562eac58ddf00520064504802501fa55cc87c558b9bbe1d3c5048019005217f434082611fc2006401280fd1e9e0b9c45648438c3e210a014d55303ae042c226844f09fe172cac5802914122542014c44d0216140c2f3958b1dde040422792e90052554c0eb84312b3a516cb3d559daaa62862ac5c44d0216140c080844f09fe172caa981d70032009407e8a3d2b1659ec4a8c9510a1e2582ac5ceef0052377cab9c4b902753bbe226810b0a06113c27f85cb2aa6075c30586050bfa183c7774ddf82161d3c37940298896113425e84bb1bbe554c0eb810b0c1618142fe844f0c1e13fc28185cb00523bbe84c95512b9100a6085844d0a06112c25e84870052007c00c8025023e02c4777964885db0bb44cc5553821625224b5c96b1fc150d621684ee821750d40eb810b0e9a50d4a6281d69ea7137c7a95501883a0eec14554c7823636d2a2dca3d141227daa1ad4352aea042c35c86c928b6254449f85a327a9516e35c84232d2e13e2a1ac6b90b6e042c46286c9116610843a48897280b20ac9e8c5a31b813ffe2018ffea75b16dc3a25379ac5a25c28dec10129c5449606b8136a157137c26e8f309e5b016436e8e2e9467406c796903c90eb1684464480b8a021e1608089748b2b02bc09c426f84de202a27ec5110a1628ca085c6050216121c2fe868320e6042a1cec14f01ae0802085c60b0c0a0e742e181d709fa171c2c486cf061221d435c844d0c1e42ac50c8a3d0b2a3d8c6e09037108a019c88f871f20ce193c23988050f0a52fc08545958c1618141ce85c321561b3c27e8595224a104c09c875521164b3c8a95125873a170c43a85890b8e42ac50c84fd0032009407e81369433182c2fe841528861adc3a18a190ae542ae302860b0d9e0e742c485c303ae13f42ca80252132449420a8dc905a641143aa84272bf6454a1cec6050c161b3c226844f0a0259c408f839d228216b489281d69f47056c7d14a21889a112c85548758d72182c30286cf10ea089c93681d70b6e46f444b882b14424c062d185d2944349b40eb85b7144247262d085d2a37b49b40eb84510b6e1d14a5f8713244e1fd44ac4875844e49b40eb8875143625342db94bf112e20ac6e98a10a24b426430586050d9e089c35c8a3d233a108c4515099a132235a86ec407086d42ae25e86050bfa113422584bb01661a1284cc50f118929262d28a48a0ff283c892954ca0e7596c226844b203640a4245903a89ab13549944ae5a37a143c572495d890e2572819c57f0865404e2b888749f1759744234f8781c23cda700c57320a127de2d189f6949317448b48970947b16942d18922943344dcb094a098e9e37842fe860f299a499405f49e7885a068c3c449a5a88642624d1c5a911a31c2c89f41d783ae23424bdc5b1082a3804a4d492f88261acc39e41d783ae24ba481c413286908b6b56820283af) (ReplayFast.packedGroup 6 0x1a12a1cc11b064150ce24a915ca83f08dc11c84051d463abc1f9540d88263a8a8a5c4290812452a9eec0ad2cc14e3e2de818b1f4d4e1e1ff95a8a66b07cc11b8239082a0fca987c1f3261d4c4e17582e71fcd4c3e212840722954bbe21582d3064e07cc20883f306a60d5445980eb01e600aa053c0a7049a0b028c5c27123153b5e1548ed6a57710a485b48a7914e086a94ac34d291149be1a683c306f9499627385850a5d498e18794bea45f062ca7f51ff823a215a8f9c42f023608828f2c4550b4e14d28b1d2570a06060c35c9174a28314bc0a78e4ca253169c22a84eca2431c2c30b51178af241426d5c4070b5e3b846d58210a22b16d48e450d58b6a431e42391c8a1331c2c2984de7883a0eeca2a9117089536ae9088f2f1bcd1eae89f87ab1b55424e23c855e8ba314742e892bb0a61421e20e88a291670b4c459507785a645e4459c321229222cc17e412585a603ac09294b6a0e71754834c8452027447c758422d87f608b23cbc1cf0f2e10ca7f4c11f2c153ea622a84e49f4f106c7a8d43904353d3e207873e9e9b0fec1dd8f4ba7424e0a521c5a902c2290a6cec18b27291eae41387aa85ef125c4ae428980660a2402f8d9d04d902a617882f707e50276054809d00553d2614792449e8300d424b805f13113cbe065804b00313c7e89383df04253bbe037813125091a4e2d685c5082a0844770952124aa13bc06580188cbb19743a0869303013afe03292449d5b00f48b6917b1b7a52ea4c1c1bf13053a8631389830ff252ea32fc6930cbe184a749c14106961e340cb47a78b721e9c2e84e8d809e1de42358e858c6e1d0a00cc0192251245600c89149ce300647384e8180324c4a728c0192d11390600c91629c4300647424e0380323a326efc0192ca136fe00c8ea09b530064a374c8d80324e1a63cc0191f4d2cbe00c9334948b0064a564a3d8032507a51bc0191ca1288600c8eac824300640904a1b803236a250cc0191d01285e00c8e928cf7006433d47ff80321ffa508c0191b7d1aae00c86aa8d8700643614a098032547a501c0192a2927f600c951293ef0064a3649f180323902479c01911e50c1e00c830693a7006498749c7803247ca4dfc01923c9060600c81808c270064309402b803200aa4d5c49727b92656028935493274c2c1d1498380660174047497780325984977496180e60adc94e495d9bf61fe49c7495980be31e24aac2b32961254636e861f00820ba4a9d494d85364f124a4c5f70e3d251e1d6907e927f056c1004939803210ac169834d22763aa40fc83e52aaa00acb1c956e926b1204a7d492387da0f8c1bc491d853a0b9c4ca491ba0ee3f8247ac01901da49ba478cfa91d8206fc7b648d791ae2cc41d78b2e91af0ed41dd8c8c9197553caa348b3803218d493145ef803217bc06244fd802a48ba228c45109fa3d1c26e8f4089fb138427190c488a343d47a884df21a911360708f1e83af075c765828f1ff5075e15482911d7d042e6e8956318b9007e20d94fe8033007c4598018803f1c4c085801f089a114427e40198216006420e955303ae260c00f844d08a225542d081750e2613f60d584fc91730fdc797444f87864dba085c10b2aa6260c22790131299113e22788b391664a8a227c7192aa6042c8098a1684830eacab2410b82161134281810104824cac085844f25d2006420e955303ae22e447881748483113408588d70a06113c974801f048200644bb83331196047c4e348d791ea1eb444b88d72aa6075c2d085b70032042c22792e9290628da47ac8d711e2042c22695d512e923c6aa981d70b42260c4aa48e98b6e520a45cc9831171235e00c841d2aa6075c4c1801f144215b40ba88b32c3e22e638c89589167042c22695d4914314f481548758e320da240bc11b2a1515364138816803300644fe8983128e108c43a81d70b420064085844d0dee53fc0ba810103061c4c38c854c90eb007c00c926d0ade38844f8454da9f6280a00fc01f0a99182e3f5954c803f006400f85b70c1627dc2e9460b8c16006400f891b116659c200fc60b003e2284b3888750b8e232a43ac41d0e3221d40ba48b3908a448c2e385cb116522761dd857f8b4a37042bf844a8c17169400f88b907f63704423879d0c16227245cc019003e22e2462cfe9108d228e1fb88a291670064478894707a2280a451c3ad08651dfe217940c8da7587c18784f88b67125c2448ec48a9b554c0eb401f803e0064aa981d70a9a27c447a83bb083a28442d18dc110a21fcc219844b07f22474a2189928a9b554c4ae444b87f65aaa00fd553003d04be26f9018803f007c0eb812f147a02c400c86d3020255d408f967b127e251c1998938825f456409886d2804b0a7c3bf401f8216113c974844b089a12f408589490ae5006600c84051eaa04bc2d9955303ae00942db85d5108a447c2a6801f0032042c4518e11286624fa451c12f0b66554c0eb85b70baa211488f854d1166384445148b3825e16ccaa981d710e20062451d123089a113c47484230c7a36ac2e389c68b67007c00c955303ae167c2d285a31bde248a2a6c5b3003e153400c955303ae167c2d28def126916ce2a6802512c2108caa981d70b7204bc00c810b0baa46744229123043a04048ff830f13a504be0128019003e1534aa981d70216113422785e709fe140c2e381011bde)))) (q (q (ReplayFast.packedGroup 6 0x1e043e781090686030436886df20ba0bec314939d0cbe0d5c0154c7f807240d42548ed3096219641748e7920b9256601c903509523b4c25880750cb2410c0328101050a418407186db0996134417082e920ba18a435b86eb20cd1a1e313828505ce030c30684df208512a6254902523561a1c82b84a9204a189c02f8285208625647a08c7f20c21374170928b20b91a1e25490250c4e00cc24c82968953017c01c9035050a12a482b8687248a37a48308ded89f63d82343c0330f7e44ac8bd8f6b24ee3bd42438f3508ce4172254d04f007240d4254862d0cb200cc1428ded05ba3de47da886b037e1dcc343917b20c2201c77a86e520b946ae24b9042807300e48d58ed30922410a8d5c039235646c68128489208546ae01c848725e246aa01cd1b100723b4a8d8c033068946ae82b861d235646c47698033052f0a5c82151b1a35600e601c9042a357415c24790429ed700cc3b8808c8d3b091c385845b8e62419201cc2850072116c82b44b79ed6387201cc28525863d8403780391e6a010c65481310f621a7481284b708ce4d1482e82bf0c423bd41749015007a090c7bc835f274e419201cc285267641840fe9025096e4d5c01c86551dea4e8c82e90650dca4e7289cd139206a0a14927513984ce4d1c15f83a51d7f48c4827495992b2478450b4df78db2190424d886100ba25761c88fb490cf0a0c15782f9200248dc75f8f608daf190436b8283092a4bb442d916d0c3650cc6fb8001006a3fb476982af10f640023fdc72720291a8e26e868f0dae190430d86a3252e518c40146a38d1e1fec43386a2804b25740128f351e5e3de24c4c4b30972409476984dd0c3e00d40308988a0ef16a40b08530a06710549a44ff186e64dc27a4c04726f93abe1c8838502993a9e0fb89f707c93a0621595251d013a8e4be954c9d0310ac169832104f6104c74089f703ee55b2740c41308560b4c1f28a3da31a41da517c3af1275251e1fb8946927f16a449f49a382c2268a50ec1f52271285e02f8f488d274cd43494965884a25924b0c4b912c1282e159929a93d3123ca3b42498c4e092210cc5bf043127761f48a1693a310acafd49bd83ea48aa3bec4090ef926ee2e38a3c935f05cc7534123a30e048a48ac40d1229269e51b8e8087df0fbc95a49a5802e550a14fc29f137526761e791b0931f10946cf498786aa1c124bed5650fd524ee81985d2846f213c2098eaf046d213e2098ea2846f08dc11c81772b990bee42782fb281924461d7828a85f7213c49d82fb0d3e016411b82390d66244249dc84f046e08cc17e8413109d24460bb83f28c1f1044307484fa8da26344278963066622a44c09439122124c6a8a954c922324ec482c235046e10ac19183210d7246f2427c84f0bfe08d411b8905202e569c7f8898f090e4c64808830d130210ac1914905846e22a4482890d8856580a482c3c1130e51b44c689dd109e260420c84330fd6448c88f8a2d133a544449d88afa4c625d2427c3ab109e238c9ee88a8909f0eeca36898c8c1b00e48d591b487bf0fe41fd890c82ef10b40bb946f082e0f7ca0f88af0c1a181c11a8237047208cc4278309134e2694367944305fa3ff406b891123ae0cdc1d58931145e4f748ec85ab120a4e1c4f449119416250c2df94272985213ea0f884f085626ca427c17728de0f7ca0f88af0c1a17fc00b8027122216c4a6694430d6e1d0c4be930f0eaa213c8d4497d92fa0cf44b1491182ee51bc20b941f115e08dc11c8a1d075610ac4e889a5122226f49ee91d90b56239c9c389ae943b105c1ef941f0c1a17fc11a82370466551c1fd84330fd6448c88f8a1d01ae0bf435b89d1262652dc49d4a1d882e0a2cac585a91439551e2158910a3af0cdc498958b145d26964b4897d066e259a0bbd46f115e26948eb9575261e10ac11a90030c1a181c00b80270d9e418c1e09547061a05dc4d788e702b23deaac5c5ab0515475ea3788af037a181c2ff82350466400c7f79575015a0b1476a868300be00cc04484870d0e1dc48318ca923ae40daabac6070bfe25f434290590dc2411284bc285053a425aa37c233046a0a0ca2d91b6a83f1094526530f8c0e17fcad3966101621a0a526d41f28d92696457860d0bfe269246ac50d149922bea37930f266a235421588ae91ab22dc19b88d4aae710b499a4ea38d663a8a7bfc4131efd4a1e11c8233250d55562b491a891d70eec1d788eaa8df005c01180f728dd554e0b09120aa9f16b42f1546f846e08ccaa7946f08260bf2aa7c2370466102417e946ca29707d48a54f5b802e008c07b43139eb63fdc189903eaa8f244435d8930aa770fec2d58202a7c310b49f0552d8b52056c116551f8b5208b2757ceaf1d45462e1e0918aa8ff08d411b89d128fe51baa8ac7eb2246447ca5b51a1823a4682a89d3131e623c8e17582e91e4552ee21987ef0ece08d411987972b8a1cba7a5c3fb1e9552de4ba952d297d24962d285a1124952b60808134a87308d411b842f287127761fb83f9130d247e2db874891ef247c47b897113b9522625e82bf0975263eb3095a728da263c058868128dd520e2d8820ea8df22dc454833d11a927464d3898113660cf44e849a7a8de263419b89a6a8df0cbc1988a0aa8db1094a364f65861e0c347b2546d802e08dc00e82390046102499a83f301fa0312a2dc6070bfe) (q (ReplayFast.packedGroup 6 0x23c82781c31f6a48c412f429980ce46ac81241d3804a40040339025006a0a7c7b081d31b463ed20e9c29903a50a7e14c9035004a400427d8a1720c10a660129001052647b212fd197206907b6a87939c81eb11a4012c067204a009415b8ed32356019c8128025056e3b4c01a82b5202a0ac47f6828301ea1dcc8bd94fd2732059e22d905c81eb03d47bc8067204a009415b8ed3006a0ad480a82b11fda0a0c11a93af2a323d847da8f2f208607f479a40f580ce409401282b71da60ad480a82b11fda410c24b829e811702049aa402583da059c7698067204a00947bc803f1c6a410c24b808b202a0a7c7f682a504be01e499b80f526aa4184255804d278a04ec81a8a53095a07aa12fd04302ce022c80a8ed3054a00947bc8067204a125c14f8fed0c5e07b471a8f610272016c54f8a5303d607842568e1b206a17b402686d11c763cd2045c1671da60e447da805d00ce409424b81ed004a3de401f865b01161dcc8b68a1520ca48d4643825f1e6a43bc7f689ab20ba413c95b84ad20c2253481a425f80ce40946fd938d1fda4174359825e83db059c76980251ef207140df852682cf38d49b18fed03da059c7b08f352086019c81284df0186189c17381370c1a0a6480a8383209d059e0f68f351c6a4d8c7f680731b5a196c0128f79266e418482182e700ce409401f86db000e40d497e84b1252606f40d58fb5027e413c91a81df20ca4054295829902cd07b602181ed02620bdc98b41ed808601cc6d6842b004a410c22e81ed206a12c498888f283db01cc82784b912aa02ec71a93631fda00947bc865b202a07940f684b9246a419222ec07308ba0754827445d808602ec17bc4b9209d07b6033902509120a640f640258d0e410c0339025006a125c0128fb500ba0bdc7f6939f279a405483281c30c46022c3b9916d08ba137426f905d109a3cd217bc29b208600947da805d00ce409424b80350cb602343b9916d135641740f39066804b00940e9cebf2069009671a807d132a3fb41c89015054a050c03390252086125c01a8083046a11b403082f7004a3cd47b0804b0c9a023425e877303a61d92343ced312c2413a326d0430202019c8128497010604e454f44ab80ce409424b8d98894f0af431d40678956019c76984b5209d019e03384a720ae494c82744a7a086129c9e18fec894f129c81a86e11bfd18ee01c8fec8a4f257480a44a7894e12ae3ae806688d300e480040c185060a9c3c0406781823fb431d8067238e413a033c0c11fda019c7b0864d1ef23b4c0188469095640d49c58ed32002017c82b82a9011a1dc489587bd0cbd12ae76984692002193482b8f790062124c1a244698c9a415c255846920c112ae255905d0c9a415c0608fed00ce3d847bc9337055a405434382a90926191429387c4895703047f680671ec2193482b84ab20c24cdc15686bfa02a14a6393845b88b6419a255c64d20ae11a61548f79006203047f6904309364f1481a93a9209d119e154849b10d602447da81c507224052060c0671ec2193482b8f79007a0304294905d08ce216c8bd92770ef23cd2233d05709563b4c82b829d08d213ec23345299da600e48009057053a00f411d86dd1dea1ee48bd877710b611a4a9189830c823ed4a9b906088d3126c82140c1a0ae03048bd885b08d212ae81a94d3208511a602484ab08c9030614e927710764d0479a40678c9a415c0338fed0c3a0a7406084691da612ac81a904313d2491c70e44698182121c0338fed0c9a415c02d8e3308d214a479a4467a0c2190436c95228183019c7f680392002193482b8f79007a1afc184830f20c2119c82e80c108d23b4a060c64d20ae476c060901488d3193482b80671fda0a747bc803d1dea1ee43bb86dd007240044358dff1f6a40d46f5904e88cf019c7f680392002193482b8f79007a1afc18790610cc20c2414e863308ce3cd493b87b90eee11a4008804905023b4c165886b12b91afe35f905d08ce3cd448e87c18dc2410a35fc29d0dba159677a82e91321019e32690571ef2019c000803700623cd476985650c76015471a82af00e64edc2ae9353206a417433090610d7e46044398487279d019e31d80550c9a415c71a87c11da625641578073276e4d4c81a866100ce41848c08487256249f44028f3510de157435f905c92b31f04769864d20ae15968008de90f8620242b2903513d2410a3e0c63b00aa193482b8f790f8207140df90151f6a0e448008de90f861ddc8b591ee8f8346043e09035094f129c82747c1a302121c15493f10ee246e402d92b08f0352c480a464d8c5a413c25984628a531de482e44a9827e059a060d04f24821c9c8324039807240d42548ed3018240949ae905720861b843268f6109f6418418685290262247479a4529818240942548ed3007240d49ae8049095601d411d82670a52413a326c4a91da600e481a80c1204a4d7482b90430dc212ac142830b1bd224743e08f350f9e119c1a182e920b9030682180c11ec200e481a865f01823d842548ed3050a193436d878103fa3cd40218131268644e482b47818db603047b08039206a12a47698285090e125482b904f0cb20b747da806909a20b8417392371e691a1e27d90348cbf13ec83040c189523b4c3438f35008601941858039206a01d414290431b42415c32c84b112b231fc06387b10f6a) (ReplayFast.packedGroup 6 0xb9c07e8f3688cf0cbc17d445d846e51b422dc41d116e108c2108943287226ca1cbc45d08b608dc1cb445da296116e22d941f12d1116e49b82fb065e24144b3439792c625a419788a52872259a1a3d0ab1e510bde00b8027078205e494342f5946642ac96542b391ee28a2154c2350466516c84b8fee85430ecc90f429f8c8e0a2212fd11f224616fc12f821a85331c64000429783064fda149c56f2351097ea328dc684b310bcae6420b849e390a0b3c2732be903d638c941b28a9030612b8e4081230e641cb83f280cf464c02dc723000100ee09f80630ead009603180c326110006012905700ce40940008495208500e69c895ce8003082c0008ed300ce409401a803b10be1ddc9d78f6110b645b401c9001046a030401290570c36410c25f8c5709f602340488f3520c201746fb8fb5202a3cbc07a403faca613ba01dc02520ae1f0401d905d209e00e4800820b004a415c0339025255641840008ed3006a186c71a86730c8a40d4821803f011a1dcc3ba916d104213c427b85170b9a0964294901503ba3de450a90650ffe1cec8d3403f80b637b201dc20b004a415c0339025255641840008ed30c361b743398645206a410c26e8df91bd900e6033902500023b4c01a802520ae186c14b4001a086000482e803b200200e47f6802520ae191c1058067204a1b8470b8da11e6a3d8417c92368003009482b803b2002191c1058067204a186c36e86730bd2216c42c8f6122da32a481a9043235a000443d865e8077030401290570076191412f403b804a415c3e0803b041603040339025004a415c30d867322ba21648dc904309ba385c82e8f35209e12bc81a89e91ec24d0c91b82f91fd900ee012905700ce409401d803f00823cd47bc8fed055e4f342ae906520ba059c3fd420b8526082c7694293804a0aa482b420b804a415c105829320ba0a648008283004a415c71a80472cda1e2c17882a70716405214cc0250522415a149c283004a415c033902505520a4414e82a71da640047f6901502ce3cd470288431ec24cdc8304167818238d417a92cf20c2059c12fd035095e413a0b3d043004a415c03386a3204903d60e28f788183419c0608ed300ce40940129057006a03d48b68db32086137c79a91ad20ba059c149825f206a498430d829920c21904339885910be44ac3bb95311ec201ec065829f1fda08cc420804d05f203f46df87bd1ef2119c800429fa2f6019c812802520ae186c34e4167804a415c14181668533019c81280c11da600d407a916d004a415c82191ad20ba0a4c12f903509f61b9c09c8aea852700943e0905684bf009482b8067204a0304769861b0552413c12f864500c2216442f91b90eee11d49b285372521059e151855d1fd903d642d877300ce40940608ed3006a009482b861b05524aac9d790611ec213ec12f90348183019c812802520ae186c0b39035018203d442d825f9c3a410a07ac067204a413c07a900100e6097c94e8f790182009482b861b0a0e45b48bd8a1520ca0a4c80a81df087e2ccc7568fec852701cc0339025004a415c30d8e3505423fb483380470c7209849a982e10cc2418439886d9251e417212fc0f52002059c81a802520ae19140339025055e3fb44a8905d05661afa060c02520ae0304105c29d1fd9030607a900100e6009482b80470182413a0b3c0f5200201cc0129057209e059c14e80c1008e3fb20b3c0f52002376c827855302ce21e41058fed008e4bec7a4811f1d02113c12e420ba09e03d4800807302ce4a747bc88791bb6154c12f8f350086255480a936f272d059e82780f52002376c012905700ce409471a82af05663fb480a825f1e6a410c370829320c213c42a5820b103e145426e872702cd082e03390250082009482b861b22f60a841238f7906b2076c105817a8527009482b86e100ce409432092ab0dae4d0c42e84db1ec21f3c410830f068e4ddc28b425f80ce40940fe904283a70d4ca6540f5804a415c14880f5206a410c012905700ce409430d84b681eb00e47f6802520ae191c033902505263d8427d80f520c2097c36c81d28527019c812802520ae368482140f580723fb407a905d004a415c3238067204a13ec83086d925562164895886703a73cd470b904281eb00e47f68047004a415c3238067204a186c07a867310b621648b6912b271a3cd40e9903504be0ae480a8de91f7e3d847da81312366413a12fc02520ae019c81296470262410c6d08f6083a7019c812802520ae191c30d855901eb009436e9056811f182435b4025804a400431d80f503a6023c7698067204a18bc0239369206a413c25c825f1ef20a4c0ef843f01761a24832806f0caa28547b0924d20c10a4e0478ed3209e48ec01283a484bf023c769904f247600949cf83a481eb03d40e9c08f1da60094253900081eb121c07a8fed0c5e074c9b3903483a7019c8d8408f804a4004033902503a64054047848d206a413c01c8fed0c5e3692047c025200218ec12f8fb503a64054012900100be019c8128035273e0aec7bc81bf051e023c3b9877122da44ac50a8a1720ca418487792b71e6a21a482e425f83a640548278025200248c481a825f01ea3fb431782bb051e285c8308655256e1a2482e89892085097e8279231206a00948e2900083a70094800805f00ce409401a82930532074c3e187771012))) (q (ReplayFast.packedGroup 6 0x20dc29740058b7e07c420e84e50af6110c22485f3088a111c25088070b5e219c3f1865d0eea1fac41188910f5252fc4ba885f0a5e053c002856b24a208449e483f5203210cc1468ddb1fe500160fd800d0016001442e8537033205943c38196900f201c2d585a7124d201e25085bf03e2112422387e30cba1fac41188911b8e110c224878b10d215ac42c8807125121a6221844911f6236c403c52d0e46112a250c5bf03e2112422384a1100e16ac3f187eb0f01201e2df81f1083a139422484471266249c2d383bb0fc61faca2c843307f2243a250c57b0b7e07c420e84e5088611242228447100e219c3f1865d0eea1fac40688231122228c6e389df13b214b42978721037e1282433c57b0886169c51f874d2936461c81348078b5e15ec2df81f109ca110c2248447081a201c3f587ef0fc61d9c2d38a3f14260eec3a6949b0e7e461c38390a50e5e0f043388972900f107427288070b4e219a403c5bf083a13944038867947e0eec21983f928b2266a403c447089207c43f188230b5e110c8a044e589ca169c403857b08861114509850d0cda12744069123223e25d4a9f94bf1b8e530c19f810103061ae438989c12af625ca42fc85911f521763c588fc90b315ac3c58a3489cb111c22488070b7e07c4272484f8e0e40ca22ec16908b9201e2bd88070a1a252cb0388ba900f213c2bd894b0da2110c222901b2052201cae5484f909e089c19b88b0909f15eca0886d10886111480d9029100e40ec3368337137121363f5819889cb1f543f1889710261394a5f48438b5a55522bdc57b24d91e2e20e88048af71e2c2b4856f0af610744028a35104223f241dc70b1485208622184490b52056cadb93848af71e2c20e85690af620144ab87bd1251201622484451009202638c944d28a9201638c94550b7651323ffc7d32b1d1fee2c590928f8b206427647c1a8ba4e0a3c5d4a90af625143c589190f7b10b4349478b83de16b44fd85a90af625142248447044e55544da8a01255e16eca0c45458892111438c854489cb110c22386d50db613923c0c3bb089515ee2d6857a8eeb07c422484470b0e1ebc10d47658e76040410e92a30f5a1c4c44b948f0ebf11e493c92e88e7711e48b1457b8af646a2374c6e90c8d15ee2b4856f0af623f436bc5bd0892111438c86e90a7d15ee2b4857b104a1b5c2de86c30dd3459c4498eb08daf28d436b85a7144915ee2b488910f521fb441886e90b3e15ec3618a350b5224a40f9873b1402106c1dd821d033252fcaa689e1061e0fe44e2913b133d1cee22187511bc645943bc90268dd315a42df883103e2112422386c3146a20dc36bc443089214bc0a7815b299a24a2361c449088a062c2a046bf880647a2299c5330afa14d2355c3bb03924ff4395424f849e19f416546a3824208a234ec7070e5d1a1e1a6946707020f049ed467385a60f841a982ff229201340154323885609c4191893107da0eac2c9465fa246447c4574543869a150a32ec44708921f4a326c22f05c61d7a323c57d0af61c6429f41ffa74207fa320c4150b62577231dc07b111d0d1e2d6874285eb0bd41a3461b82d2136a309c5c508ce13ba308c4251b8a537c13883ed0e2651ec191460d8d66004ca4d46078822084a2ffc3e7229909be08d832484d301b4137919680cb0c2c0328268855f0abc7a445e9853a091a00bc0171d4d156600b8f2e813b005c04e4529802e1972293c01725dd145600b8daa89ef005c49c44db802e23d200cc017003112de00b89148963005c4d344ab802e3942254c0171c05129e00b8dde88eb005c6df4469802e474a233c0171b51117600b8c8c88b7005c63c43df802e2cba1cbc01714890c1e00b89ba85f7005c51b42f7802e26f2159c0171441048600b81208553005c3554261802e1b0a11cc017141108de00b8a02846b005c4fe4233802e27da0c0c017142105de00b83068153005c0c0403d802e184a015c0170055009e0548260804749ac39f4017802e05dc0118239004e22da00bc235002e08cc18f803d0506181c2ff86850dd208dc17d823905c251b211cc0231366005c19682fa846f10aca754177807a10d4526403d807a005c14182a8807b213ca368023116e263400b832d1366009ea1c89051285008e00b833905f5007601e84a8802f005cab982b2802f0acc00b81772669005e1cb82b3004608d401382332b9e005c16082c52c821bac34c4017804e008cae794cd029e456420a8237283e08d400b801d047208cc1e082c306f61a0438393a7016e04c41ef949b0dca0c9422d8e6305ed116e11a89f913e627b44d984551ffa3d621efc23504660b0c22d82370e9a1ba419283df128627e450285bf04be21148e443df85ee119c4c083f9077652ea17bc8e7065e238a011c4150b6208dc2ff82350c2208cc01194e50e2240cc6f086eb1b9202b416242b3a83e117423a8469094e0acc495823707be23641dd84330fe220ac4928dc08567129c1cb845d08ea11a417b88eb05f60fec219890b0fda1e7415944a7872e117423a891708d228142d288ed046a16dc0ba8dcb0ba61c644ea884513fe0f04a88825f128511a6234823702ee51fa234c74d08d111d61cb86070bfe08d411983c905864f74afc889f046608dc7ad88a91e4611a423a86eb1e6111d606b80e129d22302234c237002e08cc0118fef05f6) (q (ReplayFast.packedGroup 6 0x103c4478adf14f6108cadf8aa5067e2bf4a2c86b322922bec06b85a52ab5223e53d87e315a6536c552942b0e9e2bf4447833b156d227e21385bf05a656d457788451ba5226ea0495e4911f109c16995b50f3621eeab18af488771d4421d4873906621be2d08af490d71d3c1df8fbc9067108ca7f858702e920867c58dd28fc70efca9947c5867e0cf455295bf156d1ebe11d83668f170fa48b945e18f5222446e3953f0b0f1c4c0c185fc8a9b472457a4449869a0efc20184251bc62bec57a85b723922114423911f22e61e745488dd11b9e2adc1698ac711922bf4223c74f1ffd110e056813480171c1c2a14005800a16dc00585a50892111c0f79328801b1f143d04005801600140068a07088624044108a3a8887001422185bf0b76256c5209617119d110e22183ab000a0034503854d0015110e002800d140e002c2218979077215362a687eb08951536002800b03de112422385e088870014005844313961e2c4ad854d001600140068a07083a07bc22484470faa161c44b87af11361d223c5c005001a281c21695070f1629022f0c7e30a9b16a451d4443800a233c0028443102e256a221c271000a0034503800b07f6164c498834d0a9900360028a3b000a233c00580050bc224040ad85a90886112400688230a5d0036002800d194e256a2f0c00b0b5200140f785e112b6375c4198a408bc3001400585a90bc21e6cab189e5079a52cc4e581ef0892111c2df87d5112e02fca61874f14951786002800b03de00344ad85e11bae2902434c10f224d219e28f8e8a801b07c4006485f81ae21660a79482906f104407882149063540c724478790521a12222c4451c261e1ca4148298c5618a4819455f8906157a3afc0af027515de04a81e28a8b1d1c3a487130d721d7a222c053274e4ae4819400b905216dc222800b106e53342db814f0a8a20c42bb951112a5151622184490a8920de2218449299a053c2a28a34905311140058828844717241114829800a2904a6680052a22256c0a78a3b0886112441488310a5d20a62df81f10892111c41188310fc51e1e3bc90328eeb0fdc3858775086515062e4929908524564a66855909dd088e2d8811d04463c7ca9080e70471145629081af02da4c6a222c005125a20a4002892d0b6e1124223854100161e1c494400b8016145448393bd088914560058837042e145241bc00b000a24b4414c5a1124d002e002800b119e002c46185a308861124a66814f118e14bc41290d48a9b0ebc4f2400b888a002ca6686d72a4205a4418883710b253348ac861b012a053c06b84430892111c29788291032217c4a7854d09da143c285869f12be252c08c949b08fa21b425f485fa99a4564073952108b920dea6681692a42001441b895a906300144188a3b0b4e28aa42cc83712a5002e0058859106316844184859801616f46dc85bd03e2112422387e2801716f40f88005088611242238a3b145653342d3814f001520dea85810f8f6e043c015465d885e048411045458b4219742974445888a001448085450b4223ea3dbc1152a0915de22484470a8307c49944445888a062c2bb85410f16060c4a286c3885a1eda2a0c18b030657ac4a944458aee1b0c22284490b6a15048b388490ba620c62d18a1e900b1c1c38c88668d8715dc0028a3a8aef00142bb892d0d861b5e20a85b11d1a520c02986bd08d618cc81946c38a6e00142218573203915de36185370aed1b0e2d088328aef001422184451c56388c2bb8e1e8cbb20948dd457b82ba19722a6c4430892111c2a64005a98a1d44002454590660f6c4024515920e07c44194005800a14544778545285e25122a2c0050846217a28ac0050af628042a2891903de14542d4815b0886112429788230bc3112422385bb0fc5151628a8005088611242a286c3106220942f0852e8d8715ec0028a010b76112422286c30a8225140c185c5286915162d78515000a053c0ae8e4d13ad14562bd8a350a2a1b5c4a94515906e21a442c857b242214540c189290a8a459c4498227255e244a434c00513f5219e1da872a90bf15ec4028a0090b315ec2dd85bf125214544ab4837800a27ec95d883710b207bc22288330dd2253a42ec66d0e5121660f7857b0b5620cc51a48378af628d2419c449088a111c2dd8719106520362e0954e801b1124223800c8af752a42bd454d8b4e139e273854d0a5d201e0a785328bc71d442f145f38e0e44722bdc5c10b5a178c2f980050af627bc3a68a0d0a1a27d22f9c00513f615ec4f78443089211142239511128a07c4a488a0d0b7e19b424e880d0fc617862d389f489cb16b43a885e0800b17cc002841d100a28942e084e505191e1ea8889068be700142f99453118517ce00285f3067a265a3bace730a65197638585328be70014518874d29451396002856b09ca23e227bc41309ed139650f882112410a362d685de800b0a3400285ad23f112863ae901c851b0014272857b08861124223828d147e257c2d381f10b7e1f8c3cd88230a5a1c1c25089332ac637444f589a902464072250c4430b4e112422381f10fc6208c9f5852e851b0014a2b400d8b7e1f8a002c005001a15aca17878b12ad0596232846300225a02006c005083a13942218449001a257c46e895328b21d3441083bb0b4e24f448383f91bc210cc383954a801b15eca8885748017) (ReplayFast.packedGroup 6 0x25144128811157e53ec081846d08f22b6428584550af614cc24e849f02c600ec338877101110c9e2e48515159a2b7456d85a30b6e16c40f985cd128a47244b3884708ba1c4c6da81b7104a296c4a8851b064d145628a8a8908462b7456d85a30b6e07cc2e6892b0e1a1c3c8e486f729fe05d427c88450202060c38986b92276447c55f89350962530c57145158a2a07cc2e6892b0e1a1c3c6da842d036e258c3c4896906ea01e4079948292e7162c9b64969869a0ea24b3d37701a62afa4b2c199157920f638e871b1079258e1a6871d1ce11a8e21786a292bf4a944ab495d808a520a182c2d70609256e28f870492b3490c41849578ace254e389937692a34a842b3494f8356113a4a6c51f244d252e42887f31d4924860d4892081e703ac0794945882207cc169842b231a25143aa8de129361ad438849458d663dfc81986390e21250e3599148927b490c2b3493985a610acae7893786a65732499c5630e264a8c0809256925b4afc976492b9bc24ecc81949298b42168c62e49278ada4622492c50b233d24860cf802a923b168c54a850f2c4e232223fc47f097902762b6802b013a535a48cd21b0352479a48bc5b7233e1c2c4228847223e20943a396111c71245627d86ee92271094acf49118e263982487c257291655021bfc92328920dfa483c24b228a0c043988e8e89cb533405f85c303ba1392047c5fb011d24168cc88c89203006c008817c91fb1b6439748fb80a2099247cc021028a4ee247bd173108923d6a73884120650bde2e5939305ed23ce386823505f654f4991847b246e01bc27f9483099a11d2477c70b0e5d23b61f884aa91d7453c13e8a1891cf1ae4389827b229d129627184a491c710bc34948dd8f3a1fb40cc4775875a05743ba40f381e600aa46dc5a10b46360a22ed4cd02de11748ac48d9832e48a4007465d8eaa3802090c5a50b462fe206ac6b50d5a00f201fc42f05a610443b1803f0cba048422d80d5224d00fe0cd8169007d233e1ff8204900f115440348c7877232523b1c4112b2517d63b185f4918747246b648398cde0ecc39742d185a220e2460c6c9064519361259118800b0014326403b800a00ea012c0050049003e002800e8eaf00143ab4839800a20e22fac0050be91d8e00287628eb700143ad48bb9bb60c9217ac2f5146522c620686129153355c4b88c04914b0efc44fd5651089220633794b90766523243dc5fd11022592309c5af1dc20844025842d0c26032c92a4873a99a15648ac486f855219ca22ec0eb08b91f16212860d878a43721e5c5b11f650c9e0ae909884c70c9c1318a910b6e2bec3e283270b6e2bec1318a910f7a29ec1e58adf083a3d3457a43cb864e098c54892bb0b6e2bea193c26315220c9c57d83cb0f7a29ea1e5c26315220c9c57d92bb15be183457e8337079518361318a91064e2bec30687c5a85e298a306c32715f6516455b826315224aec56f841d0776242c57744498e0e2732193c263152211241938adf15fa107457785a30a1e484c1e5432788922bf419385b104c62a440fa842926424594a90860d01d62bbc6e98845223e232456382d308ce57340a2865c8c1b098c548854d8852172c706912688930c9c1318a910a9a112456f841d247a21bc56393bd14c61f141dd83f71b824ddc56988490e2618343ca842d069a020c0e6833303062a941e083a28f8b298c37fc3bb1275153655b832708922b7c1318a91065e0f2a224c263152210ee3a792c0864f0c9c57e8263152211245774327864e29ec3a78adf0dfe5a1c2a6843b156d1bfe20e83fb04c62a444228851223e1fcca4084330f02066438983ab14c6279c569454d84c62a4457780e1065e54045638e9d14c50c9e577826315220c9c57e84499ba6153442243278f8a104c1318a9103ea1acc4978449158e0b4c2178f7f2292573431c804d23ee1bfc130832688931f1457a8aef14f611242858ae70dda2b4cab1879d218d1bb649786b322fe1c3417d84b10cea1bb2224c7c515ea1acc577968714f61754423879d2ac62b4c2248adf2d620ccc06b9201154921ae2ea884d90a21fcc0cc47c5956e22a453d454da23e38441e5c227158d098e1318ac707962adc198832f065a2bf456f958715490f2e1e58ad304c62b1c32f87eb0a9a066456f454d87962b4c1318ac70cbe21143cd85bf0a9a2bf419a8aa50a9a2bf4202957f0ea22bec6e98aee8a9b1acc3a7949b10f629ea1e5c263158e197c422879b0b7e0f2c55b8331065e2bf456f8af515de374453d943123922bea1e5c263158e197c42285bf08762bf419a83370d762a9456f917503060f2c1a6842525ee17f47048279251910eea2c854d15f5098e1318ab7114a10ec5698263156e0ff4aa88adf06722a9413883af1261098e21d884d04c62bf43e28427113e42dc57d4263882a1acc7bf90332292013431c95bf04c510ee42688b1156e21ac57e833d15be109c439843b15f521ae4588ab7109a10544358adf0672223c55248b1a7622132452cafd067a0cec56f94db1549223e1a683c10b2521364478adf114a2b4c4588ab706722a944269123223e22de13894b691632294569888f15be29ec211841311622bf4a2c86b322922bec06b85a5122122c644787c58f8a2b7a452ca7b111e2b7c4528ab715de22be211890b1ba20eacab2879a91532bbc07d8f86914b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58c05a842705a625b42db915307560f14b4d85d3108a21243b395b5152a2a3c54394bd150125b611380b582c602d44b689fa816b25b40b180b5080a567c05f83e913064cb43598a010605260e4b680b502c6567c1f4840507961accae19595130525b60b1874f0169247635c91ae8b33011c2cc48658af2171c921921b25d246bc2f380770b2e25422ccc04512464d6a05ac0b520d6058a1c2c17b1ef50a464b68fe0816b26d40b180b510f210142e384252a2256341c98391070a159c2cb85992b9a3eec432933f1c91075e81d82911fed02d64da85cd142a02d42bc81d7097228820ebc9b5142a173405a924303ae4824281969b020216dc2e98845224625d4a88891c816b3fe44d9828f050a1a2c7648fe308f202d403789b8942b2a8c2d08a14944346dc05a806f00e226f250fc5a3093928565548a9914271aec9ea4a1180ba06fc71f4a0d952a22f45424a098e36570248ec91d1509281e4148682923b247454646518ca20a224b1c57912c51cde17e82ff019e1cdc2ce4a05a49237d24fed49b0b6227f2501cf111fa606fc7d04a018d6624bc87791188d131bcc37885030c5211e4240868888df1c6c38e846e93ff24841f349fd804603524fdc4051d7527e6329847693ef0b5c74a49f5884a46324f9d50f0e7927be1af8f8890df09ec43785ef07e527b68e0903a8a4f422c13d852693ab09f44ea499785a610144cb486f86aa09f4437446f871211ba4f5c7130d724eb24f4cbab26f2324a4f2c3ed029a271a4dec479264a26f24f0c6d9207d277e392800093b3481ca6649d7849a4aa24dac163136a1014a1f49d58e3a0e924e6d2050749272e4919144938b0fb416b83a30e3600f24c3c51f130d2706125837e937b171c4dd85030d1f4a942b3871d0d1d26ee23c92d283a706c40e949b98b8e140c2809279099652824c3c71b130d127e164849f058126d61e28162932f45844cb82fe9367411c1488ff8935309348c1498d90c643ec36c910090c71b5436e90fc8f7707dc3dd46a59f2e3c1c0df8fca8d1f549c367461f8caa180c1834607981622f460c4471860618d417e446f9f7600f21f3c56d2125058e1f38add02c611bc2389511151216e48e4884522fe24bc481870d0b12163454484b1090218f20b1c16308de39a4238416387ce2afc1f38ae302c65a1c56d849d8a1e22f2237c46f08e24cf400985c70c3e0f9c0b186b3259a2afc210896709f21c4c35c9511093a06ac1e183a50c0e21e496394fa8c3f058c99e83e708e25a1c5398a5b15ba056c00980830b6e174c42388490f3a1e5449f81cf01ae1acc90083bd15390f9e23883e71cd20f9c237c471267a102c4d443e788de1b444d981632d0e11c417085c707ce26342b68123204e1acc8bf892f1206417c386858b0c3e12c417d863f0902418c81b868f0d4a218c8dc8cad1daa07544ab498d87ce11c423786ed0ec226ca24ec40b04960f04900939b0c6d0f9e23889b308de171c0b196870816004c359849d0ada07540ef81db0c6e0f9c4c692c712bd263624189b487cf541ca8483e71cca0de224ec6b300265a1c2e68579097210747dc84f888df26cc24e816308e226ccb4385cd267a263424385c7248640dc237880322f626e4a8896350836587ca7f81010306257a4dcc35905c20a0c1258fef0486031c30e9027096641624d9c9b91376058cb43847112a61acc2e381ab12e6158c4d985609377058cb43895320a226e44dd84710b8e11e491392790b16147c35984ff2d5e1c3c17d49bb82c611c42058013017a1acc1259201008647ea4dcd33d20a118de2058e588247118c31b8122936b02e4b2380431ca526ce28f96af09021c3c25849ab88f2479a4d4c9430d66365c89d486b8b0247223bdc5b710d51d5e3ab877a934f16942d08be6933f0584116499b8b6e47aa4bccd5d17c6558c69a449f8c5e1a0a12cc2d304b111c60b19511259a16dc2e9884710a21e743f98979132254440b192cd08e216dc2e988510fe6211c3ce84130d66127c8a480d72d620664538449fa59a16dc2e988510fe6127a4cbc04d23ed260e2e689828c0f15b4303499580924ae2278c4f10a9525e656e8ad112f22a3a4c8ca732ac62b324c6cae5208924ce57c88bd1589193e3278933091659fa499d02d09323b12327d019203e124c761447188e2193c24ec56d0939214e0fb94468f1f012402981e28c9f11c40de8537093a121c23c933d035640dc7db8933001201ac3c7449d95ca4cf4822447182c617340bd88530eaa3dea237c53708de11c4327806b0939260e2bc898293131bf42b3498382f63dcc429c85314f229840ac8ad09303130425e862d08d525e620d8ea482df104401580f302de08524b2c303060201444e3496395ca40e24a2c41104211db62dc876c864f4a942b3419f8352067c19349198d5a22d69da90328c0f11e448c4515837206c4015449d800215547db42ad86020c0c15692f8864f03cc8ac4163ad36058ca8883270939127e4b2969b1b8221443f988450332197c543449d9b8221443f9841d09f217340cc8a87128a1bdc1878964864f1734495870d02c65a6c9bb87130b621044108860702da0dd41bb80f303720e943c4827f07d2035488c4163864e2a242118515159a2b7456d85a3116a16dc2e6892b0e0e472437b94ff09f205d4423884b0202018c0c186b90e26) (q (ReplayFast.packedGroup 6 0x21441fc83f70f2a1d9c3f983330be92b1e20c841b18752ac654e85a3010e142c0e38ac7147602d45588ad3883a16dc4b64ac7953a071c563841d016a11e42d185c7038e16dc27c86ff0d720fd41fc83f7235e44349b58aac958f168c5514aa59e9a35f254ec5a3010e142c54e8aa516a21dec58f4aa5810e071c285850f0b462a745528ac7156e2942563c1c7156e2c642db841d08f2171c27c85d326ee1ae44288713235e4ba4a7b85e70fe6165c2cd89511d4a0ccc19781b116362c5458b82330782241ca284ab7883a2472552cb5b16ea106448e8b289547107408e91af0d7213e254ec1c7153a28ec52b4a9d947602d49a74a7b88b2174a525c0b515652626662896d87f21bfa479c5a507f624ea3a5c0d3185d1726211874a88d311e42e384151bc2526c479950f276a08dc90384691311071e2e481c71a26312cb50877a864f171c19341c78b46021c28585c9038e3124688877b8846173427c86f729fe034c35c810103061c4c53d41c7838e17242d1877a91e7526c35486af0b62240c6f085c70dae23ca3bdc9b508f2171c617842101a613e438986b9235e4ba42cb88730acd071e2d180870a1617244b681c70ef628d62e691168ef7021c4b685c90a16168c0e385b7146a1dec4dac42312391d2e23c85c72246447c10e821b0202060c8d792a50d721d2c2b3477b8b462e446e585d3187a211c376879d0ef5071e2e681c71892344420f84f902ea1bdca7f86b90e2604040c189b4838f16dc51a81c70842108c61741c788f2171c2e984f902ea211442388490d721c4c891879d0f2a46bc97081010b2e08742b38c4d1722292c0c1815b038e004a51acb4f163a108448ec6f709f2040448e45c98b9228ec56d444d959a05ec22645c9810e142c2d185c914762afc56c842108f213e44b386b90e2606dc741499b881e08d439f496d810e25b42db8a351a26312c6b5899b298528d6043896d0a16143c2d18d6318a6346c20f895e92db25b46898d6b0b6e23244cdc897105626668e48d6492db143c51d8ae292bf53fc37b8183020226f2408c5a30b42361a294c5c708f246bc95285290acd1dee6e88c1e89ab0fdca94408789aa5a7c04347618b9a058c355c0f112561acc4b6457b8b4a168c5e54087810e15ec20d895e8af7021c26a951118662c642d1841d0b6e175442488510f2a1d9c3f988a3185a1e045c6840f083a173451a83f918360d340b180f11256520c383814f06ea0ddc86b86aa810f13545a79511185e108c2db8d130b46175442291230436060c4238825136e1c4c8ce86b90eda04040438d0329f611e46888d15094711542bd408789aa544468984a3178e30bc21185a3169e16dc2ea88470f3a212c40888490ece2114891821b010e1dec55f44a3969e30bc4d88a4d1a29021e0c281830846168c4db8713233a1ae43b6810129f611b423c8d111a3626c42e687550cda128c0df81c3010e1cbc0128707040237845e344d5aa221354494865f1331135626a84190ec216dc2ea8333065e2114a888a9d0cbe54444cd80b52c61266e2db85d510a21fcc45185b70baa21443f988490ece59a435c85cd07761e045518449183a266c61144498d6624ac22486ee95472e3c5c483c120112a7620c85b70baa21443f988a306660cbc42487670f2a211445e865f0beb17346158c19188e058c3c0824b173a183c495834d07820fa44918707029e1aaa26ad6a109aa16dc2ea84598cbe211222bc45908ae17d2548c92b01e225b685e9482922f1b9c819464387fa0ed4385815d0af61cac3978367039e52e4020845708aa190c430477b8b62266c36286c1095608d43738de089ab54443b08421117a314ca8889b70e26467435c8c4b0b6e1754423879d0ef6307c6e88b912c8617544248795233a1ae4a7b8c4b133630f41da88590b8e26dc38985cd189a1b5c0ae84d512da245a42cc1830362072426d8858933753dc2d881f30b8e1b5c26a859d099a27ec23a81d309b51dee2db85d510921d9c423879d0b9a1acc377866b0ef630f452583b50d3a24aa3bdc16329ee1acc37786f10b8e312c2ea88490f2a173400980831bba135449e81830362073411983bd2402303a3b0ca430ec254444cd877a94f720c48d78578933710644afc5b90baa2114891821b030658bc08085cd0b8e59a44cd895f0d721c4c4ac477b9642168cb34899b117a1dec35c871316522c6c1978333162e2c5435983c10c9a1bc437792df056e004a3b0d5110b6e2da458e85c70b4610848ce85d50eda1ae44228101235e04343b08dd494c704fc0124a4d8b72168c2ea88470f3a2114891893f2706037c1ea876d043606140124a4b9722382c61e4a45861e59a2521c5a3148316845bb44d58a3e165c28d92e10902151c11b8e91218a135487a4a3f8eaa526c6f086310d6e182434a93e8947704746da4a379ba2382c6664a3587764132519d44302c528c609b813b023202ea515c233228928a61198302944b171c3a487470d721c4ca7b84db0362148449ec93d0ac12886a7b84b6942b2bcc35d8ac29403374455544cf899e58ca4fdc475290509961328051009a520a01cc0b5082a16c401c821292bb010c4ae49b98b8e50924dac579106126ce16182c9008e02da4b6d2430ac102d60b180b512da5112437c2d310dd25b60b1874f12d9260e02c929f07c925b60b180b50fc6) (ReplayFast.packedGroup 6 0x47c364951712e304dc09c891d808603f2432c42705a65382408d2c50d6d1e9ea66840703e6109435f87bb2b9d14262e389b9234e16744cd82fb090214223bdc74f081224bc359830305fe43bc15d86f48c1f16dcb1387448beb45fc2a0c70d05f61bc20a1c40701e2183ca2792dc81a303448868e6c810f0fa46cf40238046050c56181432d36008c0a18a5f0046050c0438421142a13e2043c4210b6e021c01181430bea07cc2e684f901a6174c3a7854129361ae43898845151a219423445f58286008c2fa4689a39245a430245f5949629dc2db85d3108e1e743028aec828717d4b4f8023010e329c2fa8c330b721a245a985cd084626d40a189b70bae1e9c3898845108e060c88f879d0bfa341c4b88bcb144a45622fac087194e17d449485f50b421a24011881111921aec44b91750f5a20ac0c189750202175c28889bd1af117d62108087194e1a24011877b0bea318a344c023010e1a245a985b70e9e2472344c08700461a243a79581259928a6aff91b68d1316dc653868916421d3c2128fff22ee258e6208dcb17291a26204874f084258a427c81010d7255fc344491d884a3ffc8bb8d071b962f2a487c5b90ba518f623c82968bcf1ac4737459b90f20a5a186c3a3074a0fb41a9835504f209dc1548a2884b740fc1868ff68047021c12d874f004628d2234c5c7052e3754240851f046d096e011825b0b9a258a12dc0230b46021c653825b0a16143c68f877b18b5096e01196a8836f08cc06a830306020b5c4e3825b0079008e04385a3036e008c2f3847908d216dc2e98845108e0a5c3ce859b084218f22cdc4790e9e171c20484f90d7246bc974910d0de61bc4736859b0cea27d411b44698e9e16c4990952108d1179e3a78409125e1acc37687070dea19ac340955d07d210e41d59690804706dc0438ca7016a150421481f50e9e11e42e384090b4616dc2e988470f3a259421084f90d7246bc2f3910d1cda1d0439f80230d5e4fa231ecc1b1ba22e320dbc5a3010e243c05a85b7036e143c56584210ba624744238a950f3a150454e41b7836e168c23c85b70baa211414b890f14190a5e88f91230b8e18f4a9f8dc70b2e0a5a0dbc5a30b6e1754423879d121e02d4043854112ca168c21080d3233a1c4c35c81b6953b29fc6e88aba836f07d423c85c7235e4ba42f38597036e2542487c087121e2a74822490f810e243c54ec50f0b6e329c23c85c70b46174c4228847109217243ce88250f2a2ca461d842101a613e438986b925d246bc2f38c670b2e166c4a88183148221cc5ce4a41927e056c26f81c90e464f5a487c5b70b46175442285c9010e329c4878a4122b22a7460d8c3b06761f146054a9d8b6e1754422911f0b9a10845124a418b4616dc2ea88470f3a28cc45e8c1b10422e32519cc2b1ba22e72487d4430b6e175442285c9010e329c4878b1914032e349bc94031859243e2db85d5108a17246538409084222f4069919d16522e7438986b926f24ba4a7b8c47084a0efc3c481b1099a0d340158233121d262611a8e8a92cb2804537495f88422c62187d0f7061e3da2462c1c1118925565fe851117dd250e3859076804f18d401341cd8b6a0732431c6df10c523d602688f49197102ca3c454d994e1532134c65304d117a630e85e88d7f109435f48a780e62552418c5af05251d8620989428ba302d4131456185a6237a045cc9101151166215918a87eb0af49b441cd8b4217420e3c41b114d058e0de88ca828734742888d26810f071c0e683f5010e20c42e6895f146614a42e38579137611640a1816288b316e422c969f1311116622c924b065e33ba0a1c4150b9a1acc078892b0ec2520c180890112ca18e40a185210e221bec2b04a339466255a51dc4130d661d0a519c5b9259a22742e984591795257e41881cd16a62c84520877a9063071c0e683f5106228cc11196369063257c20e85cd0af24b3444e8bcb09f2034c53b86b90e2604740db883092bf28ec52f4087810e071c0e683f512be2a746318d2710221dea54ec511066e34724afc087039a0fd42248ae5038e088c1dd895f0a2215fc5fe495f913a2fba224cb730a222df21fac1c7039a0fd4a8885290892257c4dd85b9156e1684b4f85c90fd6228c1978d470ec233ba4ddc9290b6e1bfc1fc83f718461d84620495f92ae4b3455b4957913a2e52224d511039a071c29489570892361c19b8d2092af30cc63189290beb1aec27c45298832106c61943f5839a071c1fa8b2114822ada224c5a112bd0fd60e381cd16a60fd405a832f16890fd61118aa30b4a2c2a0e6c0870a16071c54e8ab10bea07342d1841d07ea16e437f85d307f2112422c8cc288930eec2dc85d310921d9c37f83fb0b9a13e422c86b908922f221fac3bb0b46173444e8b930b6e13e46e086ff0d7221241fc8767089230820e6c1c71562107454e85a3039a02d42db86ff0ba60fe442285c91505073654e81c7077611e42fa85a3039a16e437b94ff0dfe174c080818307ea21244dd91af064e14a43b386e70e263a7c3a141cd953a071c1dd8ab108f2168c2e3889d0b6e13e46e086ff0d7221241fc91af25d253dc3ca81130b2e255c0c181b110b207340158b8b010603bc09d45f59562168c043850f0a1617d462d8d1f14f716e453d45f5838e021c2878ab1158e2a742d1895f187616dc6e086ff1092))) (q (ReplayFast.packedGroup 6 0x1c4c35c957b12e60b644b8491d88560b4cadf89728a23144448e4317a23e448ca5b9565062e53c2452c9571895144601184498ec23dfc35980ef0117047c364850325ae022c19242518a2200e452f85110072262401194c716ee168422485cd0046144401c94c704a22c82224c039164226d422445118046089c2888039151a262428888a515ca5a6c4da48a58b9a2bbc2eb45118046109c01c85cd0b6e047c28890dd299a0eac0a788a5239204e404181cf0f22256462e48a58046109c28894cd029e43741d589ea8a2316dc0118989007224944b189890b6e00e4011896d0a2225542d2898b114a174a4aac03912aa2fdc2d089b4931716dc01c85a51b9626d46a0496d8b6e2ff42d28dcb0ba622946a649258b6e24944b1d40312c5249618494db0bae211442391232aca24943ce953f12ea0efc0c2896d13162f644ed8cd10b4a04a406e802493174de45dd833b175125b65fe93791a992576213874f22ed24f65ca8e0b188124962db87e3226a258a373c99b0dce12aa01cc023044e00e2308c3c50c211bfe2db841d0dfd00e601c8afd14a22bf401c8023124a2b9c5948b1d023e0cf47408b16924b2bf401c8a51004626245518afd00722ca4204802323e200e457e8b17078a0cec58a48ed908e249244fc099027118ce44f8dc884a316e4128460f90a6573a2adc5c71279155620a85b104ab372416c9159272207cc23495ce84a32bbc2ea41b18e62410201cd3d1149a211c3ce8845223e00e430780b50b46008c54a85b72cee2a0c476833b084e2a041e282710c2228240d8855505662574160825504a209922aac2712bc6237c4b692df0e3a09c446f83252af2277494581b90aaa156c31984bb136525b681983f1046a00f44149570913f033c7244039a7a2227c30780b5004600e44c48e0d0b6210548ac8dc9019a237cb3348ed951216dc541841d12d900e63078039113d11a621591e880732114891911f1b8e1c4ca5f86b92a7e060c2d880b51c1a008c2e6803908d224d4476446988d2490c14b489fa7a2183c05a8023108e1e7444f95511315227e0118989113d25ce71b92b31309227e422911f297e1ae46e38713224654fc0c189750202453c13e842b0b9a227cada8ab705b608d443382372d5e162c2c489730ace15e425686ee9313554401148b7a92a520a307d3d113121b4445b860f174526264c488510fe621243ca8afd116e008c62b83f907765aaa62bd443185621648438c1c931322dc30789890da22e8e01185cd147d262657e860f00462b9c6294859882a16c421581f3069a1a1c92d8859095608dc28f871b131121661a6842b0d8e1c7419289690742045c1d5885896e7044408b802a8d3b1a748194b3386723262597c27125f2237a51ec42b03e6104416980f1147928fe21581f3023e3a0451f49fb8b62526c353899a8d0f07cc20a842b069a0fcc16c925b0b6209f413d84ab046a27ec23a86af0d0d2bf62dc85a3149a174a577c9591089293642285cd12b3447c6e38713297e1ae4891953f030625d40808959052d292e0788760842b447c6e38713297e1ae4891953f030625d408094b70856559413d82712b6a545c1e983e308ea074c26d82150b1616244b985670af212bc09a48b795fa183c45b93d1108e1e744c5d66f07762bba45bc02315fa183c2e68af30eaa292c4229123223e22dc42887f3108e1e74184889f07560f044c58a4d2a9a0fe45e18b1f867e2e7a526cbb7174a0cec5f6498b9ba2112c672898b19be143c52648b7916e261257ec0230c1e173457987551c6e44ec4c28afb85a6243257ac353036d2476011811f0b8e525c09b8139099a2472579cae700452bbe2db85a30ba6211c428879d0fe659bc20e84330afe0fe45c54ae7823e1b2409c813710ca53e4a7b8adf808602ea18bd11f224610acada953f1b8e52dc16d81830e260c5c13e823510ce08dc255858b0b1225cc2bc96730acd2ade422911f224622dc1e94a0b823e55da4c2c3d3202e1d1646b83b1243d183e3a289851416008ca21842721ba0eac2d187c528065484a66814f240e240408f925d017611e48d783270d721c4c3078c471856306463393ad07fa08f438588910fb20d9a307c50f0c1d28ce0e780830271282e01184270e8a43741d594cd029e16e42d180230ba627ae4248795039e27a6041925c8287500c3e282d30285261601184270e8a437408f86c925b246bc09c832514164c82432c11f235d1d160118865130a1d145ce89b98a1e168c2db85cf108a447c08f8e8117160cec5c48271078a237c19289eb25bd1d162db84270b462a8c20485d3108a211c424911f0f3a1d9c6e88a33146a0efc4dc827108b21c4c3a286b905d926e61a68c09077a19bc396872f0e261c1c3c4837d2a8206c40bc4985930a219401184271372292c422884710921e543b3911f1b8e1c4c89194b7063254fc0c4818312ea040441287d905a6536cab285fd07562adc56f89e906762e8a4f4c50f104a0cec8d789e909462e9a56fcb9f176a19bc397870b17792ade1698bc317c2190c600498590ca26140114ab1934a00aa551c11f1d01261621385a30612292c42288472246447cada879d2a7e371c1698e0b1ba2060c38985fd19b226142878a4d19a5292e2dc9300946b382c6e88c1c942b1acc73349b98b72168cada8db890cb008c4328427136f) (q (ReplayFast.packedGroup 6 0x168c54a850f0b9e211488f88c9150a109416985270f760aca096c109081208fc22b82df0b6e168c2e988470f3a04b42878a9d0e9e08544b28dc31f7a0e4499c412d88ae08fc16f85a30b6e174c423879d0aaa29b42e58a9d0b2204b4422911f0fea0cec35c94f914d5172e53684090e9e55fc5358fff14e2502482545558f3a374455a88250f3a168c28e815b127e547426b852e847f115c2d18555047e143c53f8db7108a211c88f879d1c162b5c3f185ca847f0b7c22b85550b4608fc2db85a30b9e211488f92730fe908fe2db85cf108a447c423879d0b2208fc9c189328b974abc565459194fe22f45374555aafa0b7a22bc02304c510166648dd1179d0b7e2db85a30046098c18785d3108e1e74b3b802304c6263c20285a3061e2a5428788bd150a454c169898313ea27441c58997115a1b3406a423f87aa51520c3c2df265e22d2084c10908ae061c01196070b6e168c2e6823f0a1e155418785cf108a447c4648c2f023e28f460f87551bc2526c19d8631181e1adc16d890c8aab143c2db85a3189e108c8e68dd3117a1db48ce8713108a345c08086b9224644d4a9f8ce1030655ec1b1c33b194108fe629830f1ae9042622b8187194e0422107d44322b253343d380e705be4cbc23a88b4830b046c1074109880e16dc011944306c6374c42288492246447c3b387c5021247c4a0183ab03ce08fc2aa8185067630322aacc09098f1c64add423f984e0cec60a41e7880e505c3e285cd297e52dc13e85730daa1b6482481e7208d04263e2850f0b4622f4a218109061e306c19d8606830b1c643fa83b50db21cb2084c5b71ba6211c40a8845223e448c28785a3117a30dc4e18cc912ea371ca9f86a100c61c4c0c181850bfa456447a8d0b01ae13ac26481090f061d6c11f8fe086c71734a2184070b6e168c01184c723e21f14a0183ab2bfe174ca668845108e21240a7911f0fb21e540e780830aaa0c3c6158c19188e08f41fe836307b251522aac7c5197615cca8644c78b46008c263830f042a30ea263cc6b14f634c222bd607004616dc0c385a308ae0c3c263855518a6208428788bd183e2a8c61744c78b46174c423879d061e131c28788bd1402047ca018e81146a26e2263cb9d1c16500c62344578b6e168c22b85551aea313c410850f1ba622f46708845226a345a22bc5b708ae168c6358b990a1e22f44108c371546309a22bc5a30ba6211c3ce8845223e448c204953f1b8e060c38985fd1152143c45e845729b647c489a85cb175a0cec5df44579a1629245e743dba2b2548438280e708ce47ca107c42d224e08842c487b7035a136c4418133008a083a128d52113b1061e2c88227004609442c895510b6e061c3a5418da4b60c9436386e6830f168c2e98845223e0c3c38c94550fea0f6c4a085a30046174c4238825108a20bc2e694cd0ae61b5c626814f203a147489e913f0e124ca429f818d030e131c264864b08ad1d2e2d185b70ba6211488f9123189e1d2ca5b82e104e2559434383d28b2309442c894430e0b456407394cd082a16c40f9842d0f6e136c25b88f90d5222d22c8c5a30046263c2db85d3108a447c4aa830f255e30ba137c119113d094612885a30046258caa885b717d215542e98719085e046c4228849223e1d9c3fa86b922f21dfc13794f907da0f8c13e8ba5077a1cb4395866b0e0e1bbc11b896d1d120e441c982290b221c124b6cba5077a2edc5ea83d3294a08f40838ed692c70944011896312da168c2db85d3108e1e746e88e0b10921d9c422911f023610bc0fa8973131228dc38c94550fea0d341ea86b9040608143bf94f9029e035c1f18c73077a1cb4395866b0e0e0e04377966d02692626ab5917892e734ec6708e4708160b4c8bc918d04c125b6653896384a2168c01185b72aa2174c42288470f3a382c6e8879d0b461d2c1878c3d2cde255e21582d3142a13da3a5cc4f226a33822e5c5a31c1637441df8cd48aab2fa45c8830f884648ba128c5a300460c3c2aa957d04a115562db85d3108a447c2aa93e7255e2e322aac5b70ba6211488f8b9917d22f3cb1494bf0e9e102408086b92afe4f1c7b2430f8b46008c2aa85b70ba621144238849223e1e7441287952afa172c216830e8b974abca2a83d527063452187c5a32afa173468b842101a613e42b98d6d0d72172c08e830f24be29022aac5a30b6e174c422911f1b9615549f38719255e1d2c2238c2c8aab17342aa8955989e197c68b45558e9e3ffc2b98d4f02f63e8a128cbe9178e085638c80d2804700e410a8a5f15e6085401c802316fa09445b4811f1d02144619e8b44842b008c10a80b50aaa1442462c3f907ee334210ac023298e085242cc9590fd5085628882510046173451f8023118a144412880390b9a107442c83f907765aac3f582151375216601185112886231412880390b9a308c10a87910fd621648438cd0924b08543f548c584a2249401194c704a200e462580230b72094401c85110b9a085442289988a23144401c8a77007214444aa8023118a089c546495584a21444492c03915b523161fd85a50b72106c2e9893b118a53fa48ece0b1a6d1a265f28cdd1aca16dc34445118046531c288490f87f20fec5dd451184a200e44528511108a4b344874511804609442e685110eaa247421584230b6e448c88f821d0436371c3a481010306) (ReplayFast.packedGroup 6 0x16ac15c8b1d0c8e02c434642b9969e104ca618a5b1122225c058879d0f5a25d4080813501ae0804467814f0ce62d7207bc0f728a6191a14cc56923bd03de323826b016203dc3468337163103de14c83ab066e03da133c26728d10a6610b841d066e2c142d5822d0896562c3f580df224610ea07bc57d01ee0d34a3482d71c1209e411a40f7875615f41a691d8813f03dc53380f714be027c126c1f3227624e207bd45328222bec07b8b7116262ca459d83b9015702ac22540f795f6514c04f8b69067e2cd2055d1350fd5027ea62826b0b5a2a8c4218263013e1b9c05586850cae0a62055c227154656fc528409f85a6104c04f8a530cde38bc52d86ff1da1027e4c182d3082616b42e191a908e203dc04f80ab08f60354215918c815712fc05582b90499027e04f84af04e20b2204fc983097e027c055824d05f21b2c34e802a849b260c16984132306568c8fb92a50e6d03de4c1820b08261d0c72191490496093438880f7019e469a3a5c0b124b91cfe36d90548e0b4decaae46e788261ad4315874288e3104c9af8e8d08e109ae37387050a1a161c141866d20761cfc32d86590c7e195c32a8ff72052000412d806d04d61f0c38c8dcc8e7f104c341939d0d6a0d1a382cb67066e2d42373caa30dce2974336903b0d16082c98c95bc8417104c35a820a8dff11a41e946e78a1a297234ec2d3085624da150c2a111ad15f62be8b4e8b0f161c596833f169d19769b98fb68c8f295c19b8a5a8b0f0cdc19a8b3085bf2384184941105be2c5a2bec3af1699131e07987a288772c6447282dfaa7e298c4ba423f8dce382a096c57d0edd04860118121025a083e2e6865c83cf10a411f41218242079c214812d047e329cb438109041e329c2db8351108a447c41788c915861c646e18183227a2bb2107cbfd0b4a36dc423879d1c1635345fe8db7108a447c3f192af1a4d0486011812d0212362c0f3812104c61edc0c2820e82432fe409085b71b96174c6a48845223e23243f18d2283cf04b416f81e7021210ec34e8109061e0d444228849223e1d9c4648c3308121f148f88c130756131a21dd3e718c5079e16f812d0212008c62f8d8b11b6008c2db81090ba639d442286bb2246447c0f38d2285bf04b408482df08761db41878351108a211c88f879d119224f43f18c328877318c5fe85a5061d0b7e08485b70046048462f858717f104b6011810905be04b437f88db0b42173421d86d70ae65a841dd88e9083a224c44b80f522ce20ac33586470bae11b424784bb1af11bfe096802311b61a769f389288d1319ac375869c825b0b7c3448591025918c6a2181850e0904b616f812d0d12042401182630dfe0fe43188cf0825b1a2408480230b2204b46a446898b6e105408480230e7e1a241a88845223e20bc3a5843b0e324abc6b2913d2b62344a3a5c351108a447c1878c4b0e9e0efc9578fbd18651cfe08480230e7e1d2c1a88847104a0424011874b087634dc2aa8d648e7f10542d88783061e0d446258c4110921d3c3b388050e7d1e0e20a8d670e9e583a384c89322ce44f2344d4031acd0b7e96682df0212008c344859117f11a2644e82dfa59a0b7a22bc7090f350b7e08482df0f061fd41a88845223e115c957834d1a26287434444578046115a3fac351108e1e74abe891d17c91e0e16f810900461d2eabe8d6685bf1d2c08482df0edb16949f38b9485bf1d2c01181090b9a0b7c18788a48e97008c2db810902422fe46b380230212317c2c3c4231b9605d4a7f85871a910b1e02582c68e1320bc89e46e782b250a2075c42d082207d416980ea868b0fa4ae1415782ae0d12366cc2b06723062363c3c125ed1ac661d833d183519ce1e089c08c2315546b84607876a2b322aac70b2bb1127616c8468876f03c41e0824b228a248c16a8475012e09dca3441098212168c2c883b6880b0fb41f1837c876f184401182630aaa042401183b70c0e15540848023069a1034202849d085607cc92d84310b9a192e3aa89fa8c0f0edc303841d0b464ddc27c87130d72192c343842b064a21cc4b4464b95a63322303c5a3065e581c53d8c26893b332419e8d30880b168c197849d19fd0ede2d1864b0c0e168c9bb8dc10e26211c3ce840508b20edc5df833917590ede2258dd1076e31ea325c32f113a2efa308c5550212168c011859104c6510c2d186310b4610746e084f9108a1ae488f864b0ce61844ade889d179d19ce19f83b70afe3012325c8c9113a3012318c4310b9a1acc9bb871312ae2a44318861106660edc2bf8bce8c63092c1e092010c6e36bc07780ff0f11184644e8bac8c0f1fc44158dc08b97035c26b88b68aab04242d180230b22155413185a3113a1bfc5ee83f9288633522c8c71926ed15562d1812d87ee1bfa084c023021204b413185b70b460c3c54485d3108a20bc56e8719227a56c44b3454d955e37445394127a40e56840be40eb81d6463435882a904c24a02075c2d3085a10440f9914905fe03ac43783f30642049c33942f7885a08fe2d8952105ee5332096c109047e04b2293c42513a2563222bc5cd05bd08fe01182630b460c3c11f854d0b9a008c2d18263061e08fc2db85d305be211488f8a951506143c50687f506761ae4540861104e2059c27e8325241a480ca4142df8e9e380211fc5b107965484a66823f08520bda11fc4070b6e)))) (q (q (ReplayFast.packedGroup 6 0x34642c78755298622543b487c9112220943ce84210d76510c5f585ab082602b41e482671ac21b2c333869f1ae61cf40d5870703c2201c6b74267879202b4305813907ae0ffc080831504ce34f2333c6cb28be1cda305c26f0276035c1198207033a199a2c7c58f1fd234622c7cce3066235da22dc783115a116c65e860b0772163a305c8ad2886116c60382270c1631b22c7d443180e34cc2c7960718d9163e523858e88b722b4551889c8343047c2ca419b9af647fc1f4819b0342116c119946a915b22b465e83391a0124760f88940915b0cfc19e8c7c8f171d544544783813e1e0c053878a8887035c221478b8f1622b440b8c6c915b1e2c40b89328f171e2c6808755115a22bc603478b83e20c243aa88ad0f160cf44a083af111e335a3c1c09f0f0624724b1d1ff023a066c0d0895f846604ca48ec91d2c2a31b248ec3372c2a30e23c1c09f0f06510c49c891d148e34cc2fa851105be54ec6ac80d7029e227a48ec1f1015a0cdc4a083ab075e343448e895584ee09e40b549399272301a3e1cbeb0f86338a305c3fb197a0ce468083b90c1525061fd841d08961fb43e38936927b24e419b89c919160ee449b4939866e2f4249bc5bf07f616ac20e844b0516071c11687eb01be04fc8918025043924ce19e8c28924b0f2448683ed0b251e2e19e8bc0836f0fb43c5416b8792104c125834d1c120de4386816b036d247620e825f28d21fac0cc8d0c8f07247419b87831a0124763c18cca91ff15c40f448e59ae61586a09945d1345029e138831b0ac20f2405348e1812a00aa46ac34d27f522f619c8c96814f045c08880a7005522de2b689aa89d3143427448b582d605cc01548ad8b6244dc454d49b295e3782452c3c92af1227e12583cf1395227619f83371915223616a946a90e730e46958d0d075e558c8a384c2909f15b4a97483799c603845f54805aa9a10cc20c8c388fff147441d47f58772325a117c22f04621f823f1cd8f2ac635523e1c4011ba21e743f687c31aee31b465e83b92a991f0e19e87858676328a3c1c7831a320cf4699478386620cbc6bb476f8846257a2f1c5ad0bc51db622a93ef225112ee2b484ba82cf1ae40b34743a8aa2234ac247379d621c64449876710b91b2e286866d0dc51a161e0837a8ce7169c07b4647823253ba305d1350c1519061dc858e8beb197c3cd458f8b561074ac580df01b6156e225822d0fd6448c88f82c9a55e0b221e5c3e32ab1084e2068e4d02da136c10940f78a3a1ffa04fc0f72922027a07bc0f7013e163cabe8b270e9e24bc35983cb0bea2d8a1e5c74f125e1c1c5bf8fb30b3e162c1e58b110d660d64ab181610f361e7c89188270dea54fca87862b030644fc2588b830df6156a2c7c09f01ee55445a480f7013e2d643a784092afe0cb459c43178cbe1faa07bcb7b013e299418b80f716de292c3b08b1101ae0b7c3cd91230b1e2c9c08d8e808b1f1e14740431796de2d2407b8317023610743188db516222e0c6e893bb28a9161e72f9480862f2c9c5a480f70b0e2c446e8879b223e0c5c7588b828b0f2dbc5a483f90b0e2d8c44786871d2e24c22c3cb6f145a06644928b8281ef03dc5ac8b7f085a0474a8882211706060c2bec7190b7611c638492ae81ef2d6407b8b490d662c9c5b788ff08e22c442888b630cbe0ccc3cd8b39241e0b7a288c5ab08320ebc51681992b1608b43f580df01b6448c16444718b6220dc0789033029e0c04383823b06ee2d8c1fb83af03320e768a1836681ef2d641978b6e813f027c53280f7194e027c07b8409170e2c9c1ce8b4908e2109c8a982d324d20e2c2c780171e5a09cc37385ec88e32e1c2048b59066a065459c439d86620cec5ac94db167109ae483839d138103de04f8a65013e2e1c5b7833d16922e1c5b78aa3066e2d6204fd4a9013e03dc5b8841d16962df41358b13065e242c5ad8339075e299c59d8b652822223c594426b81ee2d2c1358b5b065e2dc221dc5a708aa1a7c427853484d703dc5b888e3165209ac891911f2a7e25d4a5f8dc70306040435c8713085655ec8a7827b0c8216b4a6691592a42039c25b83d3024d09ae5a587eb03320ce45b2888f167503de07b826b16820cc45a7426b81ee0cf419b8b3c81ef03dc52d80f728222c745b48b4104d62c1c6e8879b2246447c08f84230b7e54fc3a487470676060c35c87132af62cc2135c33b166216b408f91a904d604e4058857484d72da44218b6b0dae23545b340f781ee144413588e3299a4564073833d067e2c5c595843b0fd6066459f8e0f08e910ee20e9123223e54fc4ba9455297e371c0c181010d721c4c5a3957b10ca2cac3458b430cde143481d40f78a2203dc13542df8b565ac207bd41101ee0cf419f8b0316560b7c0cc888f167d0b7e1fd87eb0fda448c3ce85ab1ba254ec102803705bd09ae19e8a5481ef0cf458b409f813e03dc1358b5b16e20ccc59d42c9aa7e25d409f810511b109ae07b809f0b0d03de04f80f716fa09aca298a6684d72dc45ad841908262c4c2d583fb14ce53141358b290b8a0b242198199085a0eac5b2925509de241c2ac89c085931fb43ce96b101ae0ae608e813684d70fec20c826b0866066432f83ab16ca1e6cb59890684d71fac3f691230f3a25d4a7a96b081ef027c07b8b53066e2da207bc09f298a03dc135945314b509ae07b826b160e) (q (ReplayFast.packedGroup 6 0x18141c2818701c24efc6284605870a061c07086052966223c3c248ab8306053ca9c81e0870b061c07088ab18a210246228195182e0f1c1c248ab830e181407c80e11a7a2494651823d01c2328c33787551fde3f0482c48078e160584ab1915f297118160c380f910e50e1611e83b30cde56220c3c18718520e14070940319c50e165a4860507091cbea7a89748c0b038467194db18fa19bc5a493e719fa2d2466b83b519f21c2c397895910f90e1666b8ccb0d764f9c1da94c322ea33f4449889703061d9c3d68975020226f4675866d11de33e20c3c1870c0a0e143e1c4090329181619d8c16830f0e14a018385030e1f0c30294db0676325a302d4db100e108ca6d95ad06762ebc65a83b50c0a16a4385879f27a61d9c47e48a9996637445d7480786762ce23e1c38508120654198833b1915061e1c284090f8a027c0c391f10756108c2df87c30676573c29091590b62325c65a8cb30b4e1c2c35080d703e6171c2ce84c5144a224444988150ece53b427547c386764f9c65c4187870a456407381868c974f9c6974187a2b2061c3d34385870a0384325880718a2223c3e18d688c970d3420781f310e610ac92d864a90e70384403438581c21e2c1c24807866234621c2cb6f1a7a2fac0ac87550709038640380e11b19201e070833d19e51ebe0ac823d0f5e3db23facf4b1b091f8e09f815f00491f7e386886682ab055446c47afa7fe3f6a3d2c3af0fe919061dd938e8b970fcc18c83a88b0b169c27486410b0a172a320c50d1f510386320843104ce1d543d7833d18da1e9460385ab01c254023d7c4310eaa19041338c290776107433b87a58b621edc10988a88cef2f047a58cf88c8310c43aa841b04ce06f43208d0107f24f9c1dd84331b2a242c6c987eb052e18f460392431b021b5c97946418862099c3208309067a26841dd8937147e2f02320c33d066e332a2adc42b165d099620a85b1293a099226bc5ab270d0b363599615188a0b34269c3c30c9a092c31b809b05aa22d2118c267040a002410bc231013e085c69584130d6617d4a9d82df029e035c18184d3113e28e43208cb489a717d416f80df01b6035c4f184d70c82355464b8719015a52b495142178462085c359809f09a62724439834d078624dc1dc8c8b015a193470484d99c960b5c386897689a7104c359809f09a606ac2fa953b05be053c0af80d701b60c0c1f683e905ae135c1e1926f2c8a0e8c332823489af0fa41f681ab0b56278c2ad86410756325c1cf80ad049e09e44e244d38836104c35985bf0bea54ec16f814f01ae0c0418193c307da0b5c26984d7078649bc9fc870d046a0bec37793150cb64b7a26bc1ef0ce61f8a269c4d909a6135c8644231813e510c5ef823117a10b663db834d078610b4956816b04f222aa118d443069a0f0c35982310e1e1c3425882fb0dde19dc33342319c12199a004c09f04ce081416c823100125854166460b8e3250749574535a51a0a041d442cd98720ccc60b4009813e0b641ac80ad07920b341d785ab013e182c0d585370b560fdc04f8c6502c21c2c0f481e10ada1d7462c84551f8a14d4004882d104a1e343d287df10fe45eca09836724ee1cba305c41d0c150b362099131059a162451d460b98d2554c63242cd885a54440d183c9061a543c94642318b5607bc1fb84130d66085c20d85bf075e562c402822d038e035c06d80df0fd6054c1819123059a25d43f0806304621d6c3c68a2d032d0b66a218bd10c162e6ca8882d88c17510c5e894430c16199e1998bae8c17510c2df83af07ee104c35980ad07920b640d581e903c215b40a78bf317fe115438583690a661c4c416830d0fbe1ebc6d742d9a886300c38c92af11261d9ca204205813e099c10287832466205c20e86670c160b6466b8c290786223c45683b918f90b6620e890b075610ac40b83b9115e311460b840f069a02b4138831b08b254ac6e2899d2c8a0b0433b81a700561c7c2f782d92319182e33388170612182c4d08c29075e24da305c667075e182a333c8170f062f045cd85bf100e2f7c5ff866718061c64758851d1126459c29f811f0d924c72333c3c3069a06ac6e28666915b25f421948078f062f041ac8807180606ac33380ad079209c4a9581e1058219f447d4807875e205c5cd87191d620ce44498baf0ece02b4a95866b0e591e0e2d884150422456430d8095293108161028ccb013e1444686840f069a0f0ca728bd10c160ee43e48c8a8c1710744854511883a332c1d7851112162f42288c359199616c420a821122b223d430d809b0672322a102c09f0c1614441978cd7081e0d343c189a107f616ac32085f518fa0814056899d01ae04d4080811902264a8c01587191c7a33f23e4d4e92c16044cb3a4511865e14443c1d615185114464d085108c17027c305832f1782539466b473d83e2447c3f08dc70e2a3a4a333c339175d182e1ac832f178216c420a821122b223d430d809b066631f22bbc3c311a9066e0cd811d01de0284099426784ce35a46c6833d19e60cdc5518d2488b70464099420d81e2104410681690ec627c4099888d062b0464015426788b6099c18a8aa307ad05fe077823302fe15da2c7c2d322920bf4ab3813287af328c68c83351aed0c5667187851aed099e22d809f0b1e029c22d809f0b1e02b4133896318a1099e22d809f1aee) (ReplayFast.packedGroup 6 0x1acc004808b9efe1d84026808a80130674070809f288607fc0d18009046234f45f58d691ade1c2c0b082ed01ae069c2b094131ae61e7c41391e51ac202bc2b681e302fe051c1f342ed81c2027ca21823117d634f46b781610e16067465183b307fe35a40ff86b3060208ec1b387dd103647943af8d6083471acc20981a3226254443db85891476543caae83ed07d214d2118c19d0462093e692833319650026628800918c1069e0d383da833b027c05680e103fe1acc209824f125e240c4f986f10dea4ed42c595950cfa00f437d94e90c8e04e407480ef046613ec1768571033a1e121edc19d046500260048c44869716a46c242ed8b8e24842b3424f83fe027c05680e10d660f24127826706aa53a4323813901de005c119846b033a148c3c282cd0ae2171c38d895b0e662542166c681122a12fa133c4b105f63d720b9c17318a1081604a845a83ff038420982671eaa027a0dcc0ad2acd021e3a780bf010e1dea0c2c11f0b1d05ce04f843104ce03846308009059904b6a2180e1825a0384223817319c603840dc841d077606141ed8676830b05cc6148cf902e6038409681b919c64f9c67e841d07763d2c0c28bc0837305cc679812d01c2027c0c6820519c506363a7967c82e7038409684472c0e0bb46288173031a2fac6b48dd10f36448c1e88d730b7e17246b08d6f037a056c22a857909423dca0b9c18d01c205cc68c842b136d05ce0c68beb013e04b46b78401081e0c241e184230b7e0d346b481b91ae638f40d5834b029e05cc0ff879b223e52fc3a386b90e261f24a7b83a50f1200ac43c83e928d6033c970434b83c202b4a9c41b99ad21c64957889111261e748b387c903fe22ac89e41418282108c2df8eb10e8e065c38a834b0f190636096834d081e03840f985b129ca027c10981b91a3210ac3438117031906e62d8812d042635bc07084711ae606e42888de129361a64387870d0d5220f4af982368a2304b40708511122e53da238c5bf03161c64238463188461c646ce41858a2240cc35781850e36219a288c70f0e1a0612176c2ed037a0814630812d29ca06f41028bfb078636142d48511077232cc447832f1a4914462df841b144e0fe4219828b045a08840e387eb01ba036438981832246447c164936f1a490c8e23a94cc85db027c19782ed083a0fe419185111d2e10cc3f6879d067222a2288c3bb0c610c8e6928bd10776242a176c32f013e0fe409680e105da30e41dd8e9b0f862012176c6870d920bb20c2c5b105f653dc109412d825a03e40c2812d037a338c1028cf284c30444a8b4185825a03e40c24221a7ca112a0c2c12d01c2061469e8d512c2a0fe4622832f1a1a08846aa88bd085602b41e482712a560c8c504867d04c1088620d8719272a4a8c0c18101114a22f20c2c51104420614096472f8b52267a0c2c1bd01c206143978d6f1ad22fac385941502c21e7c3ed8827297247946518e151ac11cbe1028bfb1b0a149e46e95628a2308842889511065e35bc2938d688a2308840968309037a14440d5872f1ade35a46288beb0e1650540b0879b0f3e447c41394bf0d7222dc8f28d608e5f08145fd8c611b0a17d4ab145118a2200246b7852797d620dc472451197f60ec66c287ff1b11088609684151eaa09940968783044234f41978d0c844306f48ac94cd0c36026c1108783065a0612110cca3040a32ca0c2cd190a223492096c0e1131e04b43d7812d19c634f41108ca3047a2dbc1d882650fad04b609681850442107466b83f716920eb41e98527115a531c614418584420614096872f0f22046c6da8339175e379c65c479187a63a5c1fc841d115a1e42397c339167106161fc812d0442061474b83d3083a22b439747af97d6338c69e822119462dbc1d883d30f5d1f5e1e98fda8f23305c5cd87af18891cbe19c8c168c87108c321463184e218c2321d123223e565a318c41d246624c46148b9b12163182110c0e1141604b6ac18221025907fe5f588370b56081a096c1ff19c634f45b78d1917d60564096951118a208fc6e88d68847f1e6c3cf91230f2a25d40808a32825b34f45f58159084235ccb048c51085a04b20ffc23f2c0e107491986311a1a30e45e8819902b21fac0ff91230e5d18c6318832f19ad18c60cc87ed0f3a0cbc5e081592a7633ca293ccd7145a33f211fcb49065e2d62110d58301c218c4293412d9a7a2fac6b985bb0e3204b40c181c9823a0882096c159039204b411f452781c2149c6718d1918a216fc2108b6f1a7a35bc0ae96091ea235cc0c48d3d16de35bc36889590f221f5c411887d0c8635a2293c52718720cbc6144527813e149c6868a2d03321f0e42c8d2e8a4f4f9c1978cd719fa061e42c819881c303840c38d772806149a3c3c70b0c15149e0c38d590f8632f41d991d501c235dc2938787078e3f6a3c3ccbd1ab2340413288068a4f03840c38d7711b21f0c8ea8cbd170e35642048d01194e047caf18c6d11aa4f9c70c8d950a4e1e1c403cc07100e364a3c3c0e1030e35dc08f88d523aa32f4204878714523f9418c8865195523663e181871a0232f41968d328f87061c07087c31aed2356910934b026521ce353907c8f0b02b4899418781c2061c3c28ca719c51e163c28ca7030d1e160c3822710e518161de83858cde03d2096c12d0f21061e1c280e119c610247aa8186870b))) (q (ReplayFast.packedGroup 6 0x46c0ffc1210b6e329c0118b6d0e324abc449916723fe060c89e8b6a839b008c2d2821504c5046eb03811a839337445a3416d814604ea08dc11b157a046c0b681a58242295a0b6d4e52d0e05b42c8826282db539453796870b6e10740d2937711e61c4c1d58e4e82374ef408d812114b1046e0b681c9016a098c2da94e52d0e174c08d884483935394b4384312c320f3c9bb871313cd05b60e480230242098c2da88e91126459ca66952114c205b41ef818329a10726b438419039204b42e841c982424d3a0c3c419025b0d44acc88448237447c47441158496102c1bc8e09029e1c1c0e640e1a07a124481740c79dca3c1a040c07f037501f681e9053092a4082028c0a5013200aa004c0e10826014404081f500120b4c3bf811b085e096473b88b306423aa407782330cc209cc03e80d50d461c14b5140098102329c0e480e10102510c0288009037a104c0c380c70d6624bc48181b31b9e0b540968114836703bc735411585aa10b42c4858b08ce279408a8228825b10b49e6830101de119c09640c78392031a0c3c1c90eaa02040fa8051001206f40708413069a10b46e78fbb05aa06cc11a818704ae3fc423387890cca0e7a0c3c051010210b407081f508260d347dd8009037a06cc11a870f0e1a373c16a86b328860c040778467025a061c993896908de4b2498a86ee830f196c0c3412d869a0dd40bc8789025a0e7a0d9c4131b9e0b54216834d0d66510c51d858b0b1206cc12b8467045204544f2837113260e7a0d9c301284203bc0d941c980a20384040824b03ea104c1a6842d1b9e0f047dd8e09046a09e49f092df262a0b0a0d9c0ff09dd061e33086ee81030144070811728060202096c01b2615045e740913b022e005a063c3d7113a34cc1998cbc81030144070808122fe031c3598541125d031e00481bd010204b402880e1018e3a5c0ff81b307ae10747a5818683672fac5fd893d180d031e71b917f069a104c170828304960f047f7932706f61c3435e9027018e1ec489581b307d239c413c92df0cae0b0a0d9c28308260bfc17e80d501de18fc13c80ff0cba400a040c009037a038402887550d5608ec11f800901c206f474b81ff0d6607240d980d701020c049e182f4847f0b5c1f486b32402092c1e080ef0c6e3a3c07f823504f21b1a11dc009037a014407086b3082619341818e9701ae07240ffcc51173654b463241c9837a3a5c0d9808103921074ac541c99ade056c11f893e83672fac3338bd0830f22746c940c98e420002040cd690a521fd2028c05115460382028c0e100a21094040874f2b3d02060288ca700a210940709443001206f40648d4b1a1a35645ef8c4527ce1aec2d58d5522ea52fc0c188911126225444b879d101e1d9c3b487ad12ea04044de8d430cda14343658335192e0f1404087130e5a07040e184a504010206209951b07460e94240808106aa2bd2064c009076a038402894432bde002417081b302b207246308187069603220e4c0e1288606cc00485ab1c161e6c3cf911f104e07246368c3908421aec3a48581128631920e4c0e100a2510c0d980090b5657bc17081c90193382c3cd911f22461094a9f94bf084625d46e381830e2603241a4917307520f142cd40c98c92382c3cf87db0ed605641ff956106ca0f7411586250df20324348831105a107262d58e0b0f36447c89185bf07a234bc7088d94836700245fd8c0717a22e6c9f385bf0d76300c70891751122225c0c188250f5a25d408089bd17e6128c5ff41879a4a3184afe8d8880a30384028844900a2038400481bd08263a0408881170eaa005c4c2869d046626a401540f1823e0e5c192408b8cb2140a028c0e101161acc209805101e2061c62840f18116014409680e10d66104c0788187188903c620e80e10d66002420980f1030f10b408e81c9036606b41198301060604d402389c681e3318426b8b9a80a300240de958300a234f46b4812d17d60ffc0ac85ab047e080a028c08b0012106c02881ff01e22f7c18b878081e3002420d83171145014620d8009037a560c07086b301e2520c4958301029e1c1c11d863900a24dc40c393e71aaa104c359830307d20c0402882670c061c6c90382ad1389061e1fb839d1145022e0c3808b2c0e3142045c187011507fe0ff8d24830f00240c38d771a3234f46b494c311221e74096960517d5061e0de824f066e34340c3864a849f06f46ac8199145a1fac4ac8d94840b10ec2c241ff97a2135c686408b825a00240de95830116544461c8b9b03fe3192045c009037a560c102808b076224e2102cbdf1aa234340ffc4191e95022e00481bd2b0624e42d5938707b21064aaf8d2a801303840ff8413013e00243a7818d281e0d1421e400981c207fc359808b0011078e04a817f8ada11fa0b9c205138d0026070809f02fe002416c83c302e6078c0d380e101d216fc0ff8d6f042e35cc38c851d1d62224c8b3853f08da08c408c813109520782118d2d30a0628ec36086c504690796103814f03ca07840578570842f1acc71e82330232120ca7b92d30d821b1425541e381c207fc004809f0d660f0c4d7817f1ad2104c18083030bce4f0c0d184510ebe15c20d1c3e9078606ac71e9645138a09fc4e3419d8d66193405683cf09b2221a0bfc1ff01c200241ac809f0d660b642698173042e093a004c0e103fe) (q (ReplayFast.packedGroup 6 0x38e00f80db2d42038c011401380261bb2071c41f0b7238f437b94ff0ba604040c18845052e213c27c848309021ae4071834d0786132c2668ab081b7046c00f806301b6008c0d1840f1c7a07943598217036605cc18141e58b6e008c0c881a31252103c20c85d3108e0cbcb10879d1716308c05683cf2a7605d427c8013029e1c4c35c86f303560e941589326834702d4b2140db8236018c00f8c4b004610840c88c4d0b6e103c2d1817523921c4c423879d03560f0c3c4966f07d21acc06d85d0824716942d08b9680c7018c00f811b03460794091824f04ce301413fc5a504e7107c3694267803e018c08d81a302460cdc127cbe90b4a284c6ba424582422db211dc1130a01048e0f2811b003e018c0d18123046f107c96686d283ff16940e6c5a11801048e0f2811b003e018c0d181cd17da169420f85b90b9a53fc37b85d303060404423879d004635ac4278dd11ae2358c672845502461d5481341cd803e046c03181a3039a007a06fc0df02be08020f2c11b003e07946358337189d079608d801f00c6068c207802303ca036419b8c67173a1684925857f26ee211c1d583b90e261e7460c834d03560e8cb58824b07d2571a0f2c11b003e018c0d18c53039b269c50941a3839a068c6dd812116da0ccc1db8b36839b07340c881e5066e0cbc67f41e58b7235d46b68905239107360c88c4f065e309c6dd81a582422c920d1cdbb00450646a72802281b3036419b832f185503666298331183d018e11d8262803f007c031906b0349007e0028d0300c60644a218bc5023630b44d68d090b72007c8e44063800a068c5e28cbf0b4a046c0028c2d02aa001468480050b4a046c61685b9135a06940de91c9108a211c891879d2a7e25d403180d8836f106c2d285b92392587ca7f884700c61e7406c41a3800a06940d18d0303225a7c203811b185a0994a6691590c36108c0968175012a342c38983c71d760654493874f19021a2c91141a3800a32fc1fc811b185a106c0d281910b720994a6691592d3e186c49d83b9013632020c8c005157905568348350807702b4a34401f8b4a106c2dc8845108e448c3ce85d9043a44443f196b0800b069408d8005003e53942bd8832803f007c61b85b529ca2e342d283cd06a22114423882f0f3a04b420b83d5040630d40a794d11dd6060c38685fd28964bda00fc18d186a1684a728b8d187616dc8e48845108e21240d5911f0f3a1d9c2fe87130e3a1d1c9d683d50d72080c0a78eeb0e0e08d442e84cb25d230c2002c11b000a007c0d2803b29ca15ea01dc03b0836103c2dc81a50ba6211c3ce94e502aa04b40e64155883604b42dc85d3108e1e74b0f841b29fe018c42281a5037a2f3c66483fb2d620b8c39e403b9a2e404c42291151a29007e6178c37083a04b42d08c34800b007c0d2811b007606942dc815529ca15ec2e9884503220014359840f078606dc06d4005834a53942bd85b90ba62144423879d108a447cb0f841b29fe018c0f881bd09f205040d183fb22225ac43f3813f006e030c00241a3883653942bd85b90ba6211c4288175104a2054422911f03e22f345d983f912761f9c172872305c62f2c3b68bc90ada15120c8c57b016a106c2dc81f1034a06f42e9961f29fe2114423885100c6447c3ce814114de0fecb588aab05c61f9a0aac40f0b7214dc0de89b11a2a16848e484230dee53fc422884700c61e741e181b729ca2f1c55f80d919821acc06dc21706050366200812901b2080c01b8154807738f4617840f186a10742d085b7249605d427c88470e261ae41a683c303561e741d294e5171a23cc88883b9029e302c93793f9133a09dc13c870d005608dc267803c803f046c0d2803b003e036a08ac40b0321007e0d294e5003e346c6988bd3083607fa00fc1a5022a539420785b90346106c2bd85d3108e1e7400f81cd29ca15ec09641cd979e079488883cf0323092c0a79326803f16e4a72857b0ba60cf4423879d003e587c1338191039a25fc0c7953b049e0b7a0f2cbcf19120ee44794191a9ca099c2e683c3039a16941fd8db72c3e007c423833d030606440c7879d12fe07948888037048a030c3ab4267867a33220d1c1a529ca345c5e3816ba0d236da08acacb034a2afc13193cb067e0d341e18ac515862a64287811481b730bc61d8c3729ca2e342d28db7108e1e7488896b1067e053c06b8c0b113e1ac201dc1a50236068c0d285b92d3e174c422884722461e74a72816b139e346c6938bd30836587c2ec953b05be037c06d84f90afe374401d83b90f963aaa0b5c1a504765394b4f853704ce16e42e988452246108c0ba8e752a7e25d438986b9030604041e18297074a24d4241816b10f1099e2dc969f0ba6211c3ce8845224606940de82670836587c2ec81cd067a018c1fd91112d623314663873d027e057c06d8e75000b1a4400242679a262f1c4108cc0847702d49e541a39c7a14dc2e68c2f1876103c19f8c0b069a26743aa833d183617448bf824b0346026c51541a5834a08ea127c03700490696a0181a4847f23dc2e94229884a0d341df9172834b008c1148121034a2d5a0e6cbb3067a2f4a0d2d69f0b21046e9de811b039a06946538228834b07340d2423b82422d32114c121169d07369de81cc83ff169409641cd823607fc0e6811b024208a40f38a4e8453048452d41cd839a) (ReplayFast.packedGroup 6 0xf241ce423f8252048c0db4129824629dc53680db277a29a4094850b14ea08fc131856d0e7504a62dc96870baa04a4422833914de190c53541b7a77a036c54381ff151d04a6522962e81bb2114891953f108e1e742d28401036e04a406e813f224607c4211822f059d0d2e9de80db06950ec620d85b9145d0ea6197801e8743106c4a5439d8b260fb446f436586ca336419f8c7086cb0cf4599434998ce0cf4612426181b21ac2091d3bd01b64b340918261069216e4120c5d3108e1e74120426182464b349de8b910b72174c42282610cbe2f1a130c123259a4ef45c8842309f21ae413042418482337cab18ccc848337440db8d6502c234da091d2cd024616e420d85d310a21fcc752824082474ef409192cd063509864b8842b04c10d2e5c88349987a07fc6264345883616e41fb8a2e86370fdc188c5b7083a28ba120d3bd024616e412085a50635090620d85b901b62f6c5da85a123920fe4369893b04822112091c0db0246307420e832f062213e218dc5d3108e1e7489296b08483090400f43118672007c35c94f918190bb65c8956318990b964748ccc847f29c45168a72842b108489041ffaac61e74423886b107506361e494de81e3544413140e38d06180c07840db86b2036c031811b031a0854002817129ca038c5cb418d842a0d6406d800502e20634a7282e50b42269c1978bbc831b0d6406d840f042a018c0b894e5079a06341a68425032a08fc2cf85a103fe55145d587070e3245cc337887d0e5108fe1ac8063084a0d340b883cd0b6a08fa10ac5a506b2036c031821500090b961ac80db00c6001420f812c82230f3c1a6827106364e04afb802b0222395216cc3cf081a0d3418d82672702474401541eb8b62526c354899a82eb0d346e240db82e253940f58175044e05c406d82e5183e1074091812d0696309a06dc22703d605d461585b7044e07ac0ba8c25081e05c48e488451092447c3b383c305b249bc38380db184e23a4a598c1e81b710ac188894f01b6302214ec15519c105d61a281eb177a16840b8842302ea04b4389894f177d07ae11381eb02460bb41a4822702e20b945c8937706721c4c14e434985da089c0f581230692089c1a585b70ba6211c3ce8dd1083a04b462f434b82e2103c1e182d924de1c341a693f9264e4e0421581ab13aa17bc50c434982e20b942db85d3108e1e746e88c4a85db089c0f58349173a0bb419e8b9086930d24218822703d6048c20781710b9a1d541a683c308560b6493793f90e1a0d2c13e8e3714310d2e0b8834d078610ac4a983a08693089c0f581230b6e174c423879d1ba205c411394b318950d1621185a5068a05c2172c40f079a0b921a2c17529fe1c4c0c1844e83d7223c0f5431788461512188c2712c890b3ea9f802512e907ae0b881eb081e0d341e182d92a7107ae0f583c302e107ae0b882cf03d6103c16c42eda96605c2172c74f1f790b661a6938104ce22d2167c2cf02e21734215834d2702103c13388b50a861c340f081ab0ae2121c8a8834d02e24e0413388b5298200b49fc932708560c240de85cd0bde286431f827d0eaa3b5480b888920050b3e2e68171069a4e042078267116a07842a1932727f206ac3868de50ae210ac2f7953d1431099e0fc849c830f153456d417182e20d640c381170321083e0008fad0a7a40a20c8c171016a0d640c3913b0b9a15cc7164171841e04841ac81870322008c167817104ce290c20e81a50d0e0b5627c81750dee5644a7f41a580460694168c92902590b3e1ac8187041e2574133c19104cd05c60c88b1d16da108c0b842b1885609ec4b442ad84fa25a214ec459171109d60c186c6841f008ca01820e84cf048411b85b70ba604844228847223e1e7412f8eb10393008c0b981c9161d097e5908b011ba22c5a127c83f1fed08de2d285a3161503c613a80f0846312448764229808e593210bcf7b038a3b520f2c29d207506de20085a5040506ce1e09578834719e433f803c833b0b4c20591ce83230d6411381878242061c031801f0236111c29b8425077e06740c881a30452211488a8db7161906461df834d03e6510c3e285b10d7e4564a66954525ca064443d41a39652287c590419d869a29448b98845222a29820c8c6012519061e00f80630242064452181868323007c090811b163a018c20f817196d205062d1812c82133134071c5a10429036e337942280c7018c2238039803e018c01c93bf02e6042450f8b848073018c06d93bf0071036e0318023031a018c01180db003e038c1e68141083e4b34a7f818301a61c4c2fe41419c7a05c4a5a80e701da136c490809503c1038e06d8023003e53940de968702822be405a80e2828302d420f85b903e2284c53f8abb23920b3c20086f729fe21143f08105223e0502071c3311569036e031801f0236036c01140a18142238206dc18d0b6e318c46488971056472462e406381b6018c00f811b0322068c0d980e304c60cbc613819d066630520d9c5a3021209cc59241a381b6007c03181910236313c0d1841f0b72098ca728be91186211442391230f3a08746e8810119c208c40ce88790786097a0d1c10916d9064606d826300c6007c08d8c5f1ace05cc0c88cf1033a0ccc658419183222fe40b981bd144606dc6c14191a9ca05ce0908b7881c7168c13940db81b6038c00f8191046d))))) (q (q (q (ReplayFast.packedGroup 6 0xee55180f8800b001420d803b17c22ff42d1835b025a018a01dc03b02fe287c00f417f800a00ec2d1850f2c5e040474080f880772f641ad801f00c6232444b882b222a2fda002c17f171e0d6c00280f906662e244aa803a86b7045c07c42d587920b545f3434b8ebe09bc11942d591a20b540a78be303c2069c3af42458046091218dc3b511dd0c5e1f68704848310441204173804605ca01dc3cf00750b962d4937481bf169c06f42e38b7653420cec0ef033908de0908236859f07dc34e425983ea0962031c35900c500161ac8004854703a44464121837a048214ec5c712a10a5e1c7846e848307cc4fe423f88260dfa11ec1f711f106360cd80f882ff205c08d4167ac763f82091c5b920e5042e41e83a4821304e42ac813a81f303e40c68109155e059c0c6810919be4ef460f85b919ba042c091817f104a23b466d4167831a04249de8c1f19ba168c14e4123831a042466e85a301b6333408594cd22b2053c06b88d105c633840bf8cda8213048c06d93bd021606340b396a102121b5c12085b7047a15b42e98845223e0c5c2b682972ccd08f62e98847104a2b3456e8ad90e16142c22a91e510be4fca084c18d2d424ef415185d3108a447c0b382630246036c11e82411d620a8c2e988490ece098c61e8c4d0e16042461787191c2a1cac1d98c0e847b5a8415185d3108e2094422911f04c63ac461e8c4905aa3132091c18d02ce4ef462585b91aca47244238825021610542d8818d1aca036c69b870b2d4253348ac8dc9029e05a4067812282cf0b940c696a102164ef406d8265299a45640a780d70c360b3c0bf823f0b72174c42388490fb22054412876702ce0c6c69c8d5d0136327c1d98671047a3fbc3448fe486370b8c69a870b2972026c64d4167863635c40b38d5c86370b8c6b18d350d42143c38593a4859f042ca6691590c360b940c696a1277a036c15185d3108e209413794cd029e0b3c69a8d5f11a23572172c10b031a4ef406d8c4b1a6e35942dc870b2392211c13294cd22b21f640a7861b2972026c64e4123824614c20b3c5a30a16173c42587690d420cec198866d0dc6327c0b38d1485ab1c2caed42cf8546168c28585cf108a447ca669159029e035c171823f1d6235b2151c5b50b72313a11fcc4d05c631220dbc499054621820c6c2cf036e16e42d183a1047e063406d8aac859f06dc0c682d4847f06dc0c682d50b460d140c681b702160b54a66915901ae053c2dc80db059e08fc422817f223e0b9466a42d581b623146688cef0b420ec211fc0db19a60b8c66741b7831a4ef461185a301b60c6c60e418d869606342d181b701b608fc2d1841b065e0ce400f8a9b04e20b521a5c1b7031a4ef406d8a87033250143f8429781664f8a0dbc10b031a06dc06d8265299a54848ac814f01ae039c30d89210696106c0bf835b1d4a120c14b87ea86b7106c2dc85a307f20d6cb0f893b02020ce419783ab192655e400f435b85c60ce404d8c8e8697042ca6691590c3606dca9080e71242035c0b4814f031a4ef406d817f06b63154285834b0bad0d6e2d183f905c60c4461f434b908a447c1978c3516e6107448f88e72d4d05fea6691590c36025436b817e85c7168c285845503c6211c2e785830b02139a0f1c815104a49920c6c1e3031a5a6c06d823f159d090608580db0b9a1e2a0f1c10b299a456430d80950dae063420d85b901b609940db83f9037a078c12082e3075607740e3893b1fc63b2480e85a1047a3a8424b88b885c70ec42d08d79075e22e476084972009090620d8d470b421b4c00f827b05a906369de8a8d277a06341978c32831b4ef406d810b036e53348ac861b0352310462e9159299a186c04a82650b6e0da4389818d2c0209ec60981dd1db508fe1fc83b0836f06dc131969b0b2106de9de83f901b606dc12088db021616dca6691590c36025411f424181b60b8c9de810b036e16dca6691590c36025412042e38b42168c5168d4684830fe411fc41b0b9a587ca7f893b0202060c1d5859511fd06de2db89290ba621443f985910332310a091c51b0a3a4fb42e382628217048c08581b70b72169406d8240836f042c1a541238216048c53941298f0e2f9a091d3bd02162e442dc81230202047c5e3841f043a448c42291c917cd042e091810101b604a40f785a507f6042c0db85b9083608743d491230f3a1fac88896b1098608fc6e882e306b62b3a11fc1b70b72048c080841b043a448c3f5810b01b63a9455641b7821606dc094410b8246042c2dc81010836087489187eb023e08fc7529123108a16e4167c0db2392334a11fc41b065e3a9400f410b8252048c9de811f059e042c9de823e82174ef40948123023e0b3c20e810b1d490b3e06d83a91839042e3f6879d021508fe0ff8c24830f311c464801e8253048c08080db0252061c2dc841b043a448c3f5823f07f255341d78a70830f4ef45348129824604a42dc81010836087489187eb01b6047c0c3823f9d4a2ed20c3c32f0332007a094c123277a2e2c08f832f1719048e9de8123025208fc54485b90b4a0e740c3423f8252048c539412982521694091823f0b72036c1678aad07430e842e942cf859e048c11f812907f6169419c83b71ba258dc4608aa0876f16e41cec79d23750b3e11f8123073a2aec19b8aab067e0b3c54b439da7960ce419e8aa9059f) (q (ReplayFast.packedGroup 6 0x140928a86800b001401f85a50b6e174c18785d1003e008c18480dd15590016002801f01d1001600f803f000a008c74e816b150d00fe01f8a71003f004c01f92cd0b6e174c423879d024228b401f92cd0b6e174c423879d003e0486090803f000a17440e4401f825a007c01f92cd0b6e174c422911f024a048401f8eb1024504b601f92cd0b6e174c423879d028500fe090803e82534f9c5444125844e008a08dc1f308d103e620881f3024a1b24169842b231a455413e886f05520bfa031c1250b620b4c20881f308560b3c8c695cd02de0e5c13d812b0bfd00fe009806301d207cc01180f9000a00fc08d88452d36370208dc023223e44ec7588a8680c7004c0318023031a554403183590236008c36484150b6203e43598a3b05a656f4aae40638026008c0318227031a5a6c1a88845223e04a407c8eb114a104a6011842705a656d40148a5080c70d642e6875500c617443c540639bc20d64a87806301f2046e5168a5a80c7008c169842b0481001607c80050ba1008e09081290282048409681e7025a004c0a9818d025a046c0118062828304b49de8023025a046c58287ff16a904a600980230252295a011c18702aa108400980230282098a0aac421000a055407c41878026061c0c6c02304c5061e210812d2c0e054c0a0412d802604b40c38a8482ab05542e84187825a061c21081a4830f04b407c842105a217420a0c1210282297a096c02304c6108cb4d812c82e71eb444b945482ab5a1c096415388ba03e205ac14702f9008e01180b501f1050e4c88adc8253174407c4123960207fc59140e983222962071c0710375034e7ec828f1d79021ea8792348027034c04380e9002616e400280230242038c0b98b850b46374c287884510e2448c88f8b47296e0cec1388b3681c70014069808701d2004c09094db01c6168c11b8b7d166a510c19d8b44810f03a4002808701d2004c002802302aa1c6437492a308da040400088550a0503a60699551000a04840918023002605cc5ab85a301a61d3c20484252afe10e459b83ab01d20cb45a34123800a034c3a78013084a45dc11b815481d31d3c2dc86b3125e1bd438385d30cd6501a069c0050026048421180d3000a05c4011812101d22d7c5168b7881d300140b880230242048c0748b608247168c1a2801281d3168c071c1550025034e5b481410489004e00281212c0e2c840118b250b6a03a45948dd3108e1e7406980e31546004c12f40e981a65544071c0052c0e048459085a300462c943b7812c81a70014b03812102e22c6c58e8023145a2c92043c02302422d5c5c28a1f02e5018e5168b4e802700143e28143162a0cec58b4005800a0684009403b8042069a01cc537032d001607c8aa301f241ac043801f002600ec002866d007617343aa80f920b21a2c10580e2800b00142d285b701f2205c2e988510fe6211489a8c530332045c62340138026007e83580f8802716dc01d80050b4a06f40c685d3108a211c88f879d0072108ca7f86f71d62018c009801f01a6284c69f4013a23e448c2d281ef07fe233c155822f018600dc0a98012807316dc2e988510fe6211488f80e9033223a401c818681d3314c5098c2e810f063400291570b4a04b403180e9010e34d4139801e810f07fc0438d5c81d3455c2d2812d00c630fc0ff8c54810f16941fd8310807703e422480f9010e00ea069c27f003d00ee01d80f90d66104c00f80f9033600142d285b70842174c096884500c6197c00285a50b6e174c423879d01a61c4c210812d01f2310461e8c4305be15fc19981ab01ae0eac606830307d20c3201dc0f9033600141ff85a503f607bc0de85b70ba6211442388512246447c3ce87f3119e0aac0cc803702a60bb421189752a7e1f1c061801385920092002c0f9041a048c07c80af027603bc074834b0076066c2ca8101000a2e549958bf8800b168c09180f9000a02bc09d80ef01d20d2c01d819b0b2a04040e6812920d603e40098bd4825303e483580f9000a066c09180af0b2a0404224813b01de03a41a5803b0b4607340948bc717d24abc448882505a904a60028123015e03e42ca81010336112409d80ef01d20d2c01d81cd20d62f1c5f48ba5076604a20e6c0f9039a587c0098b8e839b10742db83f7075e58ac5cc8875172d069e1e788b51195048e07c8005033611240918b9317de50b42d181a7174e582c08086f6834f048c07c800508922f24835833317c5048e07c80050336048c5ca81a71752582c08081cd2bae2f920e6d2cd2c3d069e07c800508922f2c199906b17c9048e07c819b0246582ca74810101ae069c2d1850b2c5e16dc07c85cf108a211c8918219030602b483583c903c207345f341a781ae02b42db850b0b4603e42e788470792069c0f08b97039b053c22a81e2824703e40028449033607342db850b0b4603e40cd85cf06b62124091876700c641ac5d28bd50ce20ecc4778be6839b142c0e685b70a16168c2e788450cbe0ccc5c4435ba0d62e4218ac3c309ed073645c801e82ff0a8c18a400581f241ac002403b8a4227fa002c005041a03e2002c00502fe2e445f681cd00762f1a0e6c0f90b722f946e99135108905fe0028817178e2fb401dca1f17c9001601d9607173a00140e68344807700140bf85b900760d6c4268dd286b70cdc5e5417f807603e419b819b1719) (ReplayFast.packedGroup 6 0x20e4abd8b9e859f06f41678bb502f656aa167c2cf0e260ab45e183371766116458f42cf833e106c1dd85ad0b7e0da4a5387071e9e2ed2159c3ad02ba4e3a0bac3c102e90ab6a48819e8557089c0d54287850e36b491142a99be2366c0df8e0684ff403c76681c51ee903ce13f818d01e6048c1dc818f277a06ac447820b066e07fc154832f03490aa635984d284ff0eec00481228183102c1f98e21018203bc12f403b8272191c01d817e821b4a94975810c84fb3bdc78484891e0109ce24b848d21190996431898d0db61b84885425f87c24b6a122c4970681090681984152662456211bc40f1b9e10b42e281f50b5a0d3430486010d2a1a6c38f96af0b3a222c29283a312d2006c1e08280834f10ac38e82ac82df069c0b78c47045e4aec69f422f834e05bc623822f285e2d92117c22f1aae08dc6f38be0846f05bc62387bd034d08be0b79511188d08760de81fb2b4905be0b794a9034d001600295ac813f001404f4219800a207210bc00525cd08560028512841b0014466420b800a2b220ffc00515fd078e0028af083b3001428c41cd800a145a0e4c00518c906ae0028a92835300146b041a7800a35620d2c005157106860028cf2833f00145e04197800a2fca0c8c00514f9063e0028aa6831b00145324187800a36320b7c16f000a34fc56b8d59031a16bc6f78cd907f22d9474d81871aad06366a98d3f17c2106c7a6816f16c9061e0028b650846354c1dd8f4b17c235642e085ad0c1e13142cb8ad7000a35642d684150422053c8ac80d70b8237bc66c8d4d07f255343f587ed1baa205441285691a8a10ec894416f9aa605bc6ab80051ab206062d6943a82e31e3c232416f95ae001469f842328aa225c3d68a0f16ca2244412851d0a6e35642d68025082a08446a6814f0b4e14bc22a82931a8905ae2df876482c70f4c46b81631ed9055610b901682a73e3c7cc848b1f25050e06581312b4504962d79137003d046e2de818b1b3a1eac3918f50821701d424240db9bb602ce279854a8013001400440aba352047c969922d0b2a04e404a92ea804b0014004942f0156009406d83af29220cf405940db98862f7406d8d0b115e352206dc3372922355a055c0050012029ea1780a7067a0092053c025145a107438c9455112e1eb40539491188d029e2dd841d05c24a8c10d832f0202060ca488365114a343a01ec8a10001009606d803d0216066c08d802518862f7419b8d0b0156029c46340258336046c551841d28aa225c3d68891024a009419b8bc4804b1e742dd841d03de0fec3e383372a7e08746848d07031e0b7c06f8024824b0cdc616411b883a2f846ab8c471aa61c64a2a85a904424a8c44883b902021e7464c84432d61042e0cd83af145a02cc55183af0236042c35d8bcf0e5e34a208dc337186d042e2df83af09a902ce602872f1b2100f601e8cd5176a00140f78009083a1c642dd94551126225c8b387ad19a614742d482e30faa14fc0c184c508da47fc2e1880b183900f60028009285e00f204ec00524da002201ec03d0b7e02cc054809d0b4e0ebc4cf403d984e16ec01e40db800a524400440b3945a33da054c875177d027643a8cf0807b309c43a8c24803f007c13194d9013a026c00f826303e616c48ac8829007a02a46f0950f276a036c50340a9803e098c04e8829007a4c6404d9159082a16c47068632807b027441484150b62007c131856d007a3784a8793b5015100f600f82630ada027441487550dd619d48899033007a147c37d9226813b533405981d903ba0274222814281b725ec70680cf0a1102ce04d826501b6026c132811a815302a44a68710813b007c131856d299a054c04d8265003e098c04e80b301b7042c06d81251fb502768ac9521299a05a404e80cf0ada16c40f981e90aae13020a9c1d92b5d050e063812a81b7001406d8ab88257001457440c7818e04ac879849721a504ae24d8e5a824b001467195f11a79046e07c82710585042e00287a51a7a0ecc65140f9800a2b8455c832f159103ce0028ad5075e2b8204dc02900c7018c0c087630036026c159809b05a6018c0c0842b2add026e0318919003e098c2b58181035216bc20894590f463a342af8597090650dc418883d1052482c194806f2bda42541e48ac080c7026c07c809b0eaa526c35a806281370014564800515c253340b4915901e6246400f8263033e24ac1998aa701360f2413b86390215007e092811b003e0b642bb411b824a103400f82d302350496095812522b1050621593812c020fb41aa92c90cf5049609294cd02d2105400f842b0b5e14dc0f983cb1b92463406785251c4904ae092801f030209ec21582d302560c82092c00515aa00a4092412d8e32108ca534125945a048e0028ae0807f10742c3401f82465324096801f0246533c01f9159299a05a46818c2d03e2342420e85bb0a6e1c6400087010b864fb468384c50ce500fe091803f024904b6a178122824b048ca67801f159a04941978aac824b516419b8ad68247007ca728121800a2b52074c00515ed007e9de801e811f023c29240dd8b7621d206dc339154d007e516801e80471bf4292401f803e008c01fc75109c9008ea66814f000a2bdc564802315e1007ea66814f003d008e2d38214803f2b74544947515b5004e2668e40800b00140b880db062a008a002c013003e))) (q (ReplayFast.packedGroup 6 0x56c2d481bd104a08f4090855501e108f60c885a9047a1c1c89f80f0847b0efc1a68409085207d4775954106f6461407f81792cb2393c332951106b61c7c9a9860904e2382411e4389a77a06321c2c1a502460ce619c818e8183005c060437f8b7603c212cc009006d06561da816e800b1d44004837f032a001409041958ea200240ca915304b106563a880090d3e1f442048435032a06ac19a820b1f0a49a2002c751001206f4819817b000a3ddc38580e886ff1d44004874f08121cc401b818f2aba0b4c12cc335041506560048413032a063c212843702420ed43a780372a22098c38c8385000210841c4825904150df615f868a86d340fc81884911d9d0c6e36d86d5207908c6b2b823106363bfa1b3c0a327bd0d96165947105810d6e2fd894886ab047c09b4351a9ba3f6a1a5c5ad0011097612e922103ff011c09d415982de05640ff434588c6461c742434181f60bd211cc12301d206bc0c88161024106d6ab180e8835f03cc0c8951f01d10476151811d1af647fc1f481af036a08e49ad895e86670f04a39432d866e2472194cba5066e2e82190cfd51e3606fc7d2431b891e3c4a118c49b04610c56205968e862316b4373416382f6058a182cfb1060a3b32187cfe109ba3f72186c48308fa15d2184cdf305510c160df8f7486070c0c7f586231fb90c0e313862520450bfe7d68fab09be3c82176cbe90c162f1a171c0f5189d0b7e2ba80bb090653dc992868e85b34b4493d42d5a13e42c426f8f3e85a3002c6c842cf8e161cda156c00b1afd09e620986ad060909de2c6930284eb163498341c78ad6061e5f6800b180904ce0998d6b2952061a099c037030e581c631827517fa514c67a83f90b5e04cc04f85bf077600fc0e387130306361c0c4816f04260ac41978d2684eb1074099809f1e9a361a099c18704ea00dc6b585ad026509d6a64818682830ee401f4133801650ec6c5400b801604cc0b981408267002c2de841b07f609d438c945527ce00fc9518891112e2e041d583b902021e743d68cb72a7e02b40c181e1243204ca13ac0090b52002c2de841b03e21c6403580f7254611b411bc4c502024772005c00903d250bc00540a7859e5152035c51d1011002e00580090a6e07a40538c67173a14740f785a9083a16ec38c945501ee224c26285ad081e459c29f846d00d61c1c2e1850107de047c08c8113187622d4199837d079e3062035c41d28aa224c8b382e30b76147438c853f00d61d9c44888250c2e529c296872907724ccc322848b125907a600581e91652379c5ce400b8012002c0fd8173013e08dca178c66846f07ec0b9822101ba05ba005c23703f605cc0054237a95600220a0c0090b5a46a4005c009083605040b78221162630042b7945517ea224441283c317fa14742d384550e8614b40a7800a828314dc1ac8141004a2c4a0a0c0090b7a514ca909159299a027c30d816903ba21d429b8cfb065e05046964221a99e027a0b9c037001207a401b817328a610c4a66814f0c8216ec38c82610d9a10ac1388c6706d20ab413a816e82e72e7420d8173141d07fe0b7815d180107a6b03803783fe00dc54a81150f7a29fa08ac1e90b7607fc01b8a950a6e4aec571841d15f216b42e281ef0b5221d408a871928aa379c07b816f294e224c53384c50e0e459c1f7913d030613bc2178acb27960cccb1f8aa883d300dc0788a94822b00dc54a81ff077650bc5334037806e045453394c903fd00de01b8ae303d229fc1d7872f15f107a608a8a67006e0d6400f41b7885623aa08ac037022a2b8c57c818982ba1c2c1d6841b07ee16fc0cc83691ea21fb43f787750f2e1c5c0c487d90ece00d41b3831b0c4e06da08ad4a903fd02de2e085e2806f00dc5718425223605ba01bc42302de234c05b8a7f022a2aa41dc84c304421fac38987192246447c131897515f23d342d48a67051608b44a7803701860b245654115822a2aec0b780b714fe0fec1e0888f28e62b2c0a785f5242a2be208ac16f06722aa444781e8816f05bc11b93ab016e07fc0b794cf14ce08dc21185bf022a060c13b40b782de0f0405b427795521c1c0ff94cf14ce0eeca53871326de0b5205bc1ff02de533c5338115030608dc383834d27ce098c1dd85af03e6108c2df91d102d62baca538713074a09dc13c912f016e08d450384cb0882152c805423783fe05bc2d796af069a10340f98ee1046e0dec1e08aa905a244ec16ac33315950b462189274846f05bc2ae82f9111e2aec0f4c32f159504562df83bb038e0fe455d84f715960ccc7d381151551067e19b833119b502a60f48b8b2a222ef45df85bb046e07a45c5819f01524aec5db423783d22e2c1138bb5033e07a45c585c5081e10b4a888dcf046e39b489342ad8b761c24a4041e994da067c16881e90e9a2f0a0f4cbbb03d2108c5dc82ad16062ef42d3845505aa2efc39b87430e0e1c2c0a78bb5081e49ba16ac19f055a060458141e9855a2c0c0cf856f015e2ef442182d108462efca2a889322ce0ab4581819f05c6060c3a881e9176e0f0c01242d1a98a067a167c83505c505ae2b4816a855b0b3c1568bb70bc6067a167c5c3033d0ab61678bb5055a2f0c19b8bb3111e2c7a167c5bf075a0fdc20d819f1146071ca9487eb0fde060c35c9123223e1d9c4ba8dc702021c4c5de82cf0e9a2f0c19b870b1766) (q (ReplayFast.packedGroup 6 0x373c21680e9069a24ac2d881f307960902014c0e902461074014818d01e600140d580f7029e3d440c180cd0856045c49580f8822f03a40d580f7031a001400f8123083a03cc014814f1ea2060c066842b04160cdc12c915927ce098c38383750e1e1c34a53900b05f61c4c92189cd29f50336002915901d2048c20e802901e6007c1a6840d03e60fcc06681170e0e0dd47c094a6822f00142d880e9003e10344958dc881ef533400240eba9ca0012074d403003d00a62df8116803f048412c80e901ee00a4002801f04a2573c8ac80eb003610b411241218052048c0908005003e06341d683f7083a10cc074837f0052048c20e80f70fd6447c3a4812d0d7245f410540e9824200a40028123003e0634074815d075a0fdc0d589472a9a098c3f587ed03c620544128153040a18f400741538052048c0748121000a007c0c68189035504fe2dd8719294d03de01481230242001400f818d075a0fdc07b813f04c641fc155413f8052048c0908005003e06341d683f7083a03dc21987eb223e448c0d295110356371ca5f897504a21c4c35c81012af60ce207bc0f7034904b670894c3022f0dfc0d540f78052048c197820a805300a44c7825880530484074870b005206340ae800503ce06ac08b81a5025a530c4498767107203da096c00504160b4c3d34117884a0014440860d031d00a60148004822b16f409640f78f8a063a031c457270500e68b7817a801f04540078ad9001e0454b038c49035216b408b8b672876357c6ae851d0072018c2d48719084616fc08a800f035207bc75892a301ee224c08084c522ce14fc23691dc822f003c08a96071892045c9f38d5e822f003c08a96071892108c2df81a9027e1d346b181170f36448c88f953f12ea52fc70887470306040435c8d110e262a8cabd815319b5045e01c8063001e04540d496071892356c6ae813f0e9a358c6e88979127e336c08b80d71a221aeca7994e2827f0454007880d035100e60078115007206446b1400fa952003a01cc039001d04ae0d8903c80730454a5187510072344456c9453033d00e62d784150422053ca5181150ea2356c4718c49084635742d38039299e34d409591211abd00e6a518751022a238c6248d5d0b7e108c01c8cdb0b5e1054108814f2a42027c9f38d5f027e372428a81971a6a0ed43858881294e326c389811f0ab5065e08a888f02a70cec64d413f84ce574201cc0390499045609f811503222baa09fc33f022a2a7c007813f022a054c215819700c61a4c5454197827e04545458115001e50bc04f8de72bc2098a0a9c11522b504fe08a915b2b7e16fc20e842b111e09c40a9813f0fd6448c88f832b0436371c1f6925882a70ebc19e8cce822b054c08a8197035e06d41068ce7065a0ee41d78c75111e333a106caa3036b054c08a81af066e065c3688d1d19860cb41d583b907760ebc642809f1a0a02b41a6824b1c964b441b241af82a6581c0d78337186106be0cb96071546308208ac153067a003c03181af0442514c2d78b432352003c218856b022906be007806328a616bc0a996070da21074a66814f0776065c61085bf066e3d446618183035e0fdc6678213111e4a5413d868b18ea0dc48db41af801e514c0a98337198610740a789e90f2d065e19e815382a60646a48800e82a7107400785ad02a62dd41dd81911afe065c031945322b233b407383f91afa10cc3f5911f0446316c0c494bf045e1ae4510419782a62dd420e8aa48323379c0b94153801e16b4a1d82ac827f55340cc83f9199d04ae2b594ab1aba34d42b585c100c625e43cd879f104e05842d38dd50a36426208accdb199e28b46744105a9520022081c5750bbd037e0a980df1f2a12247c840df891e12547c64063832e040c5c981050ea22f8c031811517ae28b40cc8bf10fd615ac06f411580c6040c5c98197020a1d345fa875117c60f0c08a888f066e2f2208ac197020a1d345fa875117c62e9c34583b912dd018e0818b93032e04142df874d17ea1d445f18b09066e2f2403187eb2246447c72e953f297e520408081830d721c4cabd833f174d018e0818b93032e04143a68bf50ea22f8c19b8bc90846228c19f8062820b53140cb4103ac0e29d206fc1970b8250f46ea406397ae223c5d34039a8a6533c031400f801204aa002c00f000a00e406f81a508120484abf889b031d037e0078005122500e600780051ffd003e07480f30246064422587ed0f3a001480b938504720f0c0c64005847a06ac0028123083603cc0c883fb001e082c21987ed0f3a1fac88f9123041a25d40f180e9035e040c06f93850591003e0078121000a08f40d58755111e255c1c2400f800a03cc11e81ab0246106c0c883fb086600e43f64005832208f4007820b280606ac3a7825929b6063c082818d000a0cec0d2410582420f1cab2879b0369003e0c8823d0356003c090874f04b216fc708889100731e740da400f8322003c3a78114801f064411e81ab04d6083435d85e129c645d43ce8105020603a41df8425069a060c1cf83a30cca16a49c18203029e057c09f8eeb001e4a34914803884d70efc2018401034a17843ce8335031e03a42d4826a847b064411e812307f603cc1bf803f0e3203c211ed57d071203a41bf8259047a224443f8e1104160e3ca018120871f0ed438588390e5624440c7423d8322) (ReplayFast.packedGroup 6 0x46a400d8413001a0d1c096945328b2037c045955d05a60b5c03e84af2c1a140a03ec09f001e1a2c03e408b81be027c09c801b00120d2c209800d0e8204b4a2994590162003c045807d820e03fc03e408b801251641a586e70115041e335807d0dba05647b884951edd03fe80f903b0dbe137409940df827200241a591a90036104c006834701ae04b42e194590e1a1c3c06f9555060e0e5c199923905bd037eb03834b001246a409c8413068e15d425792a50b86026400b85032a4e12ac31f937b054601440a681830e1a1c3c4df84b90162121c04f800908260d1c386870f0a060e5c608937b02721c1ca54945305c2000406f837301fe414c80f903b1ff640b426e821481ff1c948038f570432402206fc359010646dc08383790756037c08e861d048645ec42d952301fe0ca40ad8c9f2b1632ba08ed053203e3d7c7fd934d2059037e1ea8423083a313493382ec80e30484099401b80120d2c209800d068e006c03880df28a646a409c960703b607440bd837506ee44641f492f681bf00241a58413001a0d1c09682a328b204640bf8131002e051c950802901be0a4c45a81ec81bf006c004834b082600341a3812d0262046400b817f028e4a8401493150ab201c4a29817b06ea0e92038c009082600341a3812d0b86514ca2c834b00e204640bf8131002e051c2ce92a1099600a437393550cb604fc11a817a80e3006c004834b082600341a39453235204e4b0381db00e607440bd857506da0dd41bb911901620fa41698992803700241a58413001a0d1ca29943b06da01c400d834b001250ec209834728a604e4aaa8073055e05ec6d7870d0e1e286c183407186960024a1d800d025a170ca29811902fe15640988017028e214c950829d099605ec01486570955006e00482a328a651641a58009287604e4aaa817b230a129c1ba870f06ee0474161400d81ae002415194530696104c34f82f905e6016400680710036054c39880df02860584aaa817b02f246141a78685094d0586004834b2352104ca2982a3295205842ba418d8e7e40ea0b0d6070106053c04f8051016212bc25c81450a0605ec1bd83ab259e1bfc07fc1cf236e1e4c19481610f3a16ac10040df82a61cc4004801b01ae0be400680710d3e016417986b5025a52a4151945328b20d2c20980df01fe063423e802b028e063e9508138831b1a340a7809f01ae00a413781390cd600ac0bd811f028a1eec1bd841707560f040c6833f05c6582419a8d16831b0ca40b0958b0b560b8c650811b193d05866588c9d0c82304a07fc2e1001e04e40bf8559028e4a84acd80290d161a0c32d82830c7e3ae407f80f38b6603ca07fcfe10c4a03fc84482731dc503fe144826d263e3bca06fc0090e621a7c02c86b528a60d2c209817b01fe05e473e834f06f604e414b829c803700241a5922505f2037c0049459025a1ad406b82f9001a01c404f94a90036514c0bf823304de022c09c809700e6040e1e9831f02c5022e98c808b0d05006e004873105e60be435685c30696104c00d81d3031e03540818009013e52a4a29834b08f646a455181610052068c1e9828702c5058604f8143020e02c425c83d329ba058a038c69f00b21ad4096800929520a8ca2994590696104c149943b033604fca628095001e1cc4015964f004a01c469d8d39187a34dc75887e909d101c6007807117ce2fa41678b9080e3003c1ff8071189a35b46b28eb10e6e14342d588911fc21e741b0820680e315840b0870b1ace14347ce400d85f2035c00494a90546514ca2c834b08260034038943b235253140e38731012a00acb27802502de35d42b08d70812b0254400407180120d2c912809f001a0024a2c813305f2035ca54945300e2037c090c16f02b2064206fc731062901c6004818d046605fc04f800d0d3e016417982f90d6a04b42e194a90546514ca2c834b08260484a7b8483001e4c6401480df012e01c40ac91a905be1bfc11f418d813e0034004945902660be406b94a928a60d2c20981530e62593c0b78159031a55540c8c1870b560ffc103879f104e06441d6822c832318446ba418f86ae1fdc1cd8702831b170c0e9810282a75314004411d8c3e4e72006c0090696516409686b505f21a7c02c813f013e04740a7813305e6035ca5482a328a6104c8d494c50e62061c2d582010f3e1e5400680830286073c1de85750756598c02888d7028a0dea006c14f0b5608043d0881900b2170ca2982e1027205fc0a381450b3a4a84262800d09d616cc0e6881f02f645ec1ac837b04920e2c7ef82171fb104fe14991a903ba076c1b281390d1605fcb2a8028823b053c17980090b860a8ca29834b287605ec0bc9185069e03044298417098a0024a2c813305f2035ca298413023a0024a54834b2aaa5314007873108aa0dec6008d710756562a08ec00928b204cc34f80d728a6003460085a709da04744098b9d0cbe2a8c5e9412d825a1ad4235400d8b560034100412d882600248fe83468247004400a91a1037504860288298822f0c9c2b3852102fd03e61a585ad000900e6a4d803881ef002400240e181c209f2079cec309224062078c41b0f2d03ae38c826281d31304118800e819b0b5479d84dd1e7900a625f864f001d007e22a800e800b007c075802901d2048c20e80f3000a1c1c09f80f0800b00a4002801f081a)))) (q (q (ReplayFast.packedGroup 6 0x25d4a9f833f2a9a04040c18c77036623120d5d60718464f9c6788cc5034207842d783bb297e1ae408f95551c9253dc0b084cd064633bc0d58cd083c30eec05481e10fda1e749c28cee83c302a426196071845076667880dd19dd074e96c9224839b0c3428141c999ca379c67f41bb83763134a5481c8838f11e425d41bb837652440e441bb8692001c5474025813e15ac01241b9a03a065c81c41b581ee077c93641b18ff646a20d7c5c3047506ae3858056835316ec38c803e811b121c04641a5890e07620cfc48708bd06762438472801f1264007419b892e003a0cbc495001d0216042800e8323124c007418d8922003a0c2c48f001d05fe246800e82f3122c007416d8912003a0b1c49b001d0586336800e80d710740354157892a4b8a01ac0350489029e20e80a6829b06f43a2413fa43a002209ac0f9095504bea2b8008825b03e4b5741218856172a08ec5af24a20114441411786620cf468b40d981b20984617410d867e0cf419b8c6e807b00f47d7410785d2188418583430f9a1f2c283912b0be103ce3a894a281df00a427d86f2818f196405fc0b30909015e8e5819880ab0eec30340538146025c015401180121d4405f4007800e03bc0b6801100ae0eac004800701de521c04f94a90826031c02a805305fa248c3a2401180ae002400380ef290e027ca548745000e004420980f31b5a015c1d5800901de516412b82fd04be0b6496f40c7800e03bc083813500ae0eac0049487013e004406294a9069600a43a28257018e097c13c847b1349041e02b83ab000e00240779487013e52a42cc874480474a84059802280af001c0778057008a04ea02bc00701de015c024813a80af0024209800701de5164a549487021a0c0412f834b00ae029408383d304521cc4912410d81de07fa083c00f0d16041a063c413068a003c00880150052031c95080b32c79041e8029009092a4032079c0ef033a0612006c50d001d001e0068007026d038680686e10db242ca045cc0f0c62327a038cc53031635d200cc2d11ae1001e0bf81190012003415c83e5025a170ca5482a328a651641a582e12352531409d808300e21cc4045814f0032051c0a281db0b3a4a8404f84f501c2001c1d581cf0f261e643ce8885020603fc09980f32aaa045c0bd800f253a502c389835905060c0c48d82430e5a1ed43e7834304b6123c08640ff81fe0632081c4b906f9001e09d82e102063c9c8029009200e404436d8006820746a40ed809f02320ef40818107253a38240ca4107aaaa02c4005ccbb00163292081c11f2352076c04f83bd029e0464a298103253a0ca4aaa84b9073e0eec0c68417193a327c65087270b56185a081c0b1001e03fc0c69557074903fe37089e081c3003409d8009069646a404589610b860f940bf81470b3a13d40ed809f029e5314038873101060ae409694a928a651640bd80e107560dc44538393039e121caaa80010f261e74079818d0e4219bc7999023208207f47f540f38266061c2d5953b0406314c6ba83d52c110386006813b00120d2c8d4808b12c2170c1f2817f028e167427a81db013e4a84a62811f025a52a4a2c82e1120e49fc00080e1077a03cc1dd8ca481e71c940c640e19e4e40148049007201a1b84003408b8012531403887310d5a003409d834b235205fc08f811907ca170ca5482a328a65164209808b013e074c2ba80b1097212bc079933f09fe165c8368eaf01220e6407082f102c61d141a840f380120d2c8d4800d027653140bf80710116170c398841328a60a8ca548119023e074c2ba84af097202c41a9809f07ca03cc6d884ff0b2e41b41ca839b01c2009c08140f380120d2c8d4800d027653140bf8071011651642e1812d0d6a1cc408f81d30aea12bc25c84870d5a0f941ab80d50cd213d42ce91a509fe21544df800101e60bfc07f810d020e3c9426f8ff2821b04bc7954107907e085c19a826881ff40a40eb824e81e700040998e7b13da0854370902c81170024a62873102760d2c8d4811f07ca07540ef808b03be075414992d501b60e92070c4051c41022e00485c328b2104c937835320da06e4adc859705fa035427f83e90cc251f2038c009001a04ec1a591a9025a51641808071003601f615e868a80e304ec25c801a80771384840401b85ea04cc00d903d0dc2414a00dc6dd01fd0036096800928b20d2c20980d7001a0d1c3a0801b00fa047c098803b090e0a4caaa808b00521b9c03886552506153c3678711049627da038c029013e002420983470b8652a4a29945905c244340708133030e01c411a865b021a041c079410da0523fdc12d8268820f0d640e6881f22f61374124827f06e63f9a079cf6f20323b0c0ab8ff281c30c6c81f86df20b5022e1a580090526027caaa91a92952514ca2c847b095a13cc27d8e5709560994038403b80120d2c03e91a90232005c098800d025a00ec04580df816615d2045c00f00120d2c2098741068e5164170802901c21b9c98c939d0cb603cc1b48ec7254e3fda01dc009069601f4098817f0232006c209800d068e04b4a2c943b011600eca878485273a00a2045c11906960024a1d91a9002e104c1a394590d1600a495084850a464694a8783c303c101f600d8009082600341a382a3069646a409c807d052650ec04a80a1015a075418b810d029901f609c80090696) (q (ReplayFast.packedGroup 6 0x429c0bf8eec803b01b44fc4009850619fc3168003057e0ad43178fe1001206cc31480c71dea1ec48958067211247b485d400980ca021431780031fc20afc316862b2462002477990cd1f1e28447e3400980ca11b4042862f00063f84314862b0cfe17dc14180e50012440c10a801d1f35002600182b500ca48c407280ef010a18bc15f862d03663f84315867f0c2a0a0c77a82e90f721ddc3fe8089037a002423085750aa203d429580b281eb3e0c3288f9e81df017c02e8fc281cb0194042862f00060afc7f086290c563c247868eb705d20d842958009233501963178003057e18b40d98fe1056a18a433f828300ca3c1a004c00901ca0012032c0ef211e43d477a87b12256285c87b84fb00ca3da2077d0c51e0e05fc870408583ba03d431780031fc20a0c15f862d036619fc31480c71dea1ec48dc809f010a15d2063c0c72191021629b82b5057e000c316867f010a3bf4771806d01dd021629b867f00060afc31682b5010a03bc8144119a11205fc84641178472432a07ac0030cfe045c07a80031c51045e0ee85790bba411207ac1dd00060afc31682b50c5219f433f81e301e60c4c1928139207a03d401b86d5219503d615f8139000a039456140f389e215d200ec52b037e0072072c0090c5a18a44148311068102ce0df8fd080cf19fc00182bf010d016e02d8efd1dc64d64785405b82fe08e450b908c80130024315862902590026004862f00063f84033867f003e0afc31686290c56016c063819109c61a8405980f301ca024e0038093068d03ce0038cd281cb08f41b0817f1d6d016e00180670cfe0afc314805b027213ec06dc6d5207d016e15f805b018f438c0bf8f0881673acc0bf8f44810f3b1c0bf902880cf18ac33e8259223a19fc00f867d0792027c1e0816f075619ac03380b32c0e021c6ba80f518a5021e12c8ac709ae061c0b98086816705bca888d71158e135c4148c0080cf0afc92e405b9c620afc882806721e9000e314862b0cfa19fc2fb80f304b204cc01b800309ba066c0b68e31205e016c15f8f151e3a019e2ee81390c8e031a02dc259006e13740b6902f00ce0adc02d910924624b541d240679c62066c78a8f1d093e177406d813880b7025c8248067201d000e33f862d00b6000c15f8110800719fc316805b00060adc088400381e619f4099862f0c5218b402d80030c5a18a417a4003a0423fcc01b82c102620a0c80c8fdd1eb2194c18580e50006159202dc0f30cfa00dc12c862f0c5a18a431582830166028c04b82bf056e054481192fd203a48c42a8805b213e429484190711f8a1774174806909e2134485040b381e619f433f80370166027c09c81170c7502ce33e80f3006e04e433e80f304b249b4079867d006e04ec918867d01e60964316867f0c7600dc08c816901661774813416982a2012c154411783020962088cec3031a406207ac42301e904160888cdc81e718ac0798105223a0012082c00901e618ac88e40f381ee19fc00680f315b616b4373833d156503ce314867f001a18ac0798007068e33741f18331121a344a079c33d000e0442077c4770ca63b8c0bf9088812b041404a40ed9bb253549508028812b03b404a85af1bde3384043811f022d03b604a8087295604e407686b90d76140c68b84af117503b604a9607189e16fc21180871ace16bc6f78ce10d421d2444a876901da0034b31836281db0cc419d86e31a2e32843a58160812b025404f83bb010e533420e814f012a52ac2d78def01da0cdc664811f0272020c3cb83f719aa08cc04c857481db0cf40434095a99a456404a861a814302c4aa44087a922021cb038c6a810f36442d78def19fe021c05080f31ae902862df81bd07f206241dd816f2a5208cc35c94ab02320732043c09f22b2039ca6681690142021c6c881330dae08840b785af1bde1df46ba870b075e52ac2b781dd003e08ec851950f140d021e110915901da456407385af1bde090407794d5048604e41498087299a04bc30d81dd00f20b02043c74d010e3782077c0e7048604e43a680ee848757a405042418b5e0a4c0fe423f842e076476181971d9507660b181d8847b3e4c1b090e6847708f411d819b032e3bc211ed09b1dda003c857423b9dd2058c84e423982fe066c87241d9a03e066c0ec42338b5e084a118c1151ae908be0b786a11a6d08a6114816d031a3bea114cf050336430a0c8c19121ce3c340bf90cc844b1a2c0f64223832e003c78441b39fc224240208ef283230644860818d1df106460cd81b2819b0644763403b85aa00ec066421b87f60fe4054421783b23b1a10ad0f521c60b747e7420da20e058c87c420ba1b243e40cd8f16840b4bfc1004203a08a066c76a4201a04e41140b6903683ff409c82c8197208907f69e492ff027506e60dc904683db07b40fe901f02da40b20fec197030a40620f7ce99098507b6814901b02f240ea0f3cf1102fe43aa0f1c07b018d078686790e902fe3c3a0ecd03b001e406a0d9cf0302da3c320d5d2d5035506860d0808c8357376c1d241a18eb21dc2088cab30342044404f81ab292204ca088c111198a0cdc0999491034104460de81a1044e044461181b304420f0c4878ea2836706840888cd1036653640ec41b399a202a43978cee82230ebc1dc8cd1022231da0d5c3372c0e308c66283bb0356225c44c87ad0fe6) (ReplayFast.packedGroup 6 0x7c0448ddb0aa6077442b809f03de0ed40dd80f7207a076407840898266007c1928d2d03de0cbc07b40878d7a4082042c13300cb0ba418740558612027a000c001034e015408280872572031c0a880bc80b707542ce85490296035202ac0872572069c00080c7001a46cc02a9231042d01560438001018e46cc0d3800d257200a407a937f00061a2c32d82e105060604398819100b61efc8bd80bf0576092c032805501c6027a02dc0850112016c50b8ef2810f069c00080c7010e09140a88105017b0b740f64087834e0004063869f001a021c91886630191021e0638001034e00340718087132a02f40f6862910ee4dfc001865b06fa1ce496f89d6810f021c8c3901a81c707548c38217203648c404340d5a5ea043c071404583a2011403ec42d035a21a2037c02101ce0472000c1a7230e0004037810503d901be000806f26fe07b2037c00100de140c07a81ec80df0004112800d0002031c0f3806f0c6a01f4014887701ea078427f92bd01d501f603e81ec80df1ce4170828301aa031c0bc806f250a25140a1800103ce07b48c180f52436468c17e40d5801a000401480030cb618fc75c80850e6206442f580bf8366577c7f04001800205442408659001a031c34f91870aea40ec095821703be59aa000c0c702f21a7c00180d503021cc40b0824500b202fc09c808300ea042c06192d50a9613c404f84cd12e20c8ca66814f0492000407f819502de073c3ca87ef049a407c84380f6849b065c390902284931a7c064c12b019240ea0b0c00d000640ec0b0803681ab001c00682e100061a7c39880d5130e09240858fe12786085a124c12b207618644c38ddb02163fdc14f8ec6817f01ec05f424580924ae2082c6eb02a2000a077c3371509034e4b580ef020a034a0d2c1a5260a54d2082c29b050a0ba476f84dd020903be077829b050a3b9a033c30100cd045e25e811684874074815816d20710906003840f298104360868c730662320a07bcd71003e04ca049c09301ed08f68b880f6812b025407b4233846603da0e3c1c701ed06c60d880f683a7074c07b41af835e03da08ec11d01ed08ee8ee80f682d705ac07b4239a92603da11bc27701ed08d613a80f6845f0a3407b40ab815603da116c29901ed08a62f180f684430a4c07b421b8c2603da10ac34701ed0846aaa80f683e3524407b41ef9bc603da0f5c5c101ed079e2ed80f683bb15ac07b41cd8ad203da0dbc5c301ed06a62b780f6834f1d3407b41898ea603da0c0c75101ed05fe2f280f682f3177407b41698b5e03da0afc15f015e40ac81c81fd02da40720afc15f01864bf20afc0af03fa06e20a8c0070d4d050615083d301c10496a9a87f9004904660248028816b02d42ce409b81ee16bc208821101ee026c20882d308561eec263409b81ee514c04d890101ee1044a30400d801a0012001c68b00061a0a08bcec9205605fc80e411580e6478a080c31f2ace0a52077cedd051e41ba05bc1390276032cb3a4049809202da006c00d006d030e0c080f680cf544c07740578d16000c43b403f8452019a002c057159e001408b8ada800b04645468057159e001401f83b91542223c5618337006e5164b0d403f820229dc08c8a8d00ae2b3c2df83fb083622fc01f81a92a9a07bc38982630fd61fb4891911f0f3a2bb42d49383045a0a2c04f815f0186253c1648ac28203015c5678005299e027c0f98119151a0eec08087eb2a9a0fe45599459227600dc19b8ac28203015c5678005299e027c08c8a8d069a4f9c13185bf081a07cc891911f2a7e25d4a4094bf0306040438986b90fbe0454133846905620b6c0d381b708ea08d48fa8134822b0464546911f297e1ae42df94810e26448c4ba81012a7e060c02b8acf000a533c04f93e704c62b0c19b8935006e1d340f5405795da0454002814114ee049404f8adb02322a3420d870b0566098c0b580568283045456d852715d9045621281148233001408c92bb15b504660028119285e027a08cc42d2a22098c00286931bce29da05bc04f027501ae002806b04c602dc557811902a2295409280a904362ad40028527155a050455583370e9a00da0a0d511150616fc447894f152e1c4c0a04151823202dc55783bb000a1d3401b83371556107455a8f4b0152105400285ad037a095208cc06b04c6203400240578776015c0b08188816f01ac05b8262822b10248488004816f02dc002406b80d62abc08a8aad022f3ffc3a8800480d7045c5568431000a16eca428891112e1eb408c8a8303e2283c52a812501522ad428e806b0b524cac23682370fa50466002942f116229546f380a8822f045c08c8a54822f0fdc0028117082a184c74d8a82823304540028125022d045608a8a552992001208ac3b50232001495d8115150504662f98004822f02a43ff8ab48137533c04d40f5a47e000c98c401b8dde006a072d0db1ea643ea012c03305360232004c009004a43c40b690fa804b065c0bc90e28013436c85f81852191000e3148003207a0024001862f0c5a18a4315867d018e3f8407b80e510520c4407a812d01f6009408b835f06ba024c7ce411781f604b485a809313dd009608b80252011045e1178ccc804b0eec01240f582ce03be17a810481cb18ac88e80f6818f49b407b40b3810e406a044c1171e15021608c8ee280cf079c8684065a136))) (q (q (ReplayFast.packedGroup 6 0x10e0078fb70192021402184fb026201cc36886f30de219641fa862927120a0c15b906320063cdc7f7806905ce1342039c08500ae0272021c00f010a015c09b804300e6027605f81fe80e707fc0e986d100be01d404e828307ea01cc3729027208a400c82f8f63017a3fba042c20100af4bfc007c0b701723b54335800f02c6434402b8084817302e478d919104063bea05cd045017246440cd90268173066c05b805701da021604f875d010902de1059191041a3c5a059c6e102ad02be3e082e48117022c65040ad85060f4c08040ab80ae15d204ec0bb00be02e204ac057018d017e04e80578352017c0f8919100ae025202fc1a900ae07740598165047d015e0ea80aa807b02dc01e80c31bb60e9c0da83a4807b07c4056805700be02ac2b1803d04c502b6055817103d902ae02f80ad01c602aa056c1a903ba07c497e8057001a03c2055c1a903da06a40ee805f03be07c400680aa80bf057c05781dd03be06ac057815f03e202b4345805f03d902de07c82208157402497e83a713be40ea04ac039017e08fa040c09504c501fe2ba80c880f307c4003928b0caa000c03c807f013a0f04019407f8caa020400181ef237e463c2fc812d0d9e01fc1e98033015502060f78103057e057c8c7812d07a501fe32a8003237e18b411640798caa000c07c82110caa000c003928b00fe04b409a823d231e1a5c058808105820274207800701f2079c09d813907de032c03c83232ce90206207812d000e0ddc1b594cd016d01fe003928b0caa000c019809c809f1de40278139019601dc2ac823301fa47f4a104021827606f42ba96b5037a13f403f8df3010208cc9068021029603f417780c1071a063c0bc8154819b033401984530782094a066c5750aa64f2401440b381b6033201cc039016503c60ee826303aa083a06dc0db031a058c81640cda052033481d40ed9df6058c86f403b846e00ea03ec42d00fa13ba073c0b51d8d03960db84fe81b73b2c0c28ec4814331ec6398de71655021e09c813700ea2b7a01cc11102da00e2038d12d0bd10196650818b181d017e0d492fe807704c411d403983363b1201ac07509e24baa019c1a90072009405884b9006607bc1e982a10dba1b7c8574033804a12e401981a9039a009404180b101d607bc00cc3d30542006401d80350b4e04ca01dc01905ee08740c3403582de00640ae80351aea01c40e5928911a100d60b7815d006a4e3c04a821d180900d60f48c6a804b06a401a80390276009401d817b0412510c03286df01e500ee01d80250276035c0d48035039a017c0b794cd010e027c0ac82a5053607bc00383d304ba3df2043cbb1196e158465d405f80721b7c0128139006a00e406d80e50dba40ea01dc1a9006a027c01c803b01ce017a01dc139027606a401a803b0071009609c813b006a00e40d48025010e00ee0bd804b03e605a405086df0daa3c4401d8f0a810f00e401a8025010e039e36f8ec6810f06a404f805fa99a056475a4025835200941b3805d01ce04e202ec13902f605f40a3927102d2510c076403b83ce00ea012c087050604e409d8035007207340d4805f009605dc05086df0dba3f84012805d00c23f342568fc8814306a40bd944304120196032821480bf04ec06b81a9006a027c01c81cd00be03d40b794cd03de001c0c38019032a16a41ff81c9040e0ba4a00405f81ee04e436f86dd01423f8482080db2076009464384fb00be01847fa4087850604e40d48035013e00e40e6808701e203dc36f8fe101b6009427d8061205103dea66815881e303d40f780f081eb04e436f8fe101b6009427d80611f2503c60b7870b0031021e383903302f500d601a84b30067069c37a402580663bd43d98024806b021c3688039035203c4079803501ea527c150900481eb07bc1e940f383de0f4c150900881e30b3409c40b59ee202860e29008810f07bc09d81a90142012c043817c814303c409d81a9016a013405082a11d8102d607880eb01e623c405a814c81e704ec09c80cb00ee00ac043c1a7010d03c60d483d3016b069caca403b89ea02d201cc03b039a06a40758039060a048c01d81390072039ea66813b0196036600380fc807306a401d80eb0272001c0f780f9039a05ec01c9033034e0194073868d023e0362075c1a9013d00ee0d480b1095e12e425a81ef000e0f4c150934b216242b484f90b920ea1b8410c81a51ece04c401d40e7827204ec718817903ce012c0bd9207012a40f40c580b50db613d47eb40e5823e4822071c4b525fd03260fe81b9048604bc05fc659000501ce039930c817b137408340898caa000a043c0150042001ca4d80fc810b020c50181630641002607381f3000e391407c81db0aea07ac11c813f0002021c0448097046602f40798009010902f635e81ec81131af494e807503d9021e001868b2a1e025c19140858dde0994032870702de053c0998cfb003e14cc41687f303de066467240658e0e06a40e6809f02f6574407c81ef29361cd40ca81fb1b92094404a817323fe08c462940098d7a1bbc132813300120194042808721f6059c7778222810f00340cb819b01ca04c478c4085a1b6432483d8163001a0b9c77b81311e85019617582e91fc2003426e90791e72058c0988ed880131af437782650266019435e800904ca1bbc0b783fd0d7a053c0998085010e) (ReplayFast.packedGroup 6 0x421684ef2a22060c0538262802b060c0ba401381f20d12008c42300021074544400f80022afc2be8adc80170004562833715b9001e211816a800716f40c5815b0b52046c1ea80af24ce1c8c0314001836e04fc0018001039a11e40d88235001606bc05285148007054c0db800100be060411780070026000c141800f00660f4c12e88732445003e1418139022604ec00380f900be027c000826f0466103c00782c701fa3a3409680150246013438782a9004604642f680d28007004c09c811f022604ec0c0800701f206dc117805f013e00041379607002e08cc16380fd002a048c154800f025a0c1438680230006046406886df00f23a1c0d18010801f017c00081b70276001c1378233058e027c09c811301fa048c154801501f21cc400784f3005a18a408c4017800e06dc00080330d3e1a9c39c8841242e4cbc02c8017003218a4256881080330b2c1c582c4802f017c04f887302820042009c181000e03e40db822f00be027c000826f2c0e02c425784b90026004400b869f0d4e1ce496280590d6e0d6c00c8213299a0944ae78141028a048490b401980be027cb03803d067a022a00bc007000200cc132812d0e1a1c3c1cb810c802700040db8181045e12d425c84af014a02c400380f904de004c3988735006608cc38793f5002e04d48878019099a03f40334019800209bc11980a50162017c0db859d07de039473e94c1259e46da00bc0010162132c1f88017236d004e0db822f0002004c0968032802700040db8181045e12e425780a50162001c07c826f0d4e59b439c92c50d6e0d6c00c801b00260fba00dc00104de08cc353805f07020b1c1aa8281236d00660c98001014a02c4041805f013e09bc0a683d3003202b40709195063a0c6499b8355024e024411d92a5019e274a00bc879022a0392008cc19196e18c465d400f811e1672005c117000201244c04009940a0072001d03900063b1c000803b03ce003c25c80a5016200240e6807d001608a47d6903b054e0eec032400b800200ec05281e700fa003c04c80b10012073402f80112012006c1e98233000e069c00b800a8037000480484b903ca40ec0eb8fe1072610fc8e1401780be00f47d6833d00c9004601d81e704510026004900900be00040048017014a073401d80d50292079c022800f01620044120814c802f003c08480e68013000400180172052002425c839100420e3400d802512d5006e0008021071a12e400b801b004b04ec01a95688037000425c83911dc601b432984b31de63f840d9813b003603aa010c001097204ec00082bb050612e41c88ee300be027c00084b9096606cc7f0806d0ca63bcc00dc1390ab23adc00d88030339006e313916d22f636f40cf40098002017c00d8001205200247f0805f004200ec25a81e707220a4411483d320363fdc81d8359008201c48f6402180063b1a004c00100be002400dc0b1005204ec3bc80cc801300040018017071a002409d81370076029425a81e702f20e1c013805b09ea006a00bc00103f207dc0288da6801343bc1ca91c32075000e814800100be020c0158009002e04e409d8003005e00a4010877903ea087c01280cd009e0dbc6f2402f810604e403b813b072200bc15d804d26c255a42f7838d06dd00be0418ff70ca60184000890912d60682001c0031f59005e0018fad0056020c074811720520e44041838d0072005c484802f00620aec9cf8f471bfa00d49a84039872218b49e0896a802f423c0308017000100d61b78e7e804300043bc8025039a0084027402b80be027c001802b1f5900b600395d3025900ae04181390276156405a4003800600240e19008802f4f648f640038106000c14d8fe127be00ac001829b1fc2020c00781bf002d00ae001829b1fc2060c041805f01d24e7c352809e8007000c01689090062020c00bc05f1ee20dc402e400f81d60002001c0030013017c04f4003a072020c09d81bf20523dc406b8001039a0184046877322f645b402f804b000600cc0bd817d0d3e1de44208081027a389c80d8fe10a7614e431381250456067c2d3875b09921f92001c00106b20dd41b88fe10bd2091c313862521fe12cc8664001801200ec015800f00a607dc02f80c902f2000c06f813701460364004803b00025332007c009007603240bc8003008607e408984cd006a1412004c0030192017c00481f302d2037c09c400980ae000c09c80c9001e078c0bc8008801f000c09c807b019204ec02f8017058e0152004c003019248c40074003807e01cc001815103de022401581fd0a0600e415e813100cd0006064805f00de00ac04b8179096e45640048001012500fe0fe81ed007200fc03f803900560af401f81890dd607f4033403983fa00e201fc03b03fa00fa015c0690d1600ac03a803b008e01fe098886c808f01a4345807500760624375805f03fa28c4023806680eb07f401c802b819201a434580ab0086017c32c8087271201ec27d8629022613cc378817910a6078c01580c507d6012c02a407383fa07b2034c0c900ae00ec0bc80ab03fa017c0f680870a8e0fac950405783fa08fa021c05f03d601fa01ec0a1015100ee0bf9045007a12bc01d803d096a12e482c8f370166409a01ec00f040a017c2a9807e801f003c01e809f0086003c02b8fb702fe08040ff807507064a1480b81c11ef5)) (q (ReplayFast.packedGroup 3 0x4003800914e6025404f8add00062a2436182270306003a004c001000e025404f8415043604a2003c1f10002025404f80370862001419e806b1306001c005913b083a2b4404d84d714f1001e04a8019002e027c00381f100021b5c2188011077600dc0028015003e2a0400e800104c6073423c822d038e522485482b7210a0cdc004401f83e2000419f8036802b07c400080370c0a03740538a8101de005454340078002027c00393e704c5001e0f880010032001436b8007003b003400dc01f203500660f88001002e027c01b843100223d34534833714de006419f8a6a803307c400080372b7e0cf40354017836e) (ReplayFast.packedGroup 1 0x36e08a40008007012a2b740028003082610542078aaf01f61134539400383e20004003800515ba000c13180f904220034009801a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42522 : (runProg 6 (evenMask 217) (s42522,get4 s42522 0) p42522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h24 h44 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s42522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R (R Z7421 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z693 u16 16),Z4531,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5174 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),Z6210,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3860,Z7553,(R u65 Z130 65)⟩,⟨Z985,(R Z4768 u8 8),Z985,Z985⟩,⟨(R u103 Z1808 103),Z5327,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2673,(R Z6566 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z300,Z4103,(R Z7808 u104 104),Z300⟩,⟨(R Z1144 u88 88),Z4904,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5499,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u113 Z2933 113),Z6851,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z511 u106 106),Z4314,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1358,(R Z5038 u106 106),Z1358,Z1358⟩,⟨(R u45 Z2302 45),Z5779,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3382,Z7212,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R (R Z7448 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z771 u80 80),(R (R Z4596 u102 102) u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5212,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2529 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z178,(R Z3980 u8 8),Z7693,Z178⟩,⟨Z1004,(R (R Z4790 u8 8) u102 102),Z1004,Z1004⟩,⟨(R Z1842 u44 44),Z5367,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2750,(R Z6630 u44 44),Z2750,Z2750⟩⟩,⟨⟨Z340,(R Z4155 u102 102),Z340,Z340⟩,⟨(R Z1195 u88 88),(R Z4928 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5552 u102 102) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3054 60),(R (R Z6917 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z543,Z4349,Z543,Z543⟩,⟨(R u91 Z1408 91),Z5074,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 Z2330 45),Z5986,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3455,(R (R Z7271 u64 64) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u1 Z45 1)⟩,⟨Z904,Z4675,Z904,Z904⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5238 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R Z6374 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,(R (R Z4014 u8 8) u102 102),Z7738,Z194⟩,⟨(R Z1036 u88 88),(R Z4816 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1869 u104 104),Z5420,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u103 Z2816 103),(R (R Z6782 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u1 Z420 1),Z4209,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4955,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2211 u44 44),(R Z5608 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z6994 u44 44),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨Z568,(R Z4395 u106 106),Z568,Z568⟩,⟨(R u91 Z1441 91),Z5097,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u109 Z2409 109),Z6058,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3501,Z7323,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R (R Z7484 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z932,(R (R Z4744 u8 8) u106 106),Z932,Z932⟩,⟨Z1737,(R Z5280 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2614 113),Z6442,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,Z4061,(R (R Z7769 u44 44) u104 104),Z267⟩,⟨Z1095,(R Z4854 u8 8),Z1095,Z1095⟩,⟨Z1940,Z5458,Z1940,Z1940⟩,⟨(R u24 Z2859 24),Z6809,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z478,Z4240,Z478,Z478⟩,⟨Z1327,Z4985,Z1327,Z1327⟩,⟨Z2238,Z5712,Z2238,Z2238⟩,⟨Z3323,(R (R Z7080 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z612 u80 80),Z4447,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1485 93),Z5123,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2484 u80 80),Z6130,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3589,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u1 Z9 1)⟩,⟨Z714,Z4536,Z714,Z714⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5193,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2515 113),Z6238,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3868,(R Z7589 u104 104),(R Z162 u8 8)⟩,⟨Z992,(R Z4773 u8 8),Z992,Z992⟩,⟨Z1819,Z5334,Z1819,Z1819⟩,⟨(R Z2678 u124 124),Z6586,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4126,(R Z7824 u44 44),(R (R Z323 u8 8) u39 39)⟩,⟨Z1148,Z4911,Z1148,Z1148⟩,⟨(R u103 Z2029 103),(R Z5514 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u60 Z2949 60),(R Z6858 u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z517,Z4319,Z517,Z517⟩,⟨(R u91 Z1390 91),Z5057,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u109 Z2313 109),(R Z5802 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,(R Z7240 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u65 Z32 65)⟩,⟨Z776,(R Z4602 u102 102),Z776,Z776⟩,⟨(R u93 Z1582 93),Z5217,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z182,(R Z3990 u8 8),(R Z7698 u44 44),Z182⟩,⟨(R u24 Z1008 24),(R Z4795 u8 8),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1847,Z5376,Z1847,Z1847⟩,⟨(R u126 Z2762 126),Z6658,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u103 Z344 103),Z4167,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1199 u88 88),Z4933,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2154,(R Z5566 u106 106),Z2154,Z2154⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z6936 u16 16) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z547,Z4355,Z547,Z547⟩,⟨(R u91 Z1412 91),(R Z5079 u102 102),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2336 45),(R Z6002 u44 44),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3462,(R (R Z7296 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R (R (R Z7469 u16 16) u44 44) u80 80),(R u65 Z65 65)⟩,⟨Z908,Z4694,Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5258,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),Z6390,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4024 u8 8) u106 106),(R Z7743 u104 104),(R u1 Z206 1)⟩,⟨(R Z1040 u88 88),(R Z4821 u8 8),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1880 45),Z5425,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2823 103),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4213,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1254,Z4961,Z1254,Z1254⟩,⟨Z2219,(R Z5619 u102 102),Z2219,Z2219⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7010 u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4401,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1447 91),Z5105,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u109 Z2421 109),(R Z6074 u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3540,(R Z7362 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,Z7490,(R u1 Z102 1)⟩,⟨(R Z957 u27 27),(R Z4751 u8 8),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R Z1762 u106 106),Z5298,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2626,(R Z6502 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z276,Z4068,(R Z7774 u104 104),Z276⟩,⟨(R u24 Z1108 24),(R Z4863 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1947,Z5467,Z1947,Z1947⟩,⟨Z2871,Z6829,Z2871,Z2871⟩⟩,⟨⟨Z486,Z4270,Z486,Z486⟩,⟨Z1335,(R Z5003 u102 102),Z1335,Z1335⟩,⟨Z2273,(R Z5720 u102 102),Z2273,Z2273⟩,⟨Z3335,(R (R Z7145 u44 44) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z616 u80 80),Z4454,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1490 93),Z5142,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2490 49),Z6146,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3613,(R (R Z7407 u16 16) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R (R Z7440 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z720 u80 80),(R Z4556 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),Z5198,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),Z6258,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3882,(R Z7606 u104 104),(R Z166 u8 8)⟩,⟨(R u24 Z996 24),(R Z4778 u8 8),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1825,(R Z5343 u102 102),Z1825,Z1825⟩,⟨(R u49 Z2694 49),(R (R Z6601 u44 44) u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z329,Z4134,Z329,Z329⟩,⟨Z1164,Z4916,Z1164,Z1164⟩,⟨Z2047,Z5532,Z2047,Z2047⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z6862 u64 64) u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z530,Z4331,Z530,Z530⟩,⟨(R u91 Z1394 91),Z5062,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2318 109),(R Z5839 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3432,Z7251,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R (R Z7457 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4607 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,Z5225,Z1606,Z1606⟩,⟨(R u113 Z2553 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z186,(R Z3995 u8 8),(R Z7707 u104 104),Z186⟩,⟨Z1019,(R Z4803 u8 8),Z1019,Z1019⟩,⟨Z1854,(R Z5384 u102 102),Z1854,Z1854⟩,⟨Z2773,(R Z6698 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z380,Z4174,Z380,Z380⟩,⟨(R u24 Z1205 24),Z4941,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2159 u44 44),Z5573,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3195 126),(R (R Z6941 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u91 Z554 91),Z4377,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1427,Z5084,Z1427,Z1427⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6018,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3488,(R (R Z7302 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z923,(R Z4734 u8 8),Z923,Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5263,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),Z6410,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4032 u8 8),(R (R Z7747 u64 64) u104 104),(R u65 Z232 65)⟩,⟨Z1065,(R (R Z4831 u8 8) u106 106),Z1065,Z1065⟩,⟨Z1925,(R Z5434 u102 102),Z1925,Z1925⟩,⟨Z2840,(R (R Z6790 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z460,(R Z4220 u102 102),Z460,Z460⟩,⟨(R u93 Z1287 93),Z4969,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,(R Z5633 u106 106),Z2223,Z2223⟩,⟨(R u126 Z3306 126),(R Z7017 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z593,Z4406,Z593,Z593⟩,⟨Z1456,Z5110,Z1456,Z1456⟩,⟨(R (R Z2457 u16 16) u44 44),Z6090,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3550,(R Z7374 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,Z7512,(R u65 Z116 65)⟩,⟨(R u91 Z967 91),(R Z4755 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1787 u39 39),Z5314,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u60 Z2648 60),Z6534,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z287,Z4080,Z7782,Z287⟩,⟨Z1128,(R (R Z4871 u8 8) u102 102),Z1128,Z1128⟩,⟨(R u103 Z2015 103),(R Z5475 u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6833,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z497,(R Z4286 u106 106),Z497,Z497⟩,⟨Z1347,Z5008,Z1347,Z1347⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5734 u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3351,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4516,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),Z5151,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2495 49),(R (R Z6174 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3618,(R (R Z7412 u16 16) u80 80),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R (R Z7444 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z746 u16 16),Z4572,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),Z5204,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z174,Z3886,Z7688,Z174⟩,⟨(R u24 Z1000 24),(R Z4785 u8 8),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1834,Z5348,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R Z6614 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4147,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1187,Z4923,Z1187,Z1187⟩,⟨(R Z2056 u8 8),Z5537,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6869,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z537 u27 27),(R Z4336 u102 102),(R Z537 u27 27),(R Z537 u27 27)⟩,⟨(R u91 Z1403 91),Z5067,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u109 Z2324 109),Z5962,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3439,(R Z7266 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u104 104),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4653 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u88 88),Z5230,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2557 113),Z6350,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z190,(R Z4008 u8 8),Z7718,Z190⟩,⟨Z1029,(R Z4808 u8 8),Z1029,Z1029⟩,⟨Z1864,Z5403,Z1864,Z1864⟩,⟨Z2787,Z6766,Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4192,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1212 24),Z4947,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2204,(R Z5601 u106 106),Z2204,Z2204⟩,⟨(R u126 Z3199 126),Z6949,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u91 Z558 91),Z4383,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u60 Z1431 60),Z5092,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2386 45),Z6038,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3495,Z7307,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3793,(R (R (R Z7478 u16 16) u64 64) u80 80),Z88⟩,⟨Z927,(R Z4738 u8 8),Z927,Z927⟩,⟨Z1730,Z5272,Z1730,Z1730⟩,⟨(R u113 Z2604 113),Z6426,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z255,Z4050,(R (R Z7753 u44 44) u64 64),Z255⟩,⟨(R u93 Z1082 93),(R Z4849 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1934,Z5439,Z1934,Z1934⟩,⟨(R u24 Z2847 24),Z6796,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z471,Z4232,Z471,Z471⟩,⟨Z1307,Z4974,Z1307,Z1307⟩,⟨Z2233,Z5643,Z2233,Z2233⟩,⟨Z3318,(R (R Z7072 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z605,Z4431,Z605,Z605⟩,⟨(R u29 Z1473 29),(R Z5118 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6110 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3564,(R (R Z7398 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,Z7525,(R u65 Z126 65)⟩,⟨(R u91 Z971 91),(R (R Z4761 u8 8) u106 106),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u103 Z1796 103),(R Z5320 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2664,Z6550,Z2664,Z2664⟩⟩,⟨⟨(R Z296 u102 102),(R Z4087 u102 102),(R (R (R Z7802 u44 44) u64 64) u104 104),(R Z296 u102 102)⟩,⟨Z1140,(R (R Z4885 u8 8) u106 106),Z1140,Z1140⟩,⟨(R u103 Z2021 103),(R Z5489 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2895 49),Z6845,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z507 u106 106),Z4295,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1354,(R Z5023 u102 102),Z1354,Z1354⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z5754 u102 102) u106 106),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3359,(R (R Z7200 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4526 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5159 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),Z6194,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3633,(R (R (R Z7416 u16 16) u44 44) u80 80),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z4 1)⟩,⟨(R Z694 u16 16),Z4532,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z5178,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),Z6218,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z141,Z3861,Z7578,Z141⟩,⟨Z989,(R Z4769 u8 8),Z989,Z989⟩,⟨(R u103 Z1809 103),Z5329,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2675 u124 124),(R Z6570 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z314,Z4104,(R Z7809 u104 104),Z314⟩,⟨(R Z1145 u88 88),Z4906,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5510,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u113 Z2934 113),Z6853,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,Z4316,Z512,Z512⟩,⟨Z1359,Z5042,Z1359,Z1359⟩,⟨(R u45 Z2303 45),(R (R Z5796 u102 102) u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3384,(R Z7219 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R (R Z7450 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z772 u80 80),(R Z4597 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5213 u102 102),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2530 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z179,(R Z3984 u8 8),Z7694,Z179⟩,⟨Z1005,(R (R Z4792 u8 8) u106 106),Z1005,Z1005⟩,⟨(R Z1843 u44 44),Z5368,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2755 u62 62),(R Z6638 u44 44),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4156 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1196 u88 88),(R Z4930 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5553 u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3056 60),(R (R Z6932 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u91 Z544 91),Z4350,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1409 91),Z5075,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u45 Z2331 45),Z5990,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3456,(R (R Z7277 u44 44) u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z62 65)⟩,⟨Z905,Z4676,Z905,Z905⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5241,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),Z6378,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4015 u8 8) u102 102),(R Z7740 u64 64),(R u1 Z195 1)⟩,⟨(R Z1037 u88 88),(R (R Z4817 u8 8) u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1870 u104 104),Z5421,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2817,(R (R Z6783 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),Z4210,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4956,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z2212 u44 44),Z5612,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z6996,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z573,Z4397,Z573,Z573⟩,⟨(R u91 Z1442 91),Z5098,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6062,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3505,(R Z7324 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z933,(R Z4745 u8 8),Z933,Z933⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5281 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2615 113),(R Z6446 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4062,(R Z7771 u104 104),(R Z270 u8 8)⟩,⟨(R u24 Z1098 24),(R Z4855 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1943,Z5459,Z1943,Z1943⟩,⟨(R Z2861 u64 64),(R Z6810 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z479,Z4254,Z479,Z479⟩,⟨Z1328,Z4986,Z1328,Z1328⟩,⟨Z2239,Z5713,Z2239,Z2239⟩,⟨Z3325,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z613 u80 80),Z4449,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1486 93),Z5138,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6134,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3591,(R (R (R Z7404 u16 16) u44 44) u80 80),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R (R (R Z7437 u16 16) u44 44) u80 80),(R u1 Z11 1)⟩,⟨Z715,Z4538,Z715,Z715⟩,⟨(R u93 Z1531 93),Z5194,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),Z6242,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3875,(R Z7590 u44 44),(R Z163 u8 8)⟩,⟨Z993,(R Z4774 u8 8),Z993,Z993⟩,⟨Z1821,Z5335,Z1821,Z1821⟩,⟨(R Z2679 u124 124),Z6590,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4128,Z7833,(R (R Z324 u8 8) u39 39)⟩,⟨(R u24 Z1154 24),(R Z4912 u102 102),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2041,Z5515,Z2041,Z2041⟩,⟨(R u60 Z2962 60),(R Z6859 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z519,Z4325,Z519,Z519⟩,⟨(R u91 Z1391 91),Z5058,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2314 109),(R Z5803 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3422,Z7244,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R (R (R Z7454 u16 16) u44 44) u80 80),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4603 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5218,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z183,(R Z3991 u8 8),Z7699,Z183⟩,⟨Z1009,(R Z4799 u8 8),Z1009,Z1009⟩,⟨Z1848,Z5377,Z1848,Z1848⟩,⟨Z2764,Z6674,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z345 103),Z4170,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1200,Z4937,Z1200,Z1200⟩,⟨Z2156,(R Z5567 u106 106),Z2156,Z2156⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R Z6937 u16 16) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u91 Z548 91),Z4356,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1413,(R Z5081 u106 106),Z1413,Z1413⟩,⟨(R u45 Z2338 45),Z6006,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3463,(R (R Z7297 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R (R (R Z7470 u16 16) u44 44) u80 80),(R u65 Z66 65)⟩,⟨Z920,Z4695,Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5259 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z6394,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4028 u8 8),(R Z7744 u104 104),(R u65 Z221 65)⟩,⟨(R Z1041 u88 88),(R Z4822 u8 8),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5426,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2829 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4215,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1278 u27 27),Z4962,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2220,(R Z5620 u102 102),Z2220,Z2220⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7011 u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4403,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1450,(R Z5106 u102 102),Z1450,Z1450⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6078,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3545,(R (R Z7370 u44 44) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,(R Z7494 u44 44),(R u1 Z103 1)⟩,⟨Z959,(R Z4752 u8 8),Z959,Z959⟩,⟨(R (R Z1763 u102 102) u106 106),Z5299,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2628,(R Z6506 u44 44),Z2628,Z2628⟩⟩,⟨⟨Z281,Z4070,(R (R Z7775 u64 64) u104 104),Z281⟩,⟨(R u24 Z1111 24),(R Z4864 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1948,Z5468,Z1948,Z1948⟩,⟨Z2877,Z6830,Z2877,Z2877⟩⟩,⟨⟨Z488,Z4272,Z488,Z488⟩,⟨Z1342,(R Z5005 u106 106),Z1342,Z1342⟩,⟨Z2275,(R Z5721 u102 102),Z2275,Z2275⟩,⟨Z3337,(R (R Z7188 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z617 u80 80),Z4455,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1491 93),Z5143,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2491 49),Z6154,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3614,(R (R Z7408 u16 16) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R (R Z7441 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z721 u80 80),(R Z4563 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5199 u102 102),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2521 113),(R Z6262 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3883,(R Z7607 u104 104),(R Z167 u8 8)⟩,⟨Z997,(R Z4779 u8 8),Z997,Z997⟩,⟨Z1828,(R Z5345 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R (R Z6602 u44 44) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4135,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1167,Z4917,Z1167,Z1167⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5533 u102 102),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2999,(R Z6863 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R Z533 u27 27),Z4332,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u91 Z1395 91),Z5063,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2319 109),(R Z5843 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3433,(R Z7257 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R (R Z7458 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4608 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5226 u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z187,(R Z3996 u8 8),(R Z7708 u104 104),Z187⟩,⟨Z1023,(R (R Z4804 u8 8) u102 102),Z1023,Z1023⟩,⟨Z1858,(R Z5385 u102 102),Z1858,Z1858⟩,⟨(R u126 Z2775 126),(R Z6723 u104 104),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4175,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1206 24),Z4942,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2160 u44 44),Z5577,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 Z3196 126),(R (R Z6943 u16 16) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R u91 Z555 91),Z4378,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u60 Z1428 60),Z5088,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2382,(R Z6026 u64 64),Z2382,Z2382⟩,⟨Z3489,(R (R Z7304 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R (R Z7474 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z924,(R Z4735 u8 8),Z924,Z924⟩,⟨Z1712,Z5264,Z1712,Z1712⟩,⟨(R u49 Z2591 49),Z6414,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4033 u8 8),(R Z7748 u44 44),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),(R Z4832 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1928,(R Z5436 u106 106),Z1928,Z1928⟩,⟨Z2841,(R (R Z6791 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z465,(R Z4227 u106 106),Z465,Z465⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z4970 u102 102),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2224,(R Z5634 u106 106),Z2224,Z2224⟩,⟨Z3310,Z7022,Z3310,Z3310⟩⟩,⟨⟨Z595,Z4408,Z595,Z595⟩,⟨(R Z1465 u124 124),Z5111,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6094,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3553,(R (R Z7376 u64 64) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,Z7516,(R u65 Z117 65)⟩,⟨Z968,(R Z4757 u8 8),Z968,Z968⟩,⟨(R Z1788 u39 39),Z5316,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2651,(R Z6538 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z290,Z4083,(R (R Z7797 u44 44) u104 104),Z290⟩,⟨Z1131,(R (R Z4872 u8 8) u102 102),Z1131,Z1131⟩,⟨(R u103 Z2016 103),(R Z5476 u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6840 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z499,(R Z4287 u106 106),Z499,Z499⟩,⟨Z1348,(R Z5012 u102 102),Z1348,Z1348⟩,⟨(R (R Z2291 u106 106) u124 124),Z5738,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3352,(R (R (R Z7195 u16 16) u44 44) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4518 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5152,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2500 49),Z6178,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3619,(R (R Z7413 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),Z4576,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),Z5208,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z175,(R Z3974 u8 8),(R Z7689 u104 104),Z175⟩,⟨(R u24 Z1001 24),(R Z4786 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1837,Z5363,Z1837,Z1837⟩,⟨(R u113 Z2726 113),(R Z6618 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z334,Z4148,Z334,Z334⟩,⟨Z1190,Z4924,Z1190,Z1190⟩,⟨Z2083,Z5538,Z2083,Z2083⟩,⟨(R u91 Z3041 91),(R Z6873 u64 64),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨Z539,(R Z4343 u106 106),Z539,Z539⟩,⟨(R u91 Z1405 91),Z5068,(R u91 Z1405 91),(R u91 Z1405 91)⟩,⟨(R u109 Z2326 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R Z7267 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z42 1)⟩,⟨Z883,(R Z4655 u106 106),Z883,Z883⟩,⟨(R Z1655 u80 80),Z5231,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2558 113),Z6358,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z191,(R Z4011 u8 8),(R Z7733 u104 104),Z191⟩,⟨Z1030,(R Z4809 u8 8),Z1030,Z1030⟩,⟨(R Z1865 u104 104),Z5404,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u63 Z2796 63),Z6770,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4194,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1214 24),Z4948,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2207,Z5602,Z2207,Z2207⟩,⟨(R u126 Z3201 126),Z6982,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z560,Z4384,Z560,Z560⟩,⟨(R u60 Z1432 60),(R Z5093 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6042 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3496,Z7311,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R (R Z7479 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z928,(R Z4740 u8 8),Z928,Z928⟩,⟨Z1734,Z5273,Z1734,Z1734⟩,⟨(R u113 Z2605 113),Z6430,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z256,Z4051,Z7754,Z256⟩,⟨(R u93 Z1083 93),(R (R Z4850 u8 8) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1935,Z5454,Z1935,Z1935⟩,⟨(R u24 Z2850 24),(R Z6799 u44 44),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z472,Z4235,Z472,Z472⟩,⟨Z1310,Z4975,Z1310,Z1310⟩,⟨Z2235,(R Z5708 u102 102),Z2235,Z2235⟩,⟨Z3319,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z606,(R Z4433 u102 102),Z606,Z606⟩,⟨(R u29 Z1475 29),(R Z5120 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2467,Z6114,Z2467,Z2467⟩,⟨Z3566,(R (R Z7400 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,Z7526,(R u65 Z127 65)⟩,⟨(R u91 Z979 91),(R Z4762 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u103 Z1797 103),Z5321,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2666,Z6554,Z2666,Z2666⟩⟩,⟨⟨(R Z297 u102 102),(R Z4095 u106 106),(R Z7803 u104 104),(R Z297 u102 102)⟩,⟨Z1141,(R Z4889 u8 8),Z1141,Z1141⟩,⟨(R u103 Z2022 103),(R Z5490 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2921 113),(R Z6847 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z508 u106 106),Z4296,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1355,(R Z5024 u102 102),Z1355,Z1355⟩,⟨(R u45 Z2297 45),(R Z5757 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3372,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z671,(R Z4527 u106 106),Z671,Z671⟩,⟨(R u29 Z1503 29),(R Z5160 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2508 113),Z6198,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3635,(R (R Z7417 u16 16) u80 80),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R (R Z7434 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z695 u16 16),Z4534,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),Z5179,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),Z6226,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z150,Z3864,(R Z7581 u44 44),Z150⟩,⟨(R u24 Z990 24),(R Z4770 u8 8),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1815,Z5330,Z1815,Z1815⟩,⟨(R Z2676 u124 124),Z6578,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z317,Z4106,(R (R Z7811 u64 64) u104 104),Z317⟩,⟨Z1146,Z4907,Z1146,Z1146⟩,⟨(R (R u103 Z2027 103) u104 104),Z5511,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2942 u125 125),(R Z6855 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z513,Z4317,Z513,Z513⟩,⟨(R u91 Z1388 91),Z5043,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u45 Z2306 45),(R (R Z5797 u102 102) u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3385,Z7221,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R (R Z7451 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z773 u80 80),(R Z4599 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5215 u106 106),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2531 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z180,(R Z3986 u8 8),(R Z7696 u64 64),Z180⟩,⟨(R u24 Z1006 24),(R Z4793 u8 8),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1844 u44 44),Z5369,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2756 u62 62),(R Z6646 u44 44),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4162 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1197 u88 88),Z4931,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2133 u106 106),(R Z5554 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3061 60),(R (R Z6933 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z545,Z4352,Z545,Z545⟩,⟨(R u91 Z1410 91),Z5077,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2333 45),Z5994,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3458,(R Z7282 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z63 65)⟩,⟨Z906,Z4680,Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5242,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),Z6382,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4016 u8 8) u102 102),(R (R Z7741 u44 44) u104 104),(R u1 Z200 1)⟩,⟨(R Z1038 u88 88),(R (R Z4819 u8 8) u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1871,(R Z5422 u102 102),Z1871,Z1871⟩,⟨(R u103 Z2819 103),(R (R Z6784 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4211,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z4957 u102 102),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2215,Z5613,Z2215,Z2215⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7001 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z579,Z4399,Z579,Z579⟩,⟨(R u91 Z1444 91),Z5102,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u109 Z2412 109),Z6066,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3506,Z7343,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R (R Z7486 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z934,(R Z4746 u8 8),Z934,Z934⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5293 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2616 113),Z6494,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z273 u8 8),Z4065,(R Z7772 u104 104),(R Z273 u8 8)⟩,⟨(R u24 Z1099 24),(R (R Z4859 u8 8) u102 102),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1945,Z5460,Z1945,Z1945⟩,⟨Z2867,(R Z6811 u44 44),Z2867,Z2867⟩⟩,⟨⟨Z480,Z4256,Z480,Z480⟩,⟨Z1330,Z4987,Z1330,Z1330⟩,⟨Z2240,(R (R Z5718 u102 102) u106 106),Z2240,Z2240⟩,⟨Z3328,(R Z7106 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z614 u80 80),Z4451,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5139 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6138 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3595,(R (R Z7405 u16 16) u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3652,(R (R Z7438 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z718 u80 80),Z4539,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),Z5195,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),Z6250,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3880,(R Z7597 u104 104),(R Z164 u8 8)⟩,⟨(R u24 Z994 24),(R (R Z4775 u8 8) u102 102),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1822,Z5341,Z1822,Z1822⟩,⟨(R Z2680 u124 124),Z6594,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4130,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u24 Z1155 24),(R Z4914 u106 106),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2042,Z5516,Z2042,Z2042⟩,⟨(R u126 Z2979 126),(R Z6860 u104 104),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z521,Z4326,Z521,Z521⟩,⟨(R u91 Z1392 91),Z5059,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u109 Z2315 109),(R Z5807 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3424,Z7248,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3715,(R (R Z7455 u16 16) u80 80),Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4604 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5222,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2551 113),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z184,(R Z3992 u8 8),Z7700,Z184⟩,⟨Z1017,(R Z4800 u8 8),Z1017,Z1017⟩,⟨Z1852,Z5378,Z1852,Z1852⟩,⟨(R u126 Z2769 126),Z6690,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u103 Z346 103),Z4171,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1202 24),Z4938,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2157 u44 44),(R Z5568 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u91 Z550 91),Z4369,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1425,Z5082,Z1425,Z1425⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6010,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3465,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R (R (R Z7471 u16 16) u44 44) u80 80),(R u65 Z67 65)⟩,⟨Z921,Z4696,Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5261 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6398 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4029 u8 8),(R Z7745 u104 104),(R u65 Z226 65)⟩,⟨Z1042,(R Z4827 u8 8),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5432,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2832 103),(R (R Z6788 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z455,Z4216,Z455,Z455⟩,⟨(R u93 (R u91 Z1281 91) 93),Z4966,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2221,(R Z5621 u102 102),Z2221,Z2221⟩,⟨(R u126 Z3304 126),(R Z7012 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4404,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1451,(R Z5108 u106 106),Z1451,Z1451⟩,⟨Z2435,Z6082,Z2435,Z2435⟩,⟨Z3546,(R Z7371 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3818,Z7495,(R u1 Z104 1)⟩,⟨(R Z960 u27 27),(R Z4753 u8 8),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1765,Z5303,Z1765,Z1765⟩,⟨(R u60 Z2645 60),Z6510,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z284,Z4078,(R Z7776 u44 44),Z284⟩,⟨Z1114,(R (R (R Z4869 u8 8) u102 102) u106 106),Z1114,Z1114⟩,⟨Z1949,Z5469,Z1949,Z1949⟩,⟨(R Z2887 u104 104),(R Z6831 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z491,Z4276,Z491,Z491⟩,⟨Z1343,Z5006,Z1343,Z1343⟩,⟨Z2277,(R Z5732 u106 106),Z2277,Z2277⟩,⟨Z3339,(R (R Z7191 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z618,Z4514,Z618,Z618⟩,⟨(R u93 Z1493 93),Z5144,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),Z6162,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3615,(R (R Z7409 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R (R Z7442 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z722,Z4567,Z722,Z722⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5202,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2522,Z6270,Z2522,Z2522⟩⟩,⟨⟨Z172,Z3884,(R Z7612 u44 44),Z172⟩,⟨Z998,(R Z4780 u8 8),Z998,Z998⟩,⟨Z1830,Z5346,Z1830,Z1830⟩,⟨(R u113 Z2714 113),(R Z6606 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z331,Z4136,Z331,Z331⟩,⟨Z1174,Z4921,Z1174,Z1174⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5535 u106 106),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6864 u44 44),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z535 u27 27),(R Z4334 u102 102),(R Z535 u27 27),(R Z535 u27 27)⟩,⟨(R u91 Z1396 91),(R Z5064 u102 102),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u109 Z2321 109),Z5853,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3434,Z7259,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R (R Z7459 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4651 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,(R Z5228 u106 106),Z1639,Z1639⟩,⟨(R u113 Z2555 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z188,(R Z4005 u8 8),(R Z7709 u104 104),Z188⟩,⟨Z1024,(R (R Z4806 u8 8) u106 106),Z1024,Z1024⟩,⟨Z1859,(R Z5398 u106 106),Z1859,Z1859⟩,⟨(R u126 Z2778 126),(R (R Z6749 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4176,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1208 24),(R Z4943 u102 102),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2162 u44 44),Z5598,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3197 126),(R (R Z6944 u16 16) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z556,Z4379,Z556,Z556⟩,⟨(R u60 Z1429 60),Z5089,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2383 45),Z6030,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3491,(R (R Z7305 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R (R Z7475 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z925,(R Z4736 u8 8),Z925,Z925⟩,⟨Z1723,(R Z5270 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2602 113),(R Z6418 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,(R Z4034 u8 8),(R Z7749 u44 44),Z244⟩,⟨(R u93 Z1076 93),(R Z4833 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1930,Z5437,Z1930,Z1930⟩,⟨(R u24 Z2844 24),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z466,(R Z4228 u106 106),Z466,Z466⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z4972 u106 106),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2225,Z5638,Z2225,Z2225⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7068 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z600,Z4426,Z600,Z600⟩,⟨(R u29 Z1468 29),Z5116,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6098 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3555,(R Z7387 u64 64),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,Z7517,(R u65 Z118 65)⟩,⟨Z969,(R Z4758 u8 8),Z969,Z969⟩,⟨Z1789,Z5317,Z1789,Z1789⟩,⟨Z2660,(R Z6542 u44 44),Z2660,Z2660⟩⟩,⟨⟨Z294,Z4084,(R (R Z7798 u44 44) u104 104),Z294⟩,⟨Z1138,(R (R Z4883 u8 8) u106 106),Z1138,Z1138⟩,⟨(R u103 Z2019 103),(R Z5477 u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6841 u44 44),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z502,(R Z4288 u106 106),Z502,Z502⟩,⟨Z1349,Z5017,Z1349,Z1349⟩,⟨(R (R Z2292 u106 106) u124 124),Z5739,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3353,(R (R Z7197 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4519 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,Z5153,Z1500,Z1500⟩,⟨(R u49 Z2505 49),Z6182,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3620,(R (R Z7414 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R (R (R Z7446 u16 16) u44 44) u80 80),(R u65 Z26 65)⟩,⟨(R Z748 u16 16),(R (R Z4594 u102 102) u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5209,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2526 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z176,(R Z3976 u8 8),Z7691,Z176⟩,⟨(R u24 Z1002 24),(R Z4788 u8 8),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1839 u44 44),(R Z5364 u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2731 u125 125),(R Z6622 u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u103 Z335 103),Z4152,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1192,Z4926,Z1192,Z1192⟩,⟨(R u45 Z2084 45),(R Z5542 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u91 Z3045 91),(R Z6877 u64 64),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u91 Z541 91),Z4346,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1406 91),Z5069,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5974,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3452,(R Z7269 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z43 1)⟩,⟨Z894,(R Z4656 u106 106),Z894,Z894⟩,⟨(R (R Z1656 u80 80) u88 88),Z5236,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2574,Z6362,Z2574,Z2574⟩⟩,⟨⟨Z192,(R Z4012 u8 8),(R Z7734 u44 44),Z192⟩,⟨Z1031,(R Z4813 u8 8),Z1031,Z1031⟩,⟨(R Z1866 u104 104),Z5408,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u63 Z2805 63),(R (R Z6779 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z406,Z4195,Z406,Z406⟩,⟨(R u24 Z1216 24),Z4952,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2209,Z5603,Z2209,Z2209⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z6984 u104 104),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z565,(R Z4386 u102 102),Z565,Z565⟩,⟨(R u60 Z1433 60),(R Z5095 u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2395 45),Z6046,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3498,Z7314,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3795,(R (R Z7481 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z930,(R Z4741 u8 8),Z930,Z930⟩,⟨Z1735,(R (R Z5278 u102 102) u106 106),Z1735,Z1735⟩,⟨(R u113 Z2612 113),Z6434,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z264,Z4055,Z7755,Z264⟩,⟨(R u93 Z1088 93),(R (R Z4852 u8 8) u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1936,(R Z5455 u102 102),Z1936,Z1936⟩,⟨(R u24 Z2853 24),Z6801,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z475,Z4236,Z475,Z475⟩,⟨Z1321,Z4980,Z1321,Z1321⟩,⟨Z2236,(R Z5710 u106 106),Z2236,Z2236⟩,⟨Z3320,(R (R (R Z7075 u16 16) u44 44) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z607,(R Z4434 u102 102),Z607,Z607⟩,⟨(R (R u29 Z1483 29) u61 61),Z5121,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2473,Z6118,Z2473,Z2473⟩,⟨Z3569,(R (R Z7401 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,Z7533,(R u65 Z128 65)⟩,⟨(R u91 Z980 91),(R Z4763 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u103 Z1798 103),Z5322,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2667,Z6558,Z2667,Z2667⟩⟩,⟨⟨(R Z298 u102 102),Z4099,(R Z7804 u104 104),(R Z298 u102 102)⟩,⟨(R Z1142 u88 88),(R Z4890 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2023 103),Z5494,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2927 113),(R Z6848 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z509 u106 106),Z4298,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1356,(R Z5025 u102 102),Z1356,Z1356⟩,⟨(R u45 Z2298 45),(R Z5770 u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3373,Z7204,Z3373,Z3373⟩⟩,⟨⟨Z688,(R Z4528 u106 106),Z688,Z688⟩,⟨(R u29 Z1505 29),(R Z5161 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R Z6202 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3639,(R (R Z7419 u16 16) u80 80),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R (R Z7435 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z696,Z4535,Z696,Z696⟩,⟨(R u93 Z1529 93),Z5183,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2514 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z156,Z3866,Z7582,Z156⟩,⟨Z991,(R Z4771 u8 8),Z991,Z991⟩,⟨Z1818,(R Z5331 u102 102),Z1818,Z1818⟩,⟨Z2677,Z6582,Z2677,Z2677⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4123,(R (R Z7822 u44 44) u64 64),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1147 u88 88),Z4910,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5512 u102 102),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2946,(R (R Z6856 u44 44) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z516,Z4318,Z516,Z516⟩,⟨(R u91 Z1389 91),Z5047,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z5798 u102 102) u106 106),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3413,Z7224,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R Z774 u80 80),(R Z4601 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),Z5216,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z181,(R Z3988 u8 8),(R Z7697 u104 104),Z181⟩,⟨(R u24 Z1007 24),(R Z4794 u8 8),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1846,(R Z5373 u102 102),Z1846,Z1846⟩,⟨Z2757,Z6654,Z2757,Z2757⟩⟩,⟨⟨Z343,(R Z4163 u106 106),Z343,Z343⟩,⟨(R Z1198 u88 88),Z4932,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2145,(R Z5555 u102 102),Z2145,Z2145⟩,⟨(R u60 Z3067 60),(R (R Z6935 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u91 Z546 91),Z4354,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1411 91),Z5078,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2334 45),(R Z5998 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,(R (R Z7293 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R (R (R Z7468 u16 16) u44 44) u80 80),(R u65 Z64 65)⟩,⟨Z907,Z4693,Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5243,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),Z6386,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4023 u8 8) u106 106),(R Z7742 u104 104),(R u1 Z201 1)⟩,⟨Z1039,(R Z4820 u8 8),Z1039,Z1039⟩,⟨(R u45 Z1879 45),(R Z5424 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2820,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z441 65),Z4212,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4960,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2217,(R (R Z5618 u102 102) u106 106),Z2217,Z2217⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7009 u44 44) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4400,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1445 91),Z5104,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6070 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3521,(R Z7354 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨Z936,(R Z4747 u8 8),Z936,Z936⟩,⟨(R Z1761 u102 102),(R Z5294 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2617 113),Z6498,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z275,Z4066,(R Z7773 u104 104),Z275⟩,⟨(R u24 Z1107 24),(R Z4862 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1946,(R Z5464 u102 102),Z1946,Z1946⟩,⟨Z2868,Z6813,Z2868,Z2868⟩⟩,⟨⟨Z483,Z4258,Z483,Z483⟩,⟨Z1333,Z5002,Z1333,Z1333⟩,⟨Z2241,(R Z5719 u102 102),Z2241,Z2241⟩,⟨Z3333,Z7123,Z3333,Z3333⟩⟩,⟨⟨Z615,Z4452,Z615,Z615⟩,⟨(R u93 Z1489 93),(R Z5141 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6142 u44 44),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3596,(R (R Z7406 u16 16) u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R (R Z7439 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z719 u80 80),(R Z4553 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5197,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2518 113),Z6254,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z165,Z3881,(R (R Z7605 u44 44) u104 104),Z165⟩,⟨(R u24 Z995 24),(R (R Z4777 u8 8) u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1824,Z5342,Z1824,Z1824⟩,⟨(R u49 Z2682 49),(R Z6598 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,Z4131,Z328,Z328⟩,⟨(R u24 Z1158 24),Z4915,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2044,Z5517,Z2044,Z2044⟩,⟨(R u126 Z2990 126),(R Z6861 u104 104),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z525,Z4330,Z525,Z525⟩,⟨(R u91 Z1393 91),Z5060,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u109 Z2317 109),(R Z5838 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3427,(R Z7249 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R (R Z7456 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4606 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),Z5224,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z185,(R Z3994 u8 8),(R Z7706 u104 104),Z185⟩,⟨Z1018,(R Z4802 u8 8),Z1018,Z1018⟩,⟨Z1853,(R (R Z5383 u102 102) u106 106),Z1853,Z1853⟩,⟨(R u126 Z2771 126),Z6694,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z347,Z4172,Z347,Z347⟩,⟨(R u24 Z1203 24),Z4939,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2158 u44 44),Z5572,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R (R Z6939 u16 16) u44 44) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z551,Z4370,Z551,Z551⟩,⟨(R u60 Z1426 60),Z5083,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2359 109),Z6014,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3467,(R (R (R Z7300 u16 16) u44 44) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R (R (R Z7472 u16 16) u44 44) u80 80),(R u65 Z68 65)⟩,⟨Z922,(R Z4733 u8 8),Z922,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5262,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),Z6406,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4031 u8 8),(R Z7746 u104 104),(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),(R (R Z4829 u8 8) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),Z5433,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2835 u127 127),(R (R Z6789 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z459,(R Z4219 u102 102),Z459,Z459⟩,⟨(R u93 Z1286 93),Z4968,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2222,(R Z5632 u106 106),Z2222,Z2222⟩,⟨(R u126 Z3305 126),(R (R Z7015 u64 64) u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4405,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1453,Z5109,Z1453,Z1453⟩,⟨(R (R Z2456 u44 44) u64 64),Z6086,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3547,(R Z7372 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3821,Z7496,(R u65 Z115 65)⟩,⟨(R Z962 u27 27),(R Z4754 u8 8),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z1786 u39 39),Z5313,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u60 Z2646 60),Z6518,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z285,Z4079,(R (R Z7781 u44 44) u64 64),Z285⟩,⟨Z1127,(R (R Z4870 u8 8) u102 102),Z1127,Z1127⟩,⟨Z1950,(R (R Z5474 u102 102) u106 106),Z1950,Z1950⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6832 u44 44),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z496,(R Z4280 u102 102),Z496,Z496⟩,⟨Z1344,Z5007,Z1344,Z1344⟩,⟨Z2286,(R Z5733 u106 106),Z2286,Z2286⟩,⟨Z3341,(R (R Z7192 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4515,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R Z5148 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2494 49),Z6170,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3616,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨Z724,Z4568,Z724,Z724⟩,⟨Z1553,Z5203,Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z6278,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z173,Z3885,(R Z7622 u64 64),Z173⟩,⟨Z999,(R Z4784 u8 8),Z999,Z999⟩,⟨Z1831,Z5347,Z1831,Z1831⟩,⟨(R u113 Z2719 113),(R Z6610 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z332,Z4146,Z332,Z332⟩,⟨Z1186,Z4922,Z1186,Z1186⟩,⟨(R (R Z2055 u8 8) u39 39),Z5536,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z6868 u44 44) u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z536 u27 27),(R Z4335 u102 102),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u91 Z1400 91),(R Z5066 u106 106),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u109 Z2322 109),Z5954,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3437,(R (R Z7265 u44 44) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4652 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5229,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z189,(R Z4006 u8 8),(R Z7712 u44 44),Z189⟩,⟨Z1025,(R Z4807 u8 8),Z1025,Z1025⟩,⟨Z1860,(R Z5399 u106 106),Z1860,Z1860⟩,⟨(R Z2783 u102 102),(R Z6756 u104 104),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4190,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1210 24),Z4946,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2189,(R Z5599 u102 102),Z2189,Z2189⟩,⟨(R u126 Z3198 126),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u91 Z557 91),Z4382,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1430,Z5091,Z1430,Z1430⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6034,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3493,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z87,Z3773,(R (R Z7477 u16 16) u80 80),Z87⟩,⟨Z926,(R Z4737 u8 8),Z926,Z926⟩,⟨Z1729,Z5271,Z1729,Z1729⟩,⟨(R u113 Z2603 113),(R Z6422 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,(R Z4036 u8 8),(R Z7750 u44 44),Z247⟩,⟨(R u93 Z1077 93),(R Z4834 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1931,Z5438,Z1931,Z1931⟩,⟨Z2846,Z6795,Z2846,Z2846⟩⟩,⟨⟨Z470,Z4231,Z470,Z470⟩,⟨(R u93 Z1299 93),Z4973,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2230,Z5639,Z2230,Z2230⟩,⟨Z3317,(R (R Z7071 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z601,Z4427,Z601,Z601⟩,⟨(R u29 Z1470 29),Z5117,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6106,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3563,Z7388,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,Z7522,(R u65 Z125 65)⟩,⟨(R u91 Z970 91),(R (R Z4759 u8 8) u102 102),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1791 u39 39),(R Z5318 u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2661,Z6546,Z2661,Z2661⟩⟩,⟨⟨(R Z295 u102 102),(R Z4086 u102 102),(R (R Z7799 u44 44) u104 104),(R Z295 u102 102)⟩,⟨Z1139,(R (R Z4884 u8 8) u106 106),Z1139,Z1139⟩,⟨(R u103 Z2020 103),(R Z5488 u106 106),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2893,Z6843,Z2893,Z2893⟩⟩,⟨⟨Z506,Z4292,Z506,Z506⟩,⟨Z1353,(R (R Z5022 u102 102) u106 106),Z1353,Z1353⟩,⟨(R Z2293 u124 124),Z5743,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3357,(R (R Z7199 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4520 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z5158 u102 102) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),Z6190,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3632,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R (R Z7447 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z767,(R (R Z4595 u102 102) u106 106),Z767,Z767⟩,⟨(R u29 Z1567 29),Z5211,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),(R (R Z6309 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z177,(R Z3978 u8 8),Z7692,Z177⟩,⟨Z1003,(R Z4789 u8 8),Z1003,Z1003⟩,⟨(R Z1840 u44 44),(R Z5366 u106 106),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2734,(R (R Z6626 u64 64) u104 104),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z336 103),(R Z4154 u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1193,Z4927,Z1193,Z1193⟩,⟨(R u109 Z2121 109),Z5547,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6902 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z542,Z4347,Z542,Z542⟩,⟨(R u91 Z1407 91),Z5073,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2329,Z5978,Z2329,Z2329⟩,⟨Z3454,(R Z7270 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z44 1)⟩,⟨Z900,(R Z4659 u106 106),Z900,Z900⟩,⟨(R (R Z1657 u80 80) u88 88),Z5237,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,Z6366,Z2575,Z2575⟩⟩,⟨⟨Z193,(R (R Z4013 u8 8) u102 102),Z7736,Z193⟩,⟨Z1035,(R Z4815 u8 8),Z1035,Z1035⟩,⟨(R Z1867 u104 104),Z5418,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z6780 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u1 Z408 1),Z4200,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1219 24),Z4953,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2210 u44 44),Z5604,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R Z3207 u125 125) 126),Z6987,(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨Z567,(R Z4388 u102 102),Z567,Z567⟩,⟨(R u91 Z1440 91),Z5096,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6050,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3500,Z7316,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z931,(R (R Z4742 u8 8) u102 102),Z931,Z931⟩,⟨Z1736,(R Z5279 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z6438,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z265,Z4060,(R Z7758 u64 64),Z265⟩,⟨Z1091,(R Z4853 u8 8),Z1091,Z1091⟩,⟨Z1937,(R Z5457 u106 106),Z1937,Z1937⟩,⟨(R u24 Z2856 24),Z6808,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z477,Z4239,Z477,Z477⟩,⟨Z1322,(R Z4982 u102 102),Z1322,Z1322⟩,⟨Z2237,Z5711,Z2237,Z2237⟩,⟨Z3321,(R (R Z7076 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z611,(R Z4443 u106 106),Z611,Z611⟩,⟨(R u93 Z1484 93),Z5122,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6126,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3570,(R (R Z7402 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R Z7546 u44 44),(R u65 Z129 65)⟩,⟨(R u91 Z982 91),(R Z4764 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1800,Z5323,Z1800,Z1800⟩,⟨Z2670,Z6562,Z2670,Z2670⟩⟩,⟨⟨(R Z299 u102 102),Z4101,(R Z7805 u104 104),(R Z299 u102 102)⟩,⟨(R Z1143 u88 88),(R Z4894 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5495,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u113 Z2928 113),(R Z6849 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4313,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1357,(R Z5037 u106 106),Z1357,Z1357⟩,⟨(R u45 Z2299 45),Z5775,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3375,Z7209,Z3375,Z3375⟩⟩,⟨⟨(R Z692 u16 16),Z4530,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5173 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2510 113),(R Z6206 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3641,(R (R Z7420 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42522 ok42522)
