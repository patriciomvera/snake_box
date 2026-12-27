import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s26713 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 878288799225069596) (lf 548869) (lf 548869)) (node (lf 1515687) (lf 8265096193911231774748) (lf 1515687) (lf 1515687)) (node (lf 57729259970569) (lf 13959913552) (lf 57729259970569) (lf 57729259970569)) (lf 68726792478765)) (node (node (lf 10268778629) (lf 900815587818102830) (lf 10268778629) (lf 10268778629)) (node (lf 8929043885775664726162) (lf 7896017206044386557996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 8560172030501967134728) (lf 6510223437) (lf 6510223437)) (lf 135805928259766)) (node (node (lf 46732801187861) (lf 13690830883) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 138550143057966) (lf 12416622745) (lf 12416622745)) (node (lf 712729) (lf 129753378816036) (lf 712729) (lf 712729)) (lf 3490077)) (node (node (lf 84122707067016) (lf 9297978751853001097240) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819226783) (lf 112163608428616) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 8560226100085774745656) (lf 843877) (lf 843877)) (lf 3539291))) (node (node (node (lf 1597587) (lf 963859940924637212) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 6641611579735509680158) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044945627757707400) (lf 1130511269615927332) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1957999)) (node (node (lf 3020136461) (lf 963877534721294388) (lf 3020136461) (lf 3020136461)) (node (lf 134702859493557) (lf 8265042159511796252716) (lf 134702859493557) (lf 134702859493557)) (node (lf 14295916691) (lf 130851279847436) (lf 14295916691) (lf 14295916691)) (lf 2072701)) (node (node (lf 117108525670533) (lf 14362894422) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056381) (lf 7822338320538517733428) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 127555697705016) (lf 1810635) (lf 1810635)) (lf 3326247)) (node (node (lf 103914386137229) (lf 8265105198911463276568) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 9298167931624653324364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 9002947964452679057476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244397))) (node (node (node (lf 10000375941) (lf 878301993499017246) (lf 10000375941) (lf 10000375941)) (node (lf 11068532865973856010252) (lf 7896071241543333707806) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947140) (lf 1130531062973005892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16309182643)) (node (node (lf 253967) (lf 1135007172595253302) (lf 253967) (lf 253967)) (node (lf 65424633159703) (lf 6715425586424339398702) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206549) (lf 134149948997646) (lf 134705007206549) (lf 134705007206549)) (lf 210014640652350)) (node (node (lf 100615582834835) (lf 85772107743256) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074925) (lf 105565330604086) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 129755660517446) (lf 6510321693) (lf 6510321693)) (lf 3522875)) (node (node (lf 999903581552459918) (lf 7895981168451274506268) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111478853765) (lf 1130511267736879112) (lf 117111478853765) (lf 117111478853765)) (lf 16443547845) (lf 3383707))) (node (node (node (lf 10134560903) (lf 1134993975838007326) (lf 10134560903) (lf 10134560903)) (node (lf 11745452175) (lf 8265105202209998159902) (lf 11745452175) (lf 11745452175)) (node (lf 130305886822541) (lf 90169080578056) (lf 130305886822541) (lf 130305886822541)) (lf 1135041812513980628)) (node (node (lf 1225023080049508360) (lf 954873085252239432) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 3825655861) (lf 8265006131814288850990) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164759) (lf 91269531746326) (lf 135804116164759) (lf 135804116164759)) (lf 3383707)) (node (node (lf 7895918115861830975622) (lf 7527055291976643887128) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 9298059838636526469184) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 134156257230956) (lf 16980353181) (lf 16980353181)) (lf 3375437)) (node (node (lf 12148121765) (lf 7822239228152575868956) (lf 12148121765) (lf 12148121765)) (node (lf 8486466154191170060422) (lf 10403102742) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911047) (lf 900803493190197272)))) (node (node (node (node (lf 1138821) (lf 819744752848519196) (lf 1138821) (lf 1138821)) (node (lf 15637733513) (lf 117658213859356) (lf 15637733513) (lf 15637733513)) (node (lf 7047028745) (lf 16846274670) (lf 7047028745) (lf 7047028745)) (lf 13429720636300764741676)) (node (node (lf 900803497552822404) (lf 11677491246) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64324987412501) (lf 7822239236948668891180) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 78074720927756) (lf 5436448841) (lf 5436448841)) (lf 974965)) (node (node (lf 99516071190675) (lf 1135019264605519939) (lf 99516071190675) (lf 99516071190675)) (node (lf 499755) (lf 100067638165556) (lf 499755) (lf 499755)) (node (lf 696393) (lf 17181212708) (lf 696393) (lf 696393)) (lf 3440927)) (node (node (lf 101165338624136) (lf 105563317338136) (lf 101165338624136) (lf 101165338624136)) (node (lf 1441187619047702584) (lf 9298113886230101524552) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 9076843020541638803512) (lf 1990885) (lf 1990885)) (lf 3473761))) (node (node (node (lf 2483101701) (lf 10940022812) (lf 2483101701) (lf 2483101701)) (node (lf 11745452171) (lf 6715425577628246376478) (lf 11745452171) (lf 11745452171)) (node (lf 630859) (lf 1130537657895387172) (lf 630859) (lf 630859)) (lf 16040935654)) (node (node (lf 95118293049483) (lf 12080144436) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936804533563976614036) (lf 7896125292435443646508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 7674674273965792755724) (lf 1744981) (lf 1744981)) (lf 14020088509751603462204)) (node (node (lf 7822122132367603810436) (lf 15033172003) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056383) (lf 9298077846437966217268) (lf 2056383) (lf 2056383)) (node (lf 2056415) (lf 135252279214136) (lf 2056415) (lf 2056415)) (lf 3359023)) (node (node (lf 990895282651873428) (lf 138548666662936) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 680003) (lf 123159530176596) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 9002947965552190685254) (lf 7852630117) (lf 7852630117)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 900827138461597726) (lf 13221666949) (lf 13221666949)) (node (lf 12684992653) (lf 7822320294045380313118) (lf 12684992653) (lf 12684992653)) (node (lf 100344827939109294114897932) (lf 1044949473161969744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8389566565)) (node (node (lf 96217938911367) (lf 954868679756505152) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669463) (lf 7822230230848925761582) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364884) (lf 82473304375316) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141304157438144)) (node (node (lf 118208171548823) (lf 7526983234382605828120) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107757) (lf 7896125297933001785398) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 17181491270) (lf 8389369933) (lf 8389369933)) (lf 3473729)) (node (node (lf 352291) (lf 7084333436405832597532) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 1044920334828765192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7047274567) (lf 3506559))) (node (node (node (lf 13355835527) (lf 864785697394393132) (lf 13355835527) (lf 13355835527)) (node (lf 12953444525) (lf 138549069316126) (lf 12953444525) (lf 12953444525)) (node (lf 8707854107422429315212) (lf 114358336749576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298262528114529304756)) (node (node (lf 1543675923) (lf 13422362659) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542169) (lf 8265042160611307880494) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553951430) (lf 130851950936086) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3326217)) (node (node (lf 13745439023113) (lf 95667712540696) (lf 13745439023113) (lf 13745439023113)) (node (lf 532543) (lf 9298077853035035983936) (lf 532543) (lf 532543)) (node (lf 123160269340830) (lf 135255903092846) (lf 123160269340830) (lf 123160269340830)) (lf 3539277)) (node (node (lf 1368103) (lf 7527136358968959959068) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 16845668388) (lf 4899528773) (lf 4899528773)) (lf 1621353597059760200) (lf 954846689523949592)))) (node (node (node (node (lf 1138823) (lf 900805692213452828) (lf 1138823) (lf 1138823)) (node (lf 15637717129) (lf 6641602572536254922782) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035271) (lf 16509747227) (lf 128107132035271) (lf 128107132035271)) (lf 139104127590573)) (node (node (lf 13624254603) (lf 864790095440904244) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 7379562415175108132908) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027423944) (lf 90169349013516) (lf 14027423944) (lf 14027423944)) (lf 974905)) (node (node (lf 117110136283283) (lf 1008922877850550356) (lf 117110136283283) (lf 117110136283283)) (node (lf 516123) (lf 105565196386356) (lf 516123) (lf 516123)) (node (lf 6510157849) (lf 127554489745446) (lf 6510157849) (lf 6510157849)) (lf 3178789)) (node (node (lf 1302683) (lf 9298059816646293913624) (lf 1302683) (lf 1302683)) (node (lf 175926223011896) (lf 138551887888456) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990887) (lf 9076897063737167347768) (lf 1990887) (lf 1990887)) (lf 3162467))) (node (node (node (lf 4630618117) (lf 1134992876326379548) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 7822230222052832739358) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 1130538757541249062) (lf 15772246155) (lf 15772246155)) (lf 16040902830)) (node (node (lf 112711552966797) (lf 900819991971561526) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 7896161321232462676012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433429) (lf 91268994875406) (lf 7852433429) (lf 7852433429)) (lf 139104664527037)) (node (node (lf 7822230220957885309060) (lf 16912769148) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056363) (lf 8265105214304626065460) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 127556503011396) (lf 1728667) (lf 1728667)) (lf 3391797)) (node (node (lf 1288046537603203086) (lf 7526983236581629083676) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1728707) (lf 9298167937122211463254) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 9076843033735778336848) (lf 7852564517) (lf 7852564517)) (lf 3375485))) (node (node (node (lf 1543577607) (lf 954849988058832926) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 7822338308443889827870) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1130538762373087342) (lf 112713566560397) (lf 112713566560397)) (lf 68727329300533)) (node (node (lf 95668115988618) (lf 12886237248) (lf 95668115988618) (lf 95668115988618)) (node (lf 7010591510958326464662) (lf 7822239238048180518958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 107762072190996) (lf 1761367) (lf 1761367)) (lf 3187075)) (node (node (lf 100615985488019) (lf 86871619387416) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559197) (lf 8265105215404137693238) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 134154378182736) (lf 15101305037) (lf 15101305037)) (lf 3178821)) (node (node (lf 1466531) (lf 9297942725255005323292) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 10403020812) (lf 1630279) (lf 1630279)) (lf 7986798663) (lf 711652308504789016))) (node (node (node (lf 1122313) (lf 963864889196724268) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 7822203208151649861676) (lf 1466419) (lf 1466419)) (node (lf 7449747471) (lf 134149546344456) (lf 7449747471) (lf 7449747471)) (lf 974951)) (node (node (lf 12013723795) (lf 1135017068199903304) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 112161863598126) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553853078) (lf 7674737329858134196246) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3522833)) (node (node (lf 31337759285257) (lf 7379508360984463310872) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228243487) (lf 9298113881832055013440) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490641) (lf 17181884534) (lf 141302345490641) (lf 141302345490641)) (lf 3539279)) (node (node (lf 10847144912192639614982) (lf 9298023790048298139676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047028807) (lf 16845832248) (lf 7047028807) (lf 7047028807)) (lf 7449976939) (lf 10200834072)))) (node (node (node (node (lf 1204363) (lf 918841536836894748) (lf 1204363) (lf 1204363)) (node (lf 15637880969) (lf 7822194193255813709854) (lf 15637880969) (lf 15637880969)) (node (lf 114912455598217) (lf 2097307) (lf 114912455598217) (lf 114912455598217)) (lf 1067481769849749676)) (node (node (lf 7453250302387237781643) (lf 918841538447507508) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 105564659515436) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 108861046964236) (lf 1728595) (lf 1728595)) (lf 860217)) (node (node (lf 99516071190661) (lf 1135023665269669972) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564861) (lf 7896107282434980642868) (lf 1564861) (lf 1564861)) (node (lf 761883) (lf 17181229094) (lf 761883) (lf 761883)) (lf 3326245)) (node (node (lf 10478020865789331144716) (lf 112160387203096) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559225) (lf 9298113888429124780108) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 9002902928456405270596) (lf 1925315) (lf 1925315)) (lf 3178857))) (node (node (node (lf 9463472261) (lf 783715955963707422) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 8264961087021922041886) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 1130538758749208632) (lf 44535388872717) (lf 44535388872717)) (lf 16443662547)) (node (node (lf 918828892453707914) (lf 963870386754863158) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 34638441930791) (lf 117659287601196) (lf 34638441930791) (lf 34638441930791)) (node (lf 117112149942421) (lf 114358739402766) (lf 117112149942421) (lf 117112149942421)) (lf 9335178535360133824700)) (node (node (lf 47832447049751) (lf 7379400274593406222360) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 138550545711156) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 135253084520516) (lf 1810525) (lf 1810525)) (lf 3424567)) (node (node (lf 122606218043535) (lf 86871887822876) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926681115943859833552900) (lf 10402988040) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638241477) (lf 3473789))) (node (node (node (lf 2617368583) (lf 10940039198) (lf 2617368583) (lf 2617368583)) (node (lf 11142112669538808283150) (lf 9298077834343338311710) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912724033677) (lf 78074452492296) (lf 114912724033677) (lf 114912724033677)) (lf 139104664461525)) (node (node (lf 5435940877) (lf 1135012667535679552) (lf 5435940877) (lf 5435940877)) (node (lf 9076653869361651826838) (lf 7379562416274619760686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 17181081620) (lf 65426781003799) (lf 65426781003799)) (lf 3350935)) (node (node (lf 118208171532423) (lf 7895981166252251250712) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 138550679928886) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 130857453863016) (lf 16980353237) (lf 16980353237)) (lf 3162439)) (node (node (lf 10773348927599370608674) (lf 8264952078723155656732) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 118210990497927) (lf 16845488142) (lf 118210990497927) (lf 118210990497927)) (lf 16577798375) (lf 810737553325326360))) (node (node (node (lf 9740205143286557491204) (lf 1135001675037114412) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148170899) (lf 7084360466799689891884) (lf 12148170899) (lf 12148170899)) (node (lf 1504262754050588686) (lf 7674674271766769500168) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 7986667575)) (node (node (lf 29139004497941) (lf 954875276826345539) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719513) (lf 8265105211006091182126) (lf 106115288719513) (lf 106115288719513)) (node (lf 5839167513) (lf 107763145932836) (lf 5839167513) (lf 5839167513)) (lf 3375389)) (node (node (lf 84122774184073) (lf 9297969744653746339864) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 9298167925027583557696) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 7305793459875714990136) (lf 140752589668572) (lf 140752589668572)) (lf 3391835)) (node (node (lf 100617059360903) (lf 7896125283639350624284) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 13288128539) (lf 57729796874309) (lf 57729796874309)) (lf 16040943819) (lf 1134996726496591896))))) (node (node (node (node (node (lf 548883) (lf 774708756574732316) (lf 548883) (lf 548883)) (node (lf 1368201) (lf 116558702215196) (lf 1368201) (lf 1368201)) (node (lf 7047094345) (lf 16846225512) (lf 7047094345) (lf 7047094345)) (lf 59930564993069)) (node (node (lf 110511187370117) (lf 918829992434565166) (lf 110511187370117) (lf 110511187370117)) (node (lf 1482805) (lf 8264952087519248678956) (lf 1482805) (lf 1482805)) (node (lf 663629) (lf 7674737322161552801800) (lf 663629) (lf 663629)) (lf 135805928128694)) (node (node (lf 83417800140907063963435012) (lf 13691543628) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526425) (lf 7084369478396991160372) (lf 12953526425) (lf 12953526425)) (node (lf 6510256201) (lf 130852890460196) (lf 6510256201) (lf 6510256201)) (lf 3522845)) (node (node (lf 101165338640532) (lf 7527136356769936703512) (lf 101165338640532) (lf 101165338640532)) (node (lf 864796144030826654) (lf 9298077857433082495048) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 106994141370981130044981282) (lf 9076734934150581715000) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 963856087936163868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 7895990176750040891422) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747592) (lf 891802896575283236) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 909419)) (node (node (lf 5167620109) (lf 1008913530995081268) (lf 5167620109) (lf 5167620109)) (node (lf 134702591025301) (lf 109962706092076) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 134149814779916) (lf 16309215443) (lf 16309215443)) (lf 1711436585663037500)) (node (node (lf 117110136348821) (lf 1135024764781297750) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 7896125296833490157620) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 129754720993336) (lf 2056413) (lf 2056413)) (lf 3326251)) (node (node (lf 121506572181645) (lf 117657945423896) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 138552156323916) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 9076843027138708570180) (lf 7315726437) (lf 7315726437)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 864780749256523806) (lf 11074117765) (lf 11074117765)) (node (lf 11611234445) (lf 8265006123018195828766) (lf 11611234445) (lf 11611234445)) (node (lf 100344237589254090412032012) (lf 1044943975603830854) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2007157)) (node (node (lf 385039) (lf 1135007169977540662) (lf 385039) (lf 385039)) (node (lf 93696104730989123407855654) (lf 7084360467899201519662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 135249460641806) (lf 134704470204565) (lf 134704470204565)) (lf 141304224555201)) (node (node (lf 118207768879251) (lf 6641539518842936737816) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074909) (lf 7896107283534492270646) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 130855172161606) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 8191210140077751713934) (lf 8264916049926136627228) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 891797947497889800) (lf 125908377247941) (lf 125908377247941)) (lf 16443547813) (lf 3408255))) (node (node (node (lf 13355786375) (lf 783720904101576748) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 117658348077086) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898132676) (lf 101164197019656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135041812513980596)) (node (node (lf 149538950201356) (lf 963880277192015939) (lf 149538950201356) (lf 149538950201356)) (node (lf 35737953558553) (lf 105564793733166) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804653068487) (lf 101165136543766) (lf 135804653068487) (lf 135804653068487)) (lf 3178761)) (node (node (lf 7896026202252887867526) (lf 7822203197156533583896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362592311) (lf 7822338327135587500096) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 135255768875116) (lf 15101321431) (lf 15101321431)) (lf 3391821)) (node (node (lf 12148056197) (lf 7896026204447548293148) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575395639430) (lf 16845553686) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577781959) (lf 918823944382414872)))) (node (node (node (node (lf 1204357) (lf 864780749122306076) (lf 1204357) (lf 1204357)) (node (lf 1515685) (lf 123155772080156) (lf 1515685) (lf 1515685)) (node (lf 114912455614661) (lf 16375513115) (lf 114912455614661) (lf 114912455614661)) (lf 139104127639757)) (node (node (lf 1006739467) (lf 13087653934) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286629) (lf 7896026213243641315372) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510223437) (lf 6789041407241773760524) (lf 6510223437) (lf 6510223437)) (lf 7986913337)) (node (node (lf 117108257235091) (lf 963886874261880899) (lf 117108257235091) (lf 117108257235091)) (node (lf 499739) (lf 7527136372163099492404) (lf 499739) (lf 499739)) (node (lf 5704851481) (lf 101166210285606) (lf 5704851481) (lf 5704851481)) (lf 3473695)) (node (node (lf 237595) (lf 7822320290746845429784) (lf 237595) (lf 237595)) (node (lf 1441187619047702584) (lf 117661166649416) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 1153049060304551992) (lf 1876163) (lf 1876163)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 7084360459103108497438) (lf 15772016811) (lf 15772016811)) (node (lf 876619) (lf 1130538757407031332) (lf 876619) (lf 876619)) (lf 131407344877742)) (node (node (lf 112710479093899) (lf 1135006073083625524) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424759972) (lf 8265060173910305767468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933397) (lf 8707691942095406694412) (lf 5704933397) (lf 5704933397)) (lf 141304224719085)) (node (node (lf 7822230220957885309074) (lf 15033720928) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466539) (lf 7896161325630509187124) (lf 1466539) (lf 1466539)) (node (lf 1826971) (lf 17181376568) (lf 1826971) (lf 1826971)) (lf 3408175)) (node (node (lf 990895282651873420) (lf 6346391615862070296604) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1614019) (lf 9298167936022699835476) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 9076734941847163109446) (lf 7315693637) (lf 7315693637)) (lf 3449251))) (node (node (node (lf 13221798021) (lf 918823944785068062) (lf 13221798021) (lf 13221798021)) (node (lf 15906218125) (lf 7896107270340352737310) (lf 15906218125) (lf 15906218125)) (node (lf 114912724082885) (lf 1130537662458789992) (lf 114912724082885) (lf 114912724082885)) (lf 8389566549)) (node (node (lf 783713206178758790) (lf 963875879145463872) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 100617327796375) (lf 8264952088618760306734) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098995421161226388) (lf 90169885884436) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141304157438144)) (node (node (lf 100615582834823) (lf 7822131139562495524888) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389107741) (lf 8265060179407863906358) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 127557308317776) (lf 6241755165) (lf 6241755165)) (lf 3506497)) (node (node (lf 1351843) (lf 7822203199355556839452) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 1130531058946473992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047274535) (lf 3539327))) (node (node (node (lf 11208417415) (lf 900814488306475052) (lf 11208417415) (lf 11208417415)) (node (lf 1581231) (lf 6641611587432091074604) (lf 1581231) (lf 1581231)) (node (lf 7449747531) (lf 127552476479496) (lf 7449747531) (lf 7449747531)) (lf 1135041811574325428)) (node (node (lf 10134659219) (lf 13423108168) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 109962840309806) (lf 4362543157) (lf 4362543157)) (node (lf 999917328870719638) (lf 134150485868566) (lf 999917328870719638) (lf 999917328870719638)) (lf 3408145)) (node (node (lf 1677910037) (lf 9297942723055982067736) (lf 1677910037) (lf 1677910037)) (node (lf 4228309039) (lf 7896161332227578953792) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 17181818990) (lf 1843297) (lf 1843297)) (lf 3359055)) (node (node (lf 10846928735012479320070) (lf 7822284264148849655836) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 11141341222) (lf 57729259987013) (lf 57729259987013)) (lf 15638257865) (lf 963853888912646168)))) (node (node (node (node (lf 1204359) (lf 900827138327379996) (lf 1204359) (lf 1204359)) (node (lf 1515657) (lf 7084324430306089467934) (lf 1515657) (lf 1515657)) (node (lf 114912455614601) (lf 16510050422) (lf 114912455614601) (lf 114912455614601)) (lf 139104127393965)) (node (node (lf 11476787339) (lf 900818892459933748) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 7527136367765052981292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15034097868) (lf 91268860657676) (lf 15034097868) (lf 15034097868)) (lf 958569)) (node (node (lf 86321931657349) (lf 14228414548) (lf 86321931657349) (lf 86321931657349)) (node (lf 417835) (lf 9298023803242437673012) (lf 417835) (lf 417835)) (node (lf 794649) (lf 129753513033766) (lf 794649) (lf 794649)) (lf 3195173)) (node (node (lf 1269907) (lf 7822338305145354944536) (lf 1269907) (lf 1269907)) (node (lf 12953575609) (lf 7896161338824648720460) (lf 12953575609) (lf 12953575609)) (node (lf 1892547) (lf 1153055657374416952) (lf 1892547) (lf 1892547)) (lf 3195235))) (node (node (node (lf 2483200005) (lf 1135014318951071772) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 8264952079822667284510) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053954476615417994) (lf 1130531062167699512) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7986913395)) (node (node (lf 774704907278172292) (lf 900819985864613942) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424645268) (lf 8265096202707324796972) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 101164599672846) (lf 64327135043605) (lf 64327135043605)) (lf 9445872513900345131228)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 117659824472116) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 129755526299716) (lf 2056395) (lf 2056395)) (lf 3424565)) (node (node (lf 1288063580369010710) (lf 7822131141761518780444) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1613893) (lf 138552827412566) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 9076897090125446414440) (lf 6778560549) (lf 6778560549)) (lf 3391869))) (node (node (node (lf 2617319431) (lf 954870333990141982) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 7896125284738862252062) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 1130538762775740532) (lf 130305886871693) (lf 130305886871693)) (lf 68727329169461)) (node (node (lf 95668115988614) (lf 12885450816) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076653869361651925158) (lf 7896026214343152943150) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986667591) (lf 127553281785876) (lf 7986667591) (lf 7986667591)) (lf 3195139)) (node (node (lf 118208171532435) (lf 6420241640352802766872) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980123837) (lf 117659958689846) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 135253889826896) (lf 16980386013) (lf 16980386013)) (lf 3195205)) (node (node (lf 1351717) (lf 7084360458003596869660) (lf 1351717) (lf 1351717)) (node (lf 5839069255) (lf 16845471756) (lf 5839069255) (lf 5839069255)) (lf 7986798631) (lf 774708756306296856))) (node (node (node (lf 1677795335) (lf 11544059948) (lf 1677795335) (lf 1677795335)) (node (lf 3691421747) (lf 8264925065921484406828) (lf 3691421747) (lf 3691421747)) (node (lf 7449665551) (lf 135249057988616) (lf 7449665551) (lf 7449665551)) (lf 974935)) (node (node (lf 14161207443) (lf 1135017065582231619) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 9298077843139431333934) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 9076734915458884042774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195157)) (node (node (lf 1677893641) (lf 7822230218754297856024) (lf 1677893641) (lf 1677893641)) (node (lf 516143) (lf 8265105220901695832128) (lf 516143) (lf 516143)) (node (lf 141302345474257) (lf 1153022670682914852) (lf 141302345474257) (lf 141302345474257)) (lf 3375445)) (node (node (lf 12282355879) (lf 7822320292945868685340) (lf 12282355879) (lf 12282355879)) (node (lf 4899528713) (lf 13153894427) (lf 4899528713) (lf 4899528713)) (lf 16040960235) (lf 10939990040)))) (node (node (node (node (lf 1335435) (lf 954852741669879836) (lf 1335435) (lf 1335435)) (node (lf 1044936279761125512) (lf 7895981169550786134046) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595131529) (lf 2097403) (lf 128106595131529) (lf 128106595131529)) (lf 1135037413930401964)) (node (node (lf 1155085) (lf 954862087988478004) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 9298023798844391161900) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839167571) (lf 114358605185036) (lf 5839167571) (lf 5839167571)) (lf 2072827)) (node (node (lf 117108257235077) (lf 1008923970718318627) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548467) (lf 8265042163909842763828) (lf 1548467) (lf 1548467)) (node (lf 1558296054108602394) (lf 107764488110136) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3162407)) (node (node (lf 10478164980977407000588) (lf 7896161310237346398232) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197728441) (lf 8265105227498765598796) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 9076689904751377694788) (lf 1925283) (lf 1925283)) (lf 3211625))) (node (node (node (lf 10000343173) (lf 810737553727979550) (lf 10000343173) (lf 10000343173)) (node (lf 11068316684945203691532) (lf 100066161770526) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59929625501773) (lf 891820488761327684) (lf 59929625501773) (lf 59929625501773)) (lf 16443662515)) (node (node (lf 918828892453707908) (lf 12215148598) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339772698647) (lf 123156845821996) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319253) (lf 127552879132686) (lf 134704470319253) (lf 134704470319253)) (lf 210014640652350)) (node (node (lf 84023517438318590189256710) (lf 7822122132363240767512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362575917) (lf 7822284278442500816950) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 17181474884) (lf 6510321749) (lf 6510321749)) (lf 3359035)) (node (node (lf 855771350710796430) (lf 6420241642551826022428) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117111747322053) (lf 16845438984) (lf 117111747322053) (lf 117111747322053)) (lf 16443613413) (lf 3506557))) (node (node (node (lf 2617434119) (lf 10603749406) (lf 2617434119) (lf 2617434119)) (node (lf 11142328850567594852366) (lf 7896161313535881281566) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323533) (lf 6789041405042750504968) (lf 130306155323533) (lf 130306155323533)) (lf 139104664461493)) (node (node (lf 5435940873) (lf 918844280247222339) (lf 5435940873) (lf 5435940873)) (node (lf 9076653868811560468630) (lf 7527136368864564609070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419007622332438) (lf 1153022669609173012) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3482023)) (node (node (lf 118209782210711) (lf 8264916047727113371672) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 7527172407557188288576) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 134155988795496) (lf 14832803997) (lf 14832803997)) (lf 3211591)) (node (node (lf 10773348923200854310916) (lf 98966515908636) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035945575462789314) (lf 1130493675953225742) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15638257863) (lf 819744752580083736))) (node (node (node (lf 10268778631) (lf 810743601377476654) (lf 10268778631) (lf 10268778631)) (node (lf 16308936883) (lf 7379508371979579588652) (lf 16308936883) (lf 16308936883)) (node (lf 1504262754050555918) (lf 1153022668803866632) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 135805995245751)) (node (node (lf 46731190542357) (lf 954875284275494988) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 117659421818926) (lf 12416639129) (lf 12416639129)) (node (lf 794711) (lf 108862657576996) (lf 794711) (lf 794711)) (lf 3391773)) (node (node (lf 101715094462613) (lf 7084369463003828371480) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575583) (lf 138551351017536) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 7674728341350577111096) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440987)) (node (node (lf 127005875364007) (lf 112160655638556) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 13288824902) (lf 44535120437257) (lf 44535120437257)) (lf 15772246187) (lf 1134990677303123992))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 783715955829489692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1908903) (lf 9298113862040845713436) (lf 1908903) (lf 1908903)) (node (lf 5436416009) (lf 15838961772) (lf 5436416009) (lf 5436416009)) (lf 68726792429613)) (node (node (lf 13490004101) (lf 954858784151855150) (lf 13490004101) (lf 13490004101)) (node (lf 31339638579237) (lf 98967589650476) (lf 31339638579237) (lf 31339638579237)) (node (lf 663625) (lf 8560181037701221892104) (lf 663625) (lf 663625)) (lf 135805122822326)) (node (node (lf 83418980840614172431630340) (lf 13690830915) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 864792845495992472) (lf 7822239241346715402292) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 794709) (lf 134151425392676) (lf 794709) (lf 794709)) (lf 3359007)) (node (node (lf 828746454143238280) (lf 7822284261949826400280) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 8265096218100487585864) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1153035866164822072) (lf 1892581) (lf 1892581)) (lf 3375457))) (node (node (node (lf 872488965) (lf 963877533110681628) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 8264925058224903012382) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249731208) (lf 1130512369127571492) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 909415)) (node (node (lf 5167751181) (lf 12080021539) (lf 5167751181) (lf 5167751181)) (node (lf 134702859460757) (lf 9298059827641410191404) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 135249326424076) (lf 14430134419) (lf 14430134419)) (lf 1711436585662906428)) (node (node (lf 117110136283269) (lf 1135024762163740739) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564843) (lf 8265060178308352278580) (lf 1564843) (lf 1564843)) (node (lf 1827027) (lf 130854232637496) (lf 1827027) (lf 1827027)) (lf 3391789)) (node (node (lf 846763051944411276) (lf 123155503644696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 581699) (lf 8265105231896812109908) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1153049061109858372) (lf 7047258181) (lf 7047258181)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 864777994370547742) (lf 13221601413) (lf 13221601413)) (node (lf 15906218155) (lf 105563719991326) (lf 15906218155) (lf 15906218155)) (node (lf 100344827885064449117683724) (lf 1130531063107223622) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8389566579)) (node (node (lf 3154370575) (lf 918839888039215168) (lf 3154370575) (lf 3154370575)) (node (lf 93696104730989123407855638) (lf 7379508373079091216430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364932) (lf 17181032462) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17249042656)) (node (node (lf 87421443301511) (lf 7084261376612771282968) (lf 87421443301511) (lf 87421443301511)) (node (lf 8389107765) (lf 109963377180726) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 134153707094086) (lf 8389369941) (lf 8389369941)) (lf 3375425)) (node (node (lf 303139) (lf 94568469331996) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 1130512367248523272) (lf 117111747289221) (lf 117111747289221)) (lf 15369543845) (lf 3441023))) (node (node (node (lf 10134610055) (lf 810742501865848876) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 123155906297886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 107761266884616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135041812513849524)) (node (node (lf 149538950201352) (lf 963880284506996808) (lf 149538950201352) (lf 149538950201352)) (node (lf 4362543159) (lf 9298023799943902789678) (lf 4362543159) (lf 4362543159)) (node (lf 122609976533143) (lf 108861718052886) (lf 122609976533143) (lf 122609976533143)) (lf 3211529)) (node (node (lf 7896026205551422750854) (lf 7895990173451506008088) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592303) (lf 8265060184905422045248) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 17181802604) (lf 15101321375) (lf 15101321375)) (lf 3457357)) (node (node (lf 99517413499013) (lf 8264961085922410414108) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 11006148635) (lf 1646665) (lf 1646665)) (lf 16577781927) (lf 918817891968114712)))) (node (node (node (node (lf 1335429) (lf 864776894858919964) (lf 1335429) (lf 1335429)) (node (lf 1351817) (lf 9298167905236374257692) (lf 1351817) (lf 1351817)) (node (lf 128106595147973) (lf 16375832692) (lf 128106595147973) (lf 128106595147973)) (lf 139104127639725)) (node (node (lf 9597722763) (lf 1135002774548742190) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 8264961094718503436332) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 81373255860236) (lf 123709085556937) (lf 123709085556937)) (lf 974953)) (node (node (lf 99516339626131) (lf 963886881576763476) (lf 99516339626131) (lf 99516339626131)) (node (lf 516147) (lf 7822284277342989189172) (lf 516147) (lf 516147)) (node (lf 696345) (lf 108862791794726) (lf 696345) (lf 696345)) (lf 3490079)) (node (node (lf 253979) (lf 7896107267041817853976) (lf 253979) (lf 253979)) (node (lf 175926223028284) (lf 9298122893429356281928) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876131) (lf 9003074058645175894072) (lf 1876131) (lf 1876131)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 13087506460) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 7379508364282998194206) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 1130512369261789222) (lf 15772262603) (lf 15772262603)) (lf 131407344877742)) (node (node (lf 95118293049477) (lf 1135006070465912884) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759956) (lf 112161729380396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852433477) (lf 82472901722126) (lf 7852433477) (lf 7852433477)) (lf 141304224719069)) (node (node (lf 7822230218758660702340) (lf 15033172035) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466523) (lf 116560312827956) (lf 1466523) (lf 1466523)) (node (lf 1728715) (lf 108864805060676) (lf 1728715) (lf 1728715)) (lf 3457327)) (node (node (lf 8117414155484147122316) (lf 6641539521041959993372) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 138552693194836) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 9076843028238220197958) (lf 7315693605) (lf 7315693605)) (lf 3187075))) (node (node (node (lf 1105927) (lf 918821190502998046) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 109961766567966) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1130538761970434152) (lf 114912724082829) (lf 114912724082829)) (lf 8389566517)) (node (node (lf 86871016292486) (lf 1008911880586788928) (lf 86871016292486) (lf 86871016292486)) (node (lf 135801968418967) (lf 98967723868206) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002017000365523092) (lf 91269397528596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17248813248)) (node (node (lf 118207768879239) (lf 7895918115857467949080) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559221) (lf 112162400469046) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 129756331606096) (lf 8389369885) (lf 8389369885)) (lf 3522881)) (node (node (lf 1368227) (lf 8264925057125391384604) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 1130537656016338952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7986864231) (lf 734172511369134104))) (node (node (node (lf 13355901063) (lf 954857689941966892) (lf 13355901063) (lf 13355901063)) (node (lf 1581229) (lf 7084333445201925619756) (lf 1581229) (lf 1581229)) (node (lf 7449747527) (lf 129751499767816) (lf 7449747527) (lf 7449747527)) (lf 2023543)) (node (node (lf 12013707411) (lf 13422362691) (lf 12013707411) (lf 12013707411)) (node (lf 3825639449) (lf 7822338317239982850094) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553951382) (lf 135249997512726) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3457297)) (node (node (lf 1677910025) (lf 6715425574329711493144) (lf 1677910025) (lf 1677910025)) (node (lf 4228309023) (lf 8265096213702441074752) (lf 4228309023) (lf 4228309023)) (node (lf 6510321745) (lf 135256305746036) (lf 6510321745) (lf 6510321745)) (lf 3408207)) (node (node (lf 10847144912193109418018) (lf 8265006121918684200988) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5436416071) (lf 16845684774) (lf 5436416071) (lf 5436416071)) (lf 15638241481) (lf 963853888912908312)))) (node (node (node (node (lf 1335431) (lf 918823944650850332) (lf 1335431) (lf 1335431)) (node (lf 1908921) (lf 7379472335485979164702) (lf 1908921) (lf 1908921)) (node (lf 128106595147913) (lf 16846340214) (lf 128106595147913) (lf 128106595147913)) (lf 1135037413930598604)) (node (node (lf 13624270987) (lf 900818886352986164) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 7822284272944942678060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15034097864) (lf 101164465455116) (lf 15034097864) (lf 15034097864)) (lf 7852597305)) (node (node (lf 99516339658901) (lf 14227767363) (lf 99516339658901) (lf 99516339658901)) (node (lf 417819) (lf 7527172400960118521908) (lf 417819) (lf 417819)) (node (lf 598041) (lf 134151559610406) (lf 598041) (lf 598041)) (lf 3260709)) (node (node (lf 1269899) (lf 7896125281440327368728) (lf 1269899) (lf 1269899)) (node (lf 141300197744825) (lf 8265096220299510841420) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 7674737355146901635140) (lf 1892515) (lf 1892515)) (lf 3228003))) (node (node (node (lf 4630683653) (lf 774708756708950046) (lf 4630683653) (lf 4630683653)) (node (lf 33538124849165) (lf 98966650126366) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 1130534360702631992) (lf 1679437) (lf 1679437)) (lf 13651122103080490516530)) (node (node (lf 918820095354028164) (lf 954863187500105782) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1499191) (lf 116559775957036) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 107761669537806) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9445872513900345000124)) (node (node (lf 30238650343447) (lf 16913031292) (lf 30238650343447) (lf 30238650343447)) (node (lf 9224227824150015983770) (lf 123157382692916) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 130855037943876) (lf 1663131) (lf 1663131)) (lf 3359031)) (node (node (lf 1288063580369010702) (lf 7895918118056491204636) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 97926681079912863791333380) (lf 138553498501216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1153056760912593012) (lf 15906709733) (lf 15906709733)) (lf 3416479))) (node (node (node (lf 4764803079) (lf 963857187447791646) (lf 4764803079) (lf 4764803079)) (node (lf 34637770711055) (lf 8265060166213724373022) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301381) (lf 76974940848136) (lf 121510062301381) (lf 121510062301381)) (lf 139104664576213)) (node (node (lf 783713206178758790) (lf 13087801408) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925142) (lf 8264961095818015064110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839052823) (lf 134150351650836) (lf 5839052823) (lf 5839052823)) (lf 3219847)) (node (node (lf 118209782145171) (lf 7379472332187444281368) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 123157516910646) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 17181573200) (lf 15101304989) (lf 15101304989)) (lf 3293509)) (node (node (lf 29140078338053) (lf 7379508363183486566428) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821732469624815622) (lf 1130533258238197772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 6912794663) (lf 878296495538143256))) (node (node (node (lf 1677795333) (lf 11543273516) (lf 1677795333) (lf 1677795333)) (node (lf 7717953587) (lf 95669054717996) (lf 7717953587) (lf 7717953587)) (node (lf 1504262754050588742) (lf 17180983304) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 974903)) (node (node (lf 7748434236364146507923) (lf 1135017070347386952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 116559910174766) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510272597) (lf 91270471270436) (lf 6510272597) (lf 6510272597)) (lf 3277077)) (node (node (lf 3825410069) (lf 7896017195049270280216) (lf 3825410069) (lf 3825410069)) (node (lf 516127) (lf 117660629778496) (lf 516127) (lf 516127)) (node (lf 1153045214564942032) (lf 1153022670817132582) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424599)) (node (node (lf 11745419399) (lf 109961632350236) (lf 11745419399) (lf 11745419399)) (node (lf 57729259986953) (lf 13154607172) (lf 57729259986953) (lf 57729259986953)) (lf 15906726091) (lf 10201096216)))) (node (node (node (node (lf 1597579) (lf 954848888547205148) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 8264916051025648255006) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 1130494776941264932) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9298226494919463764140)) (node (node (lf 1946263563) (lf 954862082686738484) (lf 1946263563) (lf 1946263563)) (node (lf 134702322573461) (lf 7822320301741961707564) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 127552744914956) (lf 14430150867) (lf 14430150867)) (lf 2056435)) (node (node (lf 117110136316053) (lf 14362632278) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548459) (lf 109963242962996) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 108863999754296) (lf 1827037) (lf 1827037)) (lf 3211559)) (node (node (lf 10478164998020038606868) (lf 116558433779736) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17248559293) (lf 117661435084876) (lf 17248559293) (lf 17248559293)) (node (lf 1990851) (lf 1153030369411907652) (lf 1990851) (lf 1990851)) (lf 3309929))) (node (node (node (lf 11074084997) (lf 810734798842003486) (lf 11074084997) (lf 11074084997)) (node (lf 11068532857727317475340) (lf 7527136360068471586846) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162573) (lf 1130512371275055172) (lf 59928820162573) (lf 59928820162573)) (lf 16577880275)) (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 9298167914032467279916) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 129751902421006) (lf 134705007206597) (lf 134705007206597)) (lf 25636552766)) (node (node (lf 84023517546404981246148614) (lf 7895909108658213191704) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575901) (lf 7896071254737473241142) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 114362497499206) (lf 6510321741) (lf 6510321741)) (lf 3391803)) (node (node (lf 999886538786652302) (lf 7084324429206577840156) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 112713432342661) (lf 1130494775062216712) (lf 112713432342661) (lf 112713432342661)) (lf 15906676933) (lf 3539325))) (node (node (node (lf 4765048839) (lf 13087522846) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 116558836432926) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306960629957) (lf 81372987424776) (lf 130306960629957) (lf 130306960629957)) (lf 139104664330421)) (node (node (lf 5435924489) (lf 918844288233209928) (lf 5435924489) (lf 5435924489)) (node (lf 1515577) (lf 7822284274044454305838) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1153055654958497812) (lf 135804116164807) (lf 135804116164807)) (lf 3514795)) (node (node (lf 118209782145159) (lf 94568200896536) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091053) (lf 8265042170506912530496) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 135255500439656) (lf 16980353229) (lf 16980353229)) (lf 3293511)) (node (node (lf 10773348927598900822020) (lf 9297969746852769595420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 963880284776317062) (lf 9932333076) (lf 963880284776317062) (lf 963880284776317062)) (lf 15638257831) (lf 819738699561877528))) (node (node (node (lf 110511187370119) (lf 819750800632234030) (lf 110511187370119) (lf 110511187370119)) (node (lf 12282388627) (lf 7527082324569524437036) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 7305793433487435923464) (lf 1712209) (lf 1712209)) (lf 135805189939383)) (node (node (lf 46732801155093) (lf 963882476215304259) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526453) (lf 123156980039726) (lf 12953526453) (lf 12953526453)) (node (lf 712777) (lf 114360215797796) (lf 712777) (lf 712777)) (lf 3440925)) (node (node (lf 101715094446217) (lf 8264961083723387158552) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819292335) (lf 7822338331533634011208) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668560) (lf 7674737348549831868472) (lf 140752589668560) (lf 140752589668560)) (lf 3473755)) (node (node (lf 8486322024707295297670) (lf 9298077833243826683932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028805) (lf 16845946950) (lf 7047028805) (lf 7047028805)) (lf 9224444023324234301610) (lf 734173611149213724))))) (node (node (node (node (node (lf 1106053) (lf 810737553593761820) (lf 1106053) (lf 1106053)) (node (lf 15637880999) (lf 8265105201110486532124) (lf 15637880999) (lf 15637880999)) (node (lf 57729796874249) (lf 16846258284) (lf 57729796874249) (lf 57729796874249)) (lf 68726792233005)) (node (node (lf 13490135177) (lf 11678277678) (lf 13490135177) (lf 13490135177)) (node (lf 29140480991253) (lf 9297969755648862617644) (lf 29140480991253) (lf 29140480991253)) (node (lf 794705) (lf 8560226073697495678984) (lf 794705) (lf 794705)) (lf 7986913385)) (node (node (lf 86321931657363) (lf 13691805772) (lf 86321931657363) (lf 86321931657363)) (node (lf 516157) (lf 8264961099116549947444) (lf 516157) (lf 516157)) (node (lf 6510256153) (lf 135250937036836) (lf 6510256153) (lf 6510256153)) (lf 3408159)) (node (node (lf 101165338640520) (lf 8265006119719660945432) (lf 101165338640520) (lf 101165338640520)) (node (lf 1441187619047702584) (lf 116561655005256) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 9003056044246666379320) (lf 1925349) (lf 1925349)) (lf 3408225))) (node (node (node (lf 1409359877) (lf 1008895937198424092) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 95668115193886) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 1130534359360454692) (lf 1663051) (lf 1663051)) (lf 909359)) (node (node (lf 42334217805837) (lf 12080930868) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322458773) (lf 7822338316140471222316) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 17181016076) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1711436585126035516)) (node (node (lf 6641530511650192507012) (lf 1135024766928781398) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564827) (lf 112162266251316) (lf 1564827) (lf 1564827)) (node (lf 1827019) (lf 134152767569976) (lf 1827019) (lf 1827019)) (lf 3457325)) (node (node (lf 990878240020267148) (lf 9298167903037351002136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 614467) (lf 117661971955796) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 8560226107782356140102) (lf 7047258149) (lf 7047258149)) (lf 3539315))) (node (node (node (lf 11074183301) (lf 900806791725080606) (lf 11074183301) (lf 11074183301)) (node (lf 11611185293) (lf 9298023791147809767454) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939109294114947084) (lf 1130537660177088582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727329415221)) (node (node (lf 96217938911371) (lf 918839882200670272) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107957911) (lf 7527082325669036064814) (lf 101717107957911) (lf 101717107957911)) (node (lf 990909030104334484) (lf 7674674275065304383502) (lf 990909030104334484) (lf 990909030104334484)) (lf 17249042624)) (node (node (lf 100615985504407) (lf 7379409281792660979736) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094009373) (lf 7822338321638029361206) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 135253218738246) (lf 6241820701) (lf 6241820701)) (lf 3408193)) (node (node (lf 319523) (lf 6715398554930970476572) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 936833943771676680) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9003074085041038983332) (lf 3473791))) (node (node (node (lf 11208351879) (lf 819749701120606252) (lf 11208351879) (lf 11208351879)) (node (lf 1433773) (lf 9298167906335885885470) (lf 1433773) (lf 1433773)) (node (lf 8707854109071898132620) (lf 108860778528776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1103514964915290292)) (node (node (lf 149538950184968) (lf 1008916280780783688) (lf 149538950184968) (lf 149538950184968)) (node (lf 3825655833) (lf 7896107279136445759534) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 127553416003606) (lf 135804116066455) (lf 135804116066455)) (lf 3293449)) (node (node (lf 1253401) (lf 8264925054926368129048) (lf 1253401) (lf 1253401)) (node (lf 4362592287) (lf 112163071557696) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 134156391448686) (lf 14967038111) (lf 14967038111)) (lf 3490125)) (node (node (lf 8412526040113556504708) (lf 100066027552796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 11007123492) (lf 44535120453701) (lf 44535120453701)) (lf 15503777959) (lf 954852741401444376)))) (node (node (node (node (lf 1597573) (lf 900809546141335580) (lf 1597573) (lf 1597573)) (node (lf 1908901) (lf 138548935098396) (lf 1908901) (lf 1908901)) (node (lf 110514274869385) (lf 16846323828) (lf 110514274869385) (lf 110514274869385)) (lf 139104127590605)) (node (node (lf 11476770955) (lf 819754099167117364) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 100067101294636) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329734856) (lf 8707529812508821061644) (lf 123159329734856) (lf 123159329734856)) (lf 7986815033)) (node (node (lf 117108525670547) (lf 1008922871206674499) (lf 117108525670547) (lf 117108525670547)) (node (lf 516139) (lf 8265006135112823734324) (lf 516139) (lf 516139)) (node (lf 794697) (lf 114360350015526) (lf 794697) (lf 794697)) (lf 3522847)) (node (node (lf 1286299) (lf 109961363914776) (lf 1286299) (lf 1286299)) (node (lf 175926223028280) (lf 9298167929425630068808) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925351) (lf 1153051259327840312) (lf 1925351) (lf 1925351)) (lf 3539297))) (node (node (node (lf 2483134469) (lf 1134996726765027356) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 7527082316872943042590) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 1130537658029604902) (lf 13758980235) (lf 13758980235)) (lf 16040935598)) (node (node (lf 112710479093893) (lf 864791194952532022) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002839869819446395028) (lf 9298077842039919706156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704818709) (lf 90169483231246) (lf 5704818709) (lf 5704818709)) (lf 141304224719037)) (node (node (lf 7822230220957683957892) (lf 15033983072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056371) (lf 9298113875234985246772) (lf 2056371) (lf 2056371)) (node (lf 2056403) (lf 114362363281476) (lf 2056403) (lf 2056403)) (lf 3522863)) (node (node (lf 1302559) (lf 7084261378811794538524) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 123159664394326) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1153049061244076102) (lf 7852564549) (lf 7852564549)) (lf 3219847))) (node (node (node (lf 1006706695) (lf 954852741804097566) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 9298059819944828796958) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871749) (lf 1130534364192292972) (lf 130305886871749) (lf 130305886871749)) (lf 7852433461)) (node (node (lf 95667109314694) (lf 1008913531800387648) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968320663) (lf 9297969756748374245422) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 101165002326036) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141304157438144)) (node (node (lf 118209782161559) (lf 8264852997332330070040) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559213) (lf 116560447045686) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 130855843250256) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 1400995) (lf 95667980976156) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 1130538755527983112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449927719) (lf 734173610880778264))) (node (node (node (lf 13356032135) (lf 963864884028997667) (lf 13356032135) (lf 13356032135)) (node (lf 12886327468) (lf 7379481350381815316524) (lf 12886327468) (lf 12886327468)) (node (lf 5436399631) (lf 130851011411976) (lf 5436399631) (lf 5436399631)) (lf 974963)) (node (node (lf 14161191059) (lf 13423370312) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 8265060175009817395246) (lf 4362543129) (lf 4362543129)) (node (lf 1108003719927611542) (lf 17181098006) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490065)) (node (node (lf 3825410071) (lf 7084360455804573614104) (lf 3825410071) (lf 3825410071)) (node (lf 516151) (lf 116561118134336) (lf 516151) (lf 516151)) (node (lf 193520556802128) (lf 17181868148) (lf 193520556802128) (lf 193520556802128)) (lf 3457359)) (node (node (lf 10847144907794593103878) (lf 105563585773596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 12349300792) (lf 57729796874311) (lf 57729796874311)) (lf 128108541542600) (lf 1008913529116033048)))) (node (node (node (node (lf 1597575) (lf 918820090991370268) (lf 1597575) (lf 1597575)) (node (lf 1908873) (lf 7527046288075924013086) (lf 1908873) (lf 1908873)) (node (lf 128107132035269) (lf 2097179) (lf 128107132035269) (lf 128107132035269)) (lf 1135037413930598572)) (node (node (lf 13624500363) (lf 918833290969448500) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740197) (lf 8265006130714777223212) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734856) (lf 107761535320076) (lf 123159329734856) (lf 123159329734856)) (lf 958521)) (node (node (lf 117108525703317) (lf 14228676692) (lf 117108525703317) (lf 117108525703317)) (node (lf 11584834534455200006170) (lf 7822320306140008218676) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761931) (lf 135251071254566) (lf 761931) (lf 761931)) (lf 3309861)) (node (node (lf 1286173) (lf 8265060162915189489688) (lf 1286173) (lf 1286173)) (node (lf 17248559295) (lf 116561923440716) (lf 17248559295) (lf 17248559295)) (node (lf 1990891) (lf 8560181070686570725444) (lf 1990891) (lf 1990891)) (lf 3342691))) (node (node (node (lf 4630814725) (lf 774706001822973982) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 7896026205547059920926) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162629) (lf 1130537659237564472) (lf 59928820162629) (lf 59928820162629)) (lf 16577896691)) (node (node (lf 918828891447050372) (lf 954863182198366262) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772796967) (lf 8265105209906579554348) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319301) (lf 108861181181966) (lf 134704470319301) (lf 134704470319301)) (lf 9445872513899808129212)) (node (node (lf 47830836387863) (lf 6420169582758764707864) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548349) (lf 9298167918430513791028) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 134153572876356) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408183)) (node (node (lf 10551816850382935736334) (lf 8264852999531353325596) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681115941660810297348) (lf 2056219) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443580645) (lf 3441021))) (node (node (node (lf 1543626759) (lf 963877533244899358) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 112160789856286) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 6789032397843495747592) (lf 130306155323589) (lf 130306155323589)) (lf 139104664576181)) (node (node (lf 1006739465) (lf 1135012670153392192) (lf 1006739465) (lf 1006739465)) (node (lf 9076626847213796245654) (lf 100067235512366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7986667543) (lf 135249863294996) (lf 7986667543) (lf 7986667543)) (lf 3260675)) (node (node (lf 100615985488007) (lf 7822194189957278826520) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058205) (lf 9298167919530025418806) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 129757942218856) (lf 14832804045) (lf 14832804045)) (lf 3342661)) (node (node (lf 10773132750418740527108) (lf 7527082315773431414812) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023060679) (lf 10403037198) (lf 127008023060679) (lf 127008023060679)) (lf 16040927463) (lf 878297595049787416))) (node (node (node (lf 4899151881) (lf 13087637548) (lf 4899151881) (lf 4899151881)) (node (lf 12282405043) (lf 9297942734051098345516) (lf 12282405043) (lf 12282405043)) (node (lf 1504246260973486094) (lf 1153012773199069192) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 7986667575)) (node (node (lf 1220629) (lf 954875282128011340) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 9298113871936450363438) (lf 12953526455) (lf 12953526455)) (node (lf 712789) (lf 101166076067876) (lf 712789) (lf 712789)) (lf 3211543)) (node (node (lf 3825410057) (lf 98966247473176) (lf 3825410057) (lf 3825410057)) (node (lf 12953575607) (lf 123158187999296) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 1153049059096592422) (lf 123709958095056) (lf 123709958095056)) (lf 3359067)) (node (node (lf 12282290311) (lf 7822338307344378200092) (lf 12282290311) (lf 12282290311)) (node (lf 5436416069) (lf 16845930564) (lf 5436416069) (lf 5436416069)) (lf 15906726059) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 954870333855924252) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 94568603549726) (lf 3154485291) (lf 3154485291)) (node (lf 936859236700815496) (lf 1130504672546062372) (lf 936859236700815496) (lf 936859236700815496)) (lf 1135037413527748780)) (node (node (lf 3020005381) (lf 963869287243235380) (lf 3020005381) (lf 3020005381)) (node (lf 103916265447573) (lf 7896107278036934131756) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309199059) (lf 129751768203276) (lf 16309199059) (lf 16309199059)) (lf 2056427)) (node (node (lf 99516339626117) (lf 14362001475) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 9298059832039456702516) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 114361557975096) (lf 1810643) (lf 1810643)) (lf 3309863)) (node (node (lf 10478164998020038606860) (lf 9298113859841822457880) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17248559289) (lf 123158993305676) (lf 17248559289) (lf 17248559289)) (node (lf 1990819) (lf 8560226106682844512324) (lf 1990819) (lf 1990819)) (lf 3178861))) (node (node (node (lf 13221568645) (lf 819744752982736926) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856059404) (lf 7822284265248361283614) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 1044942876092203076) (lf 59928551661581) (lf 59928551661581)) (lf 16577880243)) (node (node (lf 3154370575) (lf 13087719478) (lf 3154370575) (lf 3154370575)) (node (lf 65424767508503) (lf 138550008840236) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 130851414065166) (lf 121510330671253) (lf 121510330671253)) (lf 25636487230)) (node (node (lf 87421443301523) (lf 8264843990133075312664) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389140541) (lf 8265006136212335362102) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 127556637229126) (lf 8389402717) (lf 8389402717)) (lf 3506491)) (node (node (lf 999903581552459926) (lf 7822194192156302082076) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377215173) (lf 1130504670667014152) (lf 125908377215173) (lf 125908377215173)) (lf 15906676901) (lf 3359103))) (node (node (node (lf 9597689991) (lf 1134996726899245086) (lf 9597689991) (lf 9597689991)) (node (lf 11745452199) (lf 9298113863140357341214) (lf 11745452199) (lf 11745452199)) (node (lf 121509793800333) (lf 82472499068936) (lf 121509793800333) (lf 121509793800333)) (lf 134705544077493)) (node (node (lf 149534520999944) (lf 954873077803057219) (lf 149534520999944) (lf 149534520999944)) (node (lf 35737953558581) (lf 7896071250339426730030) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 90170020102166) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 6715326495144419672198) (lf 6715398552731947221016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16980091037) (lf 109964048269376) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 17181769832) (lf 14832738461) (lf 14832738461)) (lf 3342663)) (node (node (lf 88255274414894044026257412) (lf 7084369465202851627036) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035937878814244998) (lf 16845537300) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577847527) (lf 864780748853870616))) (node (node (node (lf 13490004103) (lf 864786796906020910) (lf 13490004103) (lf 13490004103)) (node (lf 16308953267) (lf 7822230229749414133804) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 7674728314962298044424) (lf 5436448841) (lf 5436448841)) (lf 135805928259798)) (node (node (lf 29139004465157) (lf 1008918473160097859) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288703129) (lf 9298167915131978907694) (lf 106115288703129) (lf 106115288703129)) (node (lf 5839069209) (lf 127554355527716) (lf 5839069209) (lf 5839069209)) (lf 3473693)) (node (node (lf 828746454143238280) (lf 100065759117336) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292319) (lf 7896125307828606435400) (lf 12819292319) (lf 12819292319)) (node (lf 140752589652176) (lf 9002902921859335503928) (lf 140752589652176) (lf 140752589652176)) (lf 3490139)) (node (node (lf 1368229) (lf 7896161312436369653788) (lf 1368229) (lf 1368229)) (node (lf 4899512329) (lf 13959299099) (lf 4899512329) (lf 4899512329)) (lf 1941613) (lf 711654507528044572))))))
set_option maxRecDepth 524288 in
private def p26713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15fe1d5854f0aa20f3a2bec57f0a3a15f2757c7cb0e830c5c3a787409d5b1f1439cc7ab0e713aae2ad8390859f1a0433f82cf09d53aa616484ea8357063c0d54ea78aca15da752c08d01693a8e0ca818f01693a8604680cc9d3f0a640934225839e08940114e9d857a07c274dc0150b413a6634986991b213a5e2f086289d2b0e9402e83d49d2709dc19a4e918e1a1b8a747c31f0a6d1c4e3898e8d8f5e1b923d6c70d0f311d663ac87ad0dc53a2e009801901991b8618b87450f821cea0efc1c50dc2077a744c36507113a1e1d183b49d0b1eb43ac4e83838a076a740c5d70bdd37c634e8df09cff0e8c2d283f9076937c631c85369b070a342d3803303b9344632e86b49a1f03ac0944d0d885214f422140bb8292159c0e140b98172002405d4ce186fe37c209ac18d06da04d40d94cbb831a0dc406281b4995b0d946c14be18cb219542d047a98692181c35346d58ade0e34224c78b0f1a1d2a0dfc191037d1116222851708911ade2ae86b682631a6c35a86b70c6e16ec2d0412b8256002c09846d380920f22347c0050daa1b4a226c091089a02da0fec06d03f90f8e2b786bf1b961e120fec3ad09ce178c1f140d38b720f1a028c05100a60154027804d01a632dc6728d0d04c6081469f81fd0bca351c34782011a3907f61028d3f039a08040fe8d1d059e1a3c6a344bd8b4e076a069c05100a6013c02683ad097a2f846568ce104c6179c06983e30f52159c1bf81be897b037402984bd1a1e08141008d4b0d32347a25ec053009e013468882011cfe12f41028e81197539fe10082631cfe3a0634c8cb29cff098c1028cba897b1ea42f383ad01a6056c1f144b7896e12f429b4e7d84fe0cd26d8c27705a5360e19f838c9b0336c46c0868d1b0536c634c86911b6139ee117826e9cf303ac0b14d11809a39ac68883ad1cf60f8c2f18e789cf701347358d1109ce39e63468d169cef102c7304e75893a14da739c40d1cd139c62de845d079d1bce3d786f29cdf171402583ca8eab1e0c3aa4e6d8f5e1c4a735c4111cd3176c730471981da0cd236cc6d90e3102660ca80989ccf028c05289c49ccb025406643dd875a0f72730c3ad07bd395e1d68e608e0b395c3824de988ee1b6c385476f9bd21dba731c5f30c5139862f383de9cbf03c40af4e5d81d6057a72dc48d0aed37062aa8dc09cb30d6c0d4476b8a8211dc2b7876b1caf1f043c24e558242043c0114e538216046c0114e518b2e198a0d4c55b0351393e2ab84c69c9b0eb41f14e4b875a179c1f1479f831e1e7a3d4c1cd0bce07f2396c18f0e591e8e3e0876a8deb1e8c37a47a18f521e82724c6370cc1391e5da86131575391634d86b69b931ebc3a94dc38df61e1a36dc6db0edd1c963da87248f7f1ecc3c3442b831e10aa3cfc55f0e5b0d440d546e18eaa1e0c38b46498abe370a322c7330f561bf223dc149030d10ae2b0842a84bb06440ca80cc8383123423e81c1086a0972215c35f0355097657580c306e6189c35f87bf0f8e1b8436d87450f621cb43b7847b08f2145c215825d16be096c184838c84bb23b447486c31722097412d85d50612087c35286a70c92191430485831b921e7a721c64d068a1a92720cdcb0d7938fe2ec85ee9c7b161434041c184d6070271dc50d170d38e634986971a4138de71b8d210d22357271bc6990d1a34a271acd270d32356a719c5850b0e18a2718c7010f7538be35e8e259b961ec2710c7c31c371ecc318c3431c3507063638631091a15c42a8847d1c4a2d7c4fa8369031e370c1af81ab1546026c19d838d0e921b6c37680e3017a07047104e2d85b638ae19582649c5302bc0d54e27839e074419a4e25891a38945af4e239c460e2a712c571091a18c423e826715460cf40508369071a1d2436d86ed01c602f46ec8e209c47371435f4e218182293270fc42f0a6d387634d835d0c261ae270dc54d0c9a1a9270cc6db0dda038a70bc7470df71ed437d4e159c020e22377c74b01c61b7636e86ee9c2703240e04e1181e606fa398c7b50e61383e1d783b10a6d383613982949c171a9407b86430991382613b8e069bab03046ea4e0784460d5419a4e05831615340ce4e0385d619341c486a31c031ecc3a34dff86ae37f608a83909bf706ac0d38357025937e613982c49bef0bec0c34df58a9a1a926f9c11d031137c60c88147037d37b62db85ee9bd717041e6471b8e221c363d6871a8c6312346f5870d06fe2d1417286311bd937be04d80e28c6337141c7462f8c5e163c318470d86c229340c680c1036a1c3436e87c91bdb0d8435f86bd0c4e19d4575837d168937ae5af837b06ee0de45268b4501a22bac31380c10cea32fc66185df0c610346068801101a51e463e5874d87121b7e36f874c8e5f1b7c39746d18da21e442c14de98f4a1f1a6f3c38104dd379617d807b1bc7052c0c34de18d7e377e12d87c71bbb1e9439647298f821ca26edc0eb004537660c881c09baf127426447b38f6a1eca6eac18d06ce0e340da8dd38e8a37463e087049b9f1f246e6c78d0e19372e3e087be9b931eb43c84dc7871a37163df87c10e89370e0c780b11b830d6c0d54dbf867a062c1c680a10e96067c380c6dd0e0136f60c580a1033e038c375c6fb0f6a1baa0d4c18f022e06a21c8c18f03510e3e1c88307071d36ee0c58541067a06726dcc18d06ce06ca6dbc0870311) (ReplayFast.packedGroup 6 0x9dc16a46f58dea04122e7c5cf03dd3dce20882b29ee310341e54f6f80be02343c14f6d806a0a340ee405b80b60aec0f84f6b84ee0df416a4f698a3a13b27b3c11d1bad3d960a180f49ec714942bb4f618eae1b640ee4f5f895e0eda77fc4df1dfd1c8639083d49ebb39b417081dc8e2b10d424846f58dea1c527adc11506ae157c1c84f598b9607ba39bc6e50dc639b438681dd1d0607bc0f88341050e087c1b586d70e6e0b127abc0530ef51e0e2ea805d0e1a1e0c0f74f5586fe0b527a9c5f71e953d4613b82a8845708ac2d04f4f89860f3a7a6c58f0c293d2e047822c9e93157c76a4e7f886e39fa163c2c702c53c4602d8f109e87153c2634f17822203d2776c5b907953b561a883909d770dec0dd4e9f84f203d271cc55f034d1d6e3ad83d49c6b149c2bb4e2d8e1e146a714c56503791a3e045868e9c27130c6f54dfb80c60f726dec42f0131308e6118c250a6d34461be8e2c9a1b16942f4475d8eba17423e0c5bd07951ed634c8cfe8ebf15946ec47218ebe1c840f740058dea00122f2c1951d3d0b3e2f282ce8f57014c77647a7831e37ea3d2c3471b790ed61d183b48f2f145478b479586923b523c6ce391c691e2e1d58f42897b03b475d41c5838a12f23c0c69b1a211dfe2408d0c833b062c0ce41b5831a06d23bec55f1c5107660e281d883af07140eb41dd838a07720cfc18b033d06660c581988337062c0cd43b987460ee20dbc18d036d06ce0c681b2836306340d841eb838e07aa1eac3a507a907be0e381ee83db071c0f6474f8702384a387c74f0e1d1c0e3a787028de31d3c378473d8f1a1cf23b3c78d0f151d0e3c6876684431d0c11046e98e861ba23b2c7a50ec91bb63d286ec8e671eac39947238f6a1c8a36bc7b50dad1d8e3da87628e7f1f0439f47358f821cd231ac7a70c69160e3cb85828ef31e542c1451b8f02146a3bbc77d0a351cfe3bb851a8e7b1dfc28d47238ef2146a18bc73f062d1b5e39e831684431c8c11040058dae00127a3c5970c2d3c560c78f149e8b155475345d180ba1742159c3ad05653b360e58ecc83b716b40ed40bb832202ea35bc69b0d6d1b4e1d586d29ce30eac73840d38756034a6e0c18f1b8103d60c980f4845b073c1164433875e10ca0d2c18f0349069e0c781a6835b063c0d641e78396079a1e4c3ab07910f3e1d583ce8bfb1a7c2fe46b58d361ad2359c69b0d650a060e88280894f0ec425341bd832206f20e1c191038506ee0c881ba8d731a6c35c4df5869637d21e5c3ab07950f1e1d583c687c3178c1f04245839e0912737c3ab1cdd38762ae8e1c9e8711641e54f4186560c941694f3f893a13a279ec13f00453be60758ef89e77103c7304f358a360c5c79a877e9de70ff47794f398bc6398279bc127003202ca704c37d1c113cd63c6873e8e431d0c3904f338a3e13a21dac031014a0ed2798c59f0b2a19fa797c5df0cfd1eb63d685e88c3f157c30f4ef3874616947794f2d9c2e0e1a795c2631d69392e0378e4a9d9703bc29b44bf897e3b2a1dbc3a3076d07c60e381f09e23071c2e58f10848b17dc1224f2986b20cd2780c5bb1e011dee013817300f11dd628d87750f561dea793c0910a6d3c962f2867e9e4717d429b4f218d56185278fc75300f13c362718f0c9e3b1c842c187430f2d0f861d6806d09ce0f8278dc5db07bf0eb403183de81ab006406a473b8f821cec18b4f078bb63c1a78cc3550561133e31b86808997132c28f84ce9d3b017474e43cd87560f3278bc5d500ba0e9417385010ba21d741ea4f158ab6069a789c52d0a4e13a2788c2bb03e13c3e130833485330a7c14c83349d3b09243ae81c71d3917c62f886088f070944067475d8f061d7222fc45f08a214da783c5b91e0d3c3626e8536848b0984122809304591ebe0a781868f271ebc3c985829e17071c0298e9d8ba63a72784c5f30c313c1e20685ee9e0b0e8c01583b69cf305ec73c462d8bae18b2781c5af0c293c0631b86ab0cc13bfe27285369dfb1bec3834e8d84560cd23a9ce8d0ea51ab601584f08983130435686609df718dc33f45d1838e17540f84249874a174426983d48487092412183348eb737243ad4ef9854604b23c1c7830e3d3bde1258461016d16be2cb866089e30e8c2d784ad076d13be277852509e1395e0378e569deb12742764ef3895e0eda6f5c3ab1bd53a7e0208019011e3a7c19a46e780f20b663c186e685af0b5c19182d89b0707146c14ef18cc209ec3324eef8016001c0af4eed838e07bc748807887b70eb41ed42b380d20f7a157c2b306360aba775c18d06ea1af46e781b29dd3153c773c5630aed3b960a4856709d93b8e08b855b09913b86246866a9dbf105c2dc85ee9dbb2a1c589834914f12a1e19f833906762a1a76dc17702e6333a76ccc5d18e20a446304ed781d6049a335c54f0aed199633585890cc9187e00c80ab1bf5186e30f85870c353b562a480a50f52181c11f87b90e4f1e943934ed38c9a193c5b84ed18d8e15f2767c21f04b53b362e281e69d9712e429b4ec9811a02ca763c6370cc53b1631b85c10cc53b0e2a986c69d830df41684ebf8b3e008a75ec0eb02c124ee282893a9d770a7409341db838a00bc11c81da9d7303ac0964eb782460ab275ac08d019d3ace04680b68d0b1a6c36446838d0616443424e118322384429b4eab821e3aaa758c56702c5)) (q (ReplayFast.packedGroup 6 0xafe6e88dcb03660afc35e445d8a961172803c35b200d022e177838e805b06d47ca80e4800b022c0168004a1bf04dc0d9451b8852150c28d50dd828e0dfc16850db867e3f423adc54d033d1ade2af81aa8b93184c35b445d8146067a227c2b704b10936021824d03cd0f56227845d0a6d0ede01585a50b921d6c03c86e50dc6372474283b709ee0f523adc5c90056169428685010eb60eda86ccde9036118ee076863a9eb3014c7ac4f4f80923d3a78dc41b1e35435e01b85b3076d3c0e2dd8f02a1ab2f4406b8bd6a1a7372486747ad800e39820f7c7ad03dd42de5fa83e917f53db601b85b31d053a6e00b8e9a8dcf105c85b41719eda05c437387169edb16cc7b650d181fa0772867c5a51d0d43361cf86c6a197053c0c150c98ea61dea85cc4c321711bd62d882910de9431e38d8e82a18b010405950c3807202d22d1c5a30bd143062a6834b0d4d42fe6e9838a820b3ee46e78134800b0014082475982da13543ac4c3f987e0ff485f4c3f98760fc461f50bf87d2310a85ac5bd007e106485a462d8be618b285ec193032a0eac01f80229cc7175c7314e519ca2185a84cc0472131177e2ef8e62a177012476b43d580aa0f5285cc2a7025d42de2de90b49d7f064c0ca859d1d7d42d622b83caa1670154858c17700f142be0ed871705b23e42856c367071542ae09b81b08f0315641ac8780a153029c0cf50a78b7a16ec26250a58ab602540468537064206aa851c5411fbd4286215804120c5427e0a98159004542760c585410e45426e24e84c6a1330a9c83c465b87560ebc23146578cae196c2d05089843e030c844509786fe159c0ad81bea12b16442c28666a127109420f85db1c9942462a0907ea11f0dfc0a381baa11b159c0a481bca117159c0a481bea1130dcc3138de0a10f0dfc0ab81baa10b121c6e1c54120fe370c2b7508381c61bc6378878ea103170470983cd048302bc0d6423d84820c2411e507f868e02840cf507d86be1ad2819c5612065418e2b090629de33bc4154507b822a0aba83cc5c303cd419e2b09066a0ef045c78a504786ae411a83ac1f305ad41ce0e08490a0e3045c263506f829a061a836c6df0a3541ae3d98fcea0d315546ff5067822a418a832c673093610a42a18fc50d79418e1af839084b7189c12d50618712417e6e286bca0bb1b1c2bc505b8a9a38ba384c0c10e114166326864f1711415e10f904d817e189c82650438aa6410a6efc6271bbe1b0282ac53f1c85414e10f8794a0a30d4c3618f96a09f0d4c722504d86ea096c6ee87c7209106de1ba8679036d412e1a682ff074141261ba86bea08f04540d2472f84b61cbc23c4ff581ee3fd2822c6c30d6a39147c7c5bb1f1e1862821c6c31c893abe75786bca08303bc31e84a6a07f116c248503d869a0e820dbc1390d82373c0db503b9c4a3f4281cc54f1f6540de2e185bf0d7140d610f823ea0670d7c72247a98a921ea2818c35f035140b63928731205940be2b1857aa05b08fc1898294a05716ec78450298712409e3a28dcb200140960fc8ec0a04719cc810c3690d79407e3de8fcea03b3eec3c2501b9b9640661ba9000a02f0f44274501584ee404e0f082a8a02316f41e6500f8cda04cc16b500d867e3854352500b9c021a9a804c7911f713ab633c82c51d5a1af2220c4290881401e2aa8dc107220104054810700451ede1a287b68e130db409c8677036e0b1439c8708a00b17041e55003894203d2800c6730d791ede14a87330f6e1a927ffc30300f6061a7fec42b0ac2092c7224ffb822a0ab27fcc1e105553fde24e84ea9feb190c1564ff38ce619d45a14e359c6a119a7f8c11d05593fbe248857c9fdb192c3268b169fd715147214fe980da39727f3c56519c13f961ba86bd1fc7373c0da44d9818a189c23c876d0ee21b6c391870f0f8e06dc26c86c09be337c43334fe18c4e1afa7efc0f903393f763d98e429fb71afc3b784789fb317ec2194fd7893a13127eac6750c960dbc35e8e251be93f4e5cb8fd18a8a192c35244478852111a7e7c64b1be93f3609183909f97189c4e74fc98c0e283a7e3ce250d493f1639e87c89f87189c3604fc18c4e2baa7dfc5551da93ef633c86bc9f77372c7dcc36f1f6f19d435e4fb58a4a13127d9c5630af13ebe7d784429f63153c2bc4e2f86de19d47178e428e5f1cbc3b84faf8eca1bfa7d6c5e307bd3eae33686bc8e871d0c3dd4fa9886614da7d3c4c9098a3e9602487c09f4704cc33682d49f43189c5784f9f8db611da7cec5550e593e6e2aa81aa9f3301b41ee4f9786ee0be41d04f958dda1c2a3acc05307e6175403c875907a93af60bc8ebc83470104097818f034614da6edc0651bb53ca62ea81ee8ee7199c33082771e5112d639f877309693e4e076828081ab019406a81649f23014403c4f1f8b96014c7ac81f104e60dac36b872b04b513c601581771e3e13c2779c0270ef61d4c7794f8f8b2e199a7afc02707fe3d7a7bec397066917162e28f7c9f1b1c4c0ee4f8b8ace376231dc63b05013e2624089a49f0f01141e444e589ca39327c2c5c500960f3a7c1c74707153e0601580789eff165c2c386669efb012c1e64f7b889614da37ac6f503b91e2e2dc84170f15384e0248e128f1701143c54f718eca1dda739c5b91ee101be0378e729eef0a3c7bb4f798b663a1a7b9c5db1ee53dde2d881dc9eeb) (ReplayFast.packedGroup 6 0x3edc1b4838d047a1d1a80ac66d21d13ede19e833b13852d2e0e9835916960b7417a86cd0b923eda5a5c1d306b21b342e48b4b023a03dc8aa8369071a40543a386fb1402151c5055155867a282a80ac369071a1d1c37d819d14152d2e0e98359202a099c5a54fb7a32e282a5a5c1d30d9a0da41ac85c917422b544f28b4b067a11748b48e171d112e861728a6685870b0c35d4a67871e1d146e589b786d23eda0e9c9b714ce0d5c08a91a7157a2e8455e833b0d92074c17a91a516ad074e1b4833b071a1d146e5900117621d1c392811506ae45545ab8277029e0aa40e9823b043e439c57f51a7860226dc53386c906ae045469582e5202a2d5a8a2c07122892eae08e82ae956743845d54a67936e283419e836914ce0e343a287471b961bec8008ab317621af433a8b5720f70bd48654a678d9226dc60c8a0d067a299c57f91a520f62d5a8d2c3691eab0b948044a67867a0da41c687451ba2372c5ca900114ce2ec40a486bd0cda19d45ab827705ea3d528d1c25d17ad2e8604d80a5035a157c5d051a1818238628cfc763088d46768ae845ca3373bf422e51999c1e04c28cac6cd1a5546460f182a8956703dc08e819d0332151c0508ab2847b1c9437d83591576282c8ca80a12322197408e823ca32f0cf45aa8b9f06c63cb422e5195957643845d451918aba15648c8423d8d720abc2ff823ca2d30b948ae9168a32704641545191867a280422e90e11555463e19e845c936f26dc17a8b5505ba463619f915186d2402279ec045098d295602f8065030126de4db9151067e0da41c687450e8e37443d9833f1e7a456c3d48f5b14a9462e19f8dd4a3131d148c3cdd10f2946161148334a2d705347d1c3d909dd26de8a889b7067e0da48b582771f460e328c0d0e91f87373c0d94fa386fa1d143a38dd11b961bec7e1918121d23e8c0d94fc38e8a372c7e1516ba2a245aa8c1c51f0a5a11a28b5c369067e45aa8bcc381017545ae1c687470df61d146e58fb922d5459e0e89146a2a3099c4db4fc386fa3f0a83dcc1b1c111a9e3538e310eb526de13789b715f937f63d986fb1c0a37d407b864322a126de19f8369071a1d1c3d98355136e411c6fe82470a72459c83d49b7936e0cfc1b4838d0e8a372c3a387b31ff61bec50591851c093fee3218df51f7227927e1c1471f560b524dbc36506aa09dc19f838d0e8a1d1c6e88dcb1fea3f0c8c189b69f8709dc1bf814705aa19b47e14f3d86ae3d6c8238dfd0a3a14e435286431ff641ec19191788dbb1b7407249b7836a26da0a2c1451e79461607b9150a30726dc05f89cc9c3338643855181943a44044db516ba2d62a328bfc13f200545f624283d308ed37be2428deea2f7127477142c38626094c16151799bb2010c7595177832609e470351758a9a0d2c8b7819ca29f03248a7517383ca04641575171823e09028b7ce311be945b639386fea2d744044f2516993ca11745a551678c861a928b2c3bb2135458e6ec808d2255458633082aca2bf043408f8022a2bb385c1c6511d8aae447275bc3571d6d295689d8a54a2b744ec50e51599ba606d28abc01d019945561728d2aa2a7374465d515183c20aba8a7c0c7004538460df8e1102c5453654682e312b5452e5aa82e313494526495892f0b41451e13c80228f73152430387b8a28b02f406f47b9814a1ea43dc91438eca111a8a0c7470df6440289fc64305613f362af83571f9a1df41c8874f0c3e043401146dd8dba1d2a89ec42d085e08b289bc391226e06aa115ce2704560cd2897c365225d44ee1b38794a27301a42105137808202da89ac1ab0722010475951339c2e0e3a898c0c1197144be1b18ad4a25b09ec19a4b95817e06d2500ca0108ba2e52113c3351c4e089c2d0512b837e376403280cea25301141e751278032058a892c55f1aaa116c0d5471b8e360772891c63d0b4144862498d54a23f2e7c0588a0aa23b0eec231511b812608b288cc12303590a5e14b824ea1db156c876511785de34aa223c483088d445624f84c4a227029407151119bea03dc32184caa21f0d9c0da510d8e8e1bec22e4795818206d2187c33f0f521e543de830f22171b7c1c6510986fe0cd2883c3571f99441636f808aa2070d5409180b1035944062a6907ea1ff09dc7ab423d83a608f287ec2771ea943ee08a8357035943e61ab83909d1f157474743b787d60eda2d1c5cb0b4542960c790a4a167014c85850af87e642ca854c02f215d3bce1fe8ef28c3f002430f50818b8242027fec49d20e13fee1ab8ffa9ff30d747fe4fdf86863f7a7c8c0251f213d5e1aa8ff89def10247ab42c781e20b1a110c0451ded07260e482209f7b0d1c8544f7986de3ef23adc34b0eb53cae0338f2a9e5300dc7bc46ad80ba3ca22f0c3ff0d5913962f084e49d7b018475e4fcd8ab63f3287bc37b0ebd380e19f8e029d331a3474c477d831e1df23a7c1910e9d16fe1a881a8849b16fc126463b853a18ea7a7c5c11e9d410e1a99042a0fb158483e4ecd80963b32747c69b08ae112c7478e44a1e70dd46e88dcb21e543d61bd908aa1e743a40d9866d026613b2854c54b215143c62b28578a1df06ac85080b6a1db0e440d5808d1ca943ae09081aca1d30dd435e4ff58696153437d87b3033a3fd46fa50e783e63b02872c3690ce6417c04550e386760e1a840c3c70abe4202870c54720fd))) (q (q (ReplayFast.packedGroup 6 0x31e66548c7901ae331a8e2c007025146d68da8a64a383004400380b6a36b03048e25193a42e02cc0ca833483c7078c8c9516f86ea06ca8a6c3590cba156435c4ec99d923a824a7c3750369047e08f82fd129d452e0508a0a94730f140928e4e927f489c8b7893e857f155c234852d0999047e5da807323b6474c8a58277057e48841c081910d96306c0f990e705a605443368abb16ee28e41ab811f1c4e0cd4114892f004528e651c8e4186d23902131d08f04c643728a5d1db0d9634ac8e8843b887645328a0d21122011a168c48386857f2ed4342894f057e474c1be81f3238229925c2c0c1198928e61a486f90e8a44048f789ec8d0b0d3415f82f123a60df45c242bf857e1a144a7d1d304a20a0c3658201042a084c1058d191abe31d4684871b9eb2169c014871a8e8745048f7468585fa0afa21dd14b0875111622287430f510afe8da91db057e28e4521894f05c61a1215fd1db236a1b2c69582bf229b452c59f42bf80e645341b68349057e1d148f78b76a3b7474c1a68379170946d603991db1eb648b40e98a97167e290c5b2836d0d9234ac8da87a8a45b474c1bc86c52095476e03991db14c948ae3038b9e9b7b08a40558dbca4530d8c1c346a384661a8a8edcb551576476c50552279f7225f2912c49d24470eec727522182ae409290fc5bb0c2d3f8e82483751fc53a3634f8e8ca43b12742ab83bb0989476e8ed9100a437055c0a88022a4330db43ca516fa2de4402896c69d2259485e1958229016646460209190a42b19d44f24e758aae39d2909c007019d265e4cb907ca4233eec37c520f8a1a2e928b8c55f06ae45c2906c6371c7a1982905c4a50a6d047e1ab811f232145368a68a96a4130cec1c6520783d20b4275bc65d1d6d474e57e908923a5481669490f50d05480e3d88fd0a4030aa42e182aca3ff0dfc169472f86e6030c313848308521cba884c27722110c5e18b8b94a397472c8f751138906444a18bcdcd062d47f61a48fd0a3f702fc7f24f539ea60cd28fccdd123ef0dd43ca40df9f2a037a8fac03b0251437e3e48dcd21bd45b66e590e8847f45b411f51f383d20b4a394c72904b547c61b2833d1ff547be1b4838ca3db01940af51eb9b961cd61b98fe085870dac6e5873505861cea0e1c567038547a670b808a9d93001c7644ab3a2022aca8f3ce011be9096e1b980c304b5479621b8f2896972d2c35e51e386f637628f0c55708c5477607d8d8aa3af159c0ad81c2a3a701cc55d516f8e021f228a9d16f2201113e383870b0dae377422746a98e061aa233cc67919491bae05086eaa28714bc29184c698b7037462d477ba2a61be2039c0730ef609b43668ff88fdf0bbc3f749978546418a3bdca0b04ce01cc136912f0ef601cc19e91dd1c3a474c4cb477b80e61dec2ff91dd1c3a09b48e98b650a96028c87f91bf23ae44be3668780a1ff450c37f477b941647740398e1d06aa1ae42ac826723a61dec19e8997932e1bec3a3838f071a0b7487f912ea3bb01cc136835504ce47748efc6cd0b9147763bd80730cba474c57e89a514160d94177833d1e5a265a8ebc98723ae27b28edc36d237547663668e44a39b151c8e64a01a12e281a4cbc33d132e151c50051d781f62db24cbc33d1402067422e80fb132d47562b0842b04961ae28e9c26d23a3074c5bb51cf8a8e0cf48e6c0fb0339472e6e98b94a3932e546e687c91fc1471e0a59024a38b3f9433a8b54a3870dec1d050d5a1aa2ee28e0c37504ee0b4c8d691818cda04cc8c051bf8146066a8dec0c11fc946ee8c386f8a373149c0548098a36f0d2c22e51b5857e1ec28d9c6731fc946c61a58e049f870dd47e19048a35f346415e8d2a96a319cc5a851ad84ee0b42353c34b0a9a1a9a354c7bd0d5146ae0df80651bb1447e1aa811f015a069288cceb50375442e33082aaa20701840af501f8cea3f9262cc0bf18b1363e2ec86809b170d2c7028703203d361602f8eb49aeb129c29b46eb8eb61bac06f4d739b9a1f248744cdb86ea3de409c8fc298f70dcc8004b858d8a0e824d3c279066901ce039877b84da2dda21dc2e7130d01ce1c280731769076688587bc80e70cfc1b4838d0e8a01cc17981d79b9601d67dc8b5480e70cfc1b4838d0e8e1ecc4d3835503c201cc13b8f570552190c09186a50a8a2ea2039c1d3134e1b2c4d2914b03c20cfc1b4838d0e8e1ecc0cb835500e601d42ad91030246446424b82af049636143218d8f0d4a10ec88f40758a2a2e12039c1e11ae608bc14183e503b231ec039807503ae1c5c16c8d7502461dec66d4d75867e0da41c687470f66436c5d441d987ca085c1018d8b1aea169c2e581d91cda1e6c2f44b85a1b62e1288cc55b223146a619f916986d23fea16dc13305b53fee1c68dfd8e8a372c7f049a783a61b2c6fe82f3134e074c60d8c191c120da419f838d0e8a37446e59117235137f60e9836922d21d146e587470d962ed40e981e11a121ecc11782831ff635bc2d881d91cda1e6c6fe8215042608046af8c751a32172c8aac9a500ee17a26fec33f1a5637f48aa513f81ee44fa8d4c967172a40044a790971341269e88b89a6805b030401651a782c6465e13c80eb055145a61c7838d067a455649f82e313c93ede19f86a48d0b1b24695423d8d0a306a0e9c23d022a418c0e947278e4e1c2a5a5c67515a908f618081d31696) (ReplayFast.packedGroup 6 0x28941a1837504da2b848c4897c85870dcc8e482c292cf0cf41c642c3850e0dcc0398a330686259c5218dfd12f90a1e4b381d7139a261c03982c3141a0a1c19c89ed15aa0b7c8a849ed86723fea161c35d00e627b45708b0f167e062c1a1827305c20b0c37c845d23be2d92506cba1160d27364b386cd12ce075c039898706ba172450689cd15962b845778343221a25f2506c96703ae261c505837306ba17240398a0d161e2c94539c33d233928361b9835d0b920d0c506838d0e8a1d1c6e586fb08ba31ec84b8b9a941b0d0c1ae85c916ca117437c8dcb18f6425c5b9498792ce01cc4c389cd15962b8457f89e5867a43124c3c98714e628344f28cac94e747c44c3c07313da2c3c5bc83430c62153450e87b10f762db46e5870118f611747028fdf16e62d9407b8987093a155c26484c71d8a3b9250ece8d1c623faa4e1c2e91e5a3f7a4b3c26d03ad11e6214848308f11aa608086a88cf3189c57e42d584fa0b52161c675058508ee2a6867883af075c11d8967138527668da874493872a5c0398a8313860d0c8ad89979ba21d144bec3691d59259e54b80731506259c5468e5114cd259e54b836900e62a0c4e1834305d6425c1c59027156d1bbe377838e83af08ec36681d68e57159c0ad8ef483af075c50545e587e617543d541d78bca08ec0eb472587ca12520ebcb77068e47bc0eb87448bcb01cc59a823b0bca02840398ca70e4a34ac7648cc505d603045214729818242aa392c2fb0e49179611d8073166a17941758b768e4b265c5508cd88bcb465417d909716ee26948728bae847709ac11d44478a96111a11dcabb141601cc59a823b15f9096e2ed85a08477087c12d837304761c1c5ca8a6484b701cc12d85e513862a0c5398a9706860d943929141070d1c963a28dcb06ca3f822f2c25b0bca27344f6807313b20bac1b2821f21c61ca43a245e584b64224570807315960bac1b48073159602841a390e30e8a1d1c3a48dcb0df61bb40cc80f701f2259c5a582fb028e0614038808701ce1214574423b814208ea162c37f23ad096e55d8a0b058a1c9412d828786e60dbc56a425b81420d4c1bd869b12fa0a1c181839f04b6259c07c8ca70bca336212dc0a1043e08ec395825a92fb01cc50e4287814201cc1438ad5156619d41709204850f0284039897d21ea087c143497d843e0d1c4be8aa181f226924bec18b03322a8437c82ed0e7609cc4be47258e4a0dcc57e4ab392ce03e41768aa08e4b01cc3928a1da1122b2a392d09705ee02841a3872515f240043e187c70df61bb40cc80f701f2259c0a3908f228a05fa392c21f212e0284143c23b0f861af43398bae84770d1c0c586fb0e4a1b5c0cc828704750b161628bb4940307cc68842c594160b145008a1d00e62a0c1a58ab306ce3cda559ca01152e09ac5008a73058a28740398a831c361c1c65d4a01858a44048a591928e8708cc14942c5858a1d0c5068abd16f201cc59b8a0116ae0b7c5334a0196f20da490487450e8e372c37d900115662ec42b3815b1d6240823a1c2c500e61d0c4ec89ed05d60e3c4f2c7451b9627b41b48fb9200228044f2474380e60d2c6638b0f0e862a0a8a0c2eb152d331e1a58cc7218b0da479bce1b0e8e3ab6175838a9ca32a3416f8a968bcb17948624aa1992a333c4cbc0411e6d256e13e90e6858b2ed41628a0b12b6440438187bd0c6246124adce5100e6270c541854d0686390c3dd87011c0a265c07b814703050b1672882c500e62a0c54682731386153432682e112b643d455b87b709fa03dc6db8aa0919b0dbc75642c580e6450472888cd13ca0b84162921524090b1616282ed05c225f2728c2dd06060bdc4ad80731ca245064ec9141160d394616e830305ee0b144ad493f8b763942162c349127e233490a89e506de19341628fb892b701cc4e18a8d1506256c1a1899701f209cc32686a884bf097c7a051b59ba2253a8c9c073150628cc880919186ea46ea8c2c0731669452e38187bd0c6119e633c86309d6319b477a49978a9a265a746c3430a8e04040ce4cc7919a2a5a162c2730f861f143988739052a05ac16249979fbe44044ad48cf8076049a466c64d22a51fbe2c286628e3716dc33146a98c8a0a5233cc7bb0e023f7a21dc54d06961aa43ad41d3882613aa08fc01b001a02d2039c11f0876074c03982dd05e2265a039c073023e0d640e991d308760df413b869b031e0cd41148e8d1c4e439c0f9826b05a61b34831810d2142419c2b0835920fa426433c88cf0fde34aa33cc13100461764030821a83a710ec17991d304d61b3408f835923a610ec13b80730d360df433c8ca700e6474c13591d103a6465417789a483a701cc8e9811f0d360d6421d827706fa19e413590e703c6074c0a58141119e23348e8802317a2461233cd191232510ee08f843b20ce476c663443ba3b63ac48e9825100e60a0c33c843b22961c6a33cd1db1d62474c8da838100e6422c0e98b730d062cfc8e88678a297452c55d4eb1a3b6484421d811f00e602e42ae91d3236a0e040c883590d361b3435a919505360cd41148261016637640dd800b000e3ac2908d1db23a646d41c0908b03a62dcc59f86770d061b346b851db84d6474a5a8c67516a11c6e64a820b040208541098c911926327438d8c54a3a32a5c05089ec998f10ec4cbc6cd132e34aa654d16d0e89)) (q (ReplayFast.packedGroup 6 0x354c3488d1e9baf131c80284c898a331446a583f11a79314620183ed1a7d2f3e2a98dd6978b07042bc4bbda4a231425a1c5290a5e13a45de8bcf178a0af42698b4298a349546254c358d2231322ebc5d70bb231443488c34a19b1a6c86641ef80a607ba743c2511eb100c60188e86a49f176492752558d2e30ca929c69b0d89494634c8693186d4936105924c880316942008f04a49f1a7433f868109a20ad43ae524da172083c601524b84da1b1a3aec75d1d29096e34f869d075a096a924c043048e3aca85cc69917e1012e02590b8a48f09ac3174e87887e3a1a74bc69f1d2d3e062008f80a48b37242f04ad38ce62b4a5e0d24517820fcc61e524587d20ffc5e252438d3a363a920c5850cfd48fe34c868d1871375e1a98dd6834b0d440d241ef8b9607ba91ec3670da93ff606084871ff948ee1729228a47315941bd81be83bf16cc0ef523780be022274ac5d51d2948d61b4905f233542ae8559020a467153c26252318ac63fda1dcc5570989077e0ef83b8a38b004c8e250a7869a47cc1d04dd78d861ad2195c54f1bad0a5e1aa832b052d3c8e85386150d3e3c8a917d1b11dfa06ca4ecc9d9071d3fc613b82f51fe148b61e88476a45715ac36652278bb60f6a910c33905d63b2290bc60f0cb21ae290ac6cd0b91484e1a1819ca3ab0d748ea51bf8a9646fa838c55b20e10ede02a83b6a15f00a4857461f831e187a494c2fb125145fe085917ea423153c87850a38686428a272c06d09c91cde0198736a08b154c822502d868240b226cc37509b13d9619e8f64a40f0aac70982a8a40b14144d94f659e5a067a419c1091ec9207e40f864b106538c671887a8a2531184894520186b21ae2855d0ab0f9147ce1918319055547c61b486d4a3db006400580b6a3bf10fc64d51db81de04a28ebc5610d71474e1b483e2a3a3024c19a4f1789423c5a884c1912211457e8af8390a3930ec42ce85930d0213ca8dac33d033d467629e853b16c5466e19f91ee9ecb12947b251938a1e204a877c14f235918762b0842b011a43ba2d7c5bb0b5e18728c2c5b9079935d66e9920893ef150429e853b13ed296e27d850514b5118e2ae846284f709e4197827b1ae9459e1ab9167055a0aac0e5915ea303131c264865f079545860e581cd0435456e180811d1b6d26ae05189aa9e2f09e478b4f6584f23d928a5ce6f2295455629f85410a7a27f28a5c4c7054e13123a9c7532165089e1aa8226a28f14fc2a0853b140945167a782aaa28316f41e351298b7a44a2778c3551de1449e6598d1f01b23252891c513224526c605280a11361448e27d850513352dae27d850516d544360a484eaa217019403391aca1d702fc43f4a598a7e14f452c50e38a7e14f45b450df86ae063c862ce27228e0cd2855c7670add40f62c885850cc140a60e581d12051252e2898505129540ae2828a5e83b30cfc0ec8fb6a053167c2c6910a9c2b436c19f8e149ffb0d9c2b78705036926162898984973314fc29e853b17313f862828a50930b14144c24f53a402458236ec6dd071d3cde00891269e3b004c003812e9c2f3ef470b92089d930da48144eb18b3a162c3334eada0fa40ac81946a98c9e1aa2752c49d21e507e60a581f905ad3a6e0d486669ca3170c3314e238ab63ff20b8c02b02e1386e2ad81aa964b2af459285a098f731ec8f64e05815a044c0d24281859a0a02701c0391d4935de0049212998f002400380cc98f7006400980ca98ef383c8918536964b3a6c00e80ca8c7f006c066428181e218fc1404479818611e2583d063020e331c847495b8ab213120d3c55f0226069a494c14112b51e463c88f788f270bf481e4743829a017c0c346718c922c92300c55b06b602b4875406b80d6397a0ebc5671de901d6583807500e6075a13ac38504dd075e1758b3480eb09d403a8ff903ad0a5619c829480eb2c1c1c2838f0e8a372c6e8836904de01d4532894f209243a40d980bd0c4219b433a813314022d5203ac38f0e8a372c03a8369071e1d146e59001212e2eba13acb0704ea0e3c3a28dcb04ce31ea13acb07070a09bc128838f0e8e1ecc39887451b9601cc5438369166a24a44968bb51576380c72186050c0214647dc902104ea2d543388d2b03e61e4c3a182fb042608543cd8d7722aa31da6fec7452411069e05781a6998f42848a747938c0a180413a87928e87071c78e81ec84eb09d432387430e7531ee1b48fe115f92ec619c838c972b19946b74b79843e0d0436b44798c4e11e25b9cff904dd2db61ba90df20012d960048019025915a62b4853696af418c850812c969740cc83e835f0d36063c1bd91c30856418c17b863b04d609b47a94b3f86fa07cc1ba90e723020b4a59bc37705ee0e82587c7070e161b5c6ee827123e60962583cb7704d618bc33c8d6a95ff2ed49158aba8b930d742e44aef85d244cc7ef4ae986ce1a12570d19b0f292a861a18f3688d3155c2348aa108cd2b562e086668d530d0c3548e8c957b006c00a80ca86270c4c138920704b12ace00c8013019d2a861dd8494952f161c33146458c8a3f7a546c041024d190632084a5050125f670b897c948709fc169429384e60a4a506c3691c4527b68458682939b16542cd8628850f006400580b483af0a1c13381d6930f194c2a280fd0f6d0a1e1438a0a85870ce44be428783ae0a1c03982c31596) (ReplayFast.packedGroup 6 0x1fde3fb88d5802e24ba445c339111510ee6e88dcb1b7210ec810488b85d20e2a42ec3ad204219b427781331b722172108c33d0421003e00788d490ef148c294857a88e732e46a784731a791f561bb87d4905b0bc46d847d79a2e35a412b8cc2801f09b400747d585e23dd2163c2c70669003e0078017125e09ac28987d521121f5a353c58b0b3a0eac61e45998a0a23722c9cc9919f608e46a0401d8a7e15bc8fc8784801f20b4007835104d60c0c00b86c52386164c2cc859d0b162c944458cc4801f16fc1a886a7001e0074215856120ce02dc22d8eb10d7120b6353847d002e24bc930882c862f06341ba8316905b20b42b787870df6424443b52618a8220b245fcfb9117d497e3dd876711df14fc473c4870add1a9e92e86a711ce23ba353c6a724bb0eac1d6841d07560eb410b841e9fb70dcc31380c31fb5496e06091b29c4b38943d4525586d20bbc7b244cd87560ec408b84cc886f10e421b8c9e91eb0d9c90448139ae2357c3438d6e8043204c01088f4a47b0d941c651df9a5e477c6a651c981f646fa390ce19036901762ea805d0e41455e1b3896691cf239c1d683ab1a5e34f41f58d4aa223150419e923ca21b1d943c44fdd9fba1e1a809c2f107413e2e33191070cc138861d685670292425c8e447b7833a1bec3a382108e9b0bac326833f1c861edc3de830d0e9936be70090ac9b4b0d7c3314d9d86be06b2266c55b09993656325900c98a31b3403a470984e60b843844c458ce638848744c418ace443261ec4cb0cc630ee1d583b1126b1564263491784ee0bc41bb82d0887704cc33684ee875f122c2b74017875e005c21d44d98852120c26c446584ba43521d7c3ad0756119420f8217075d24362b184e8875f1c94477843b07560eb420e8017875e0ec434d8553002e21740c89012802f005c00e81af018203345eb890c9117217405f888a887710ec49a49118ac613aa44cc37b1f15206634d86c68e4b206439288991b291c966ce83ab075a226461f8819122e0fc462089110e49245e1f28d9d10320eac1d68c3b187a314448b481987ee0ff41f48d9d10320f941d683ab042e30fc6228c511b4d367640c83ab042e36741f483f11b4936761d683ab1b3a0ff46d750b78aca365e2aa85789b2b0eb41d590b71b2e100c6ca50b787e20fb46cf50138aca14da7d7c381211538c628e839098a3244424a481987560eb440c889912b70fcc20483ff1b2d241e1f483f11901077e01b81de91f70eac1d8895a9033162c2c983e5075a23ec1f4881891f7162c2c983e507560eb463e83f10bde320240fc3fd190920661fe85ef190910fe3258d60887712b421d8555105910ee21f843b0b32164c7538629103e16642c98629075a350c2388819196d207e237846d103232fa21dc3ad1a7a15dc2b1843b1aa6134c4904819802e455a21fc43f08cb23ec477443f891a241c35084ad11f6206424685990b16185440f847d08ca164c1d6843f0c0e21dc41685550c5224345fe8c0908e6189c44580e304d21bb446a8749233524362cc85930c520eb400b83af0762007448885371a9235ac2b28473019a331240fcd65180e244240cc5990b16003c1d5801d031e2fd4409881f091a02d440c861517a210fc602481f831e14ac2c5859d0cd6207c3308c0c91f70eb41d588fb18a242dc4864c51875a2ff41f58899180524364868911122f0eb444c8c5092230ebc1d885710ae614da486c8fb075a0fa46a448fb88ca0eb41d583ed1a5912b625683ad0756226447d8d2d07e234c247dc4ad07d212b444c83ad07fa34fa473c3ad0756239c69683ef1a61239e1f383f91a7d22661f286a78b26162c2f7465b84ee0d5480944b39c623ef2258c8a3236d12b625684b1122d12b625688988963196c01086a6857f09dc1788ff4804300842a6856f11ce12c444c83ab0f0e1bec3d984b323621d6c6fa90c101ee026c32185ff057e245a473c89911ce1e1c37d87b30eb610fc86048e7804215342b747f78a261fda258c0210a9a15bc44c83ab0f0e12cc25888fa9147028c7d748998042119492d86a10d891196232925b075615c42b98bf717ea383a353c54d0d42162c2ce83ab114601cc50e8e430cc624443dd84cb0e0203dc8d84465875634ba21dc5930b3a19fa010c021087508461b4838a8043121c23e83ab075a107420f81970d42162c010800f0b3a021c10c821108ca01cc4518663024e2874265891088cb11f40cb86a10b32162c010800f0b3a007432d81290cc20abc2328615016a1a9c47d8a1d113111962a884648d4f1a9c47348a380e6228a473c3ab11ce10f621e8d3291cf0eac64b48dd89f62432258c6fb0f6644448d8443ba4aa239c2a6925d11c212c43c3856f08fa10ec24088dc8d4f10e421b86a689671bec3d991b1096637d292ed2550a0a239a92ac65b11c2192c32d88e10d42162c2ce83ab1bea1eec38091b10cc2495232dc3ab0762153c32d84c72467190c07b91748cb70eac1d8923288cb0ebc1d5865b08ca17fc04d86a6895b12b42579174a4b70eac69d443b875e0eac1d88557098a478423286430bfe026c21d44b18f661bec1d58df52362190c07b84b10996238292cc5850b1e18627f8c65d1fe127b61a890ec8b573f9c4f640318b5600c2672d25919ca135c6a3525989aa134c6765257a4aa33442568cd4a4ab12c42578d36a00b)))) (q (q (q (ReplayFast.packedGroup 6 0x2d3c1af81a91b491c3e387826715ad1c3e3878b4d005a0c546188b408e1f094418a84f58c9209ba016c3150aaa376c27a802d0d8d146e1c08c28805b0c545a08ddb12fe146c01690e50ac62d4a28dcb4d062a2d0445d851b147630741c08c3715ad146e2148483062a2d046ed897f06d206345b68dd301821e545a98b091fca1c2c3878563220e19b436d8b4f08ee146c1e8849909d1376e18a8b4120d22c2419c855511760bac6e98a3b0aca15e43638c1d07022b5c6168e889ba70c544cb8b408ebb436c88287bc89eb25fc2bc85630a022d4a18ac4f516aa1d742df8b4f09ee2d4c2b1831489eb1d742df8b4f09ea28ec6e2c53b1b7347dc38288e68ebb25fc3ae851316a91d764bf875d09ea28ec3618b5916da2d4c2b1850d169e441c24e8b0921e61ec47218549005a2d323aecdb90eba0c0c4bf475d89ea0d442898b550aaa3e741c88a3b117603046628ea100ce308402f80691a3233bc63a8d49026e01dc3ae4db986a20e841bc8ad704da422454744d9831a136227ac8bb188e13d45aa4c4786a215547cd8c47072113d627a8da58a2625fa6a0cdd92356238227ac351035243d45a784f516a532b61b482ef18a740046e28210988f48e461090f6987b0cfc805838c84830d7c2b0812104811ede19e87b6987703dc37d91b09857132485d84c4805b25fc2aa8577091a2d1403b8649151e11f48448ad718562c2418a8c3b005a28ea61dc5550aee12345a2807708fa22ec1c0874f0ebe27b405e8b4105d21b72016c375005930ae4bf91070a162d3a18ac315185625fa18acb4f0aaa15dc18a8b4d091a14245a24c398182276218ac555187641a4584818f0aee15e42148c39151e0d043dc8b590d360d7c36190a10856418c0d48b41089a03dc5a783690a6e0bac327854309320e243a287470e7e1cc418a8294987341a458488bb11aa30e47ed8ad6987330e451d899704d22d024cbc339132e47da61dc47d0aed30e62b2874e986f2d341b48ffb06121cba618c36916aa14f42458c2f8c4e0f8a616d1eb0e8930ae2868b4e985315943af800f037d309e37d87b31c1646c2612c02900a6431c0f84c23810601f40114c21811a01040074c1f9bb20c640d54c1d8aa615941af83911f3642843af81bf011a003a5f0c0f905d244cc0cc4bdb9aa6330c06d8c72800b46c4002875a979b0304214848321b12f062b18f3e977f011489483cf0b821ae25a1c5f5012210ca007c00f1bb527b600789ec960f003c8af4ad5801e459a113c00f044d25f600790c4925f003c86f4927801e486a0a2c00f028924860078b0691f7003c7e648e5801e453a115c00f0455238600790ec91ab003c80348bf801e427a458c00f1ca5195e00786569143003c72a4225801e089242ec00f17c104c600781308b43003c2d04023801e008a1fdc3fb23c9215e2e580530052215c0f8885d05ce01e242ec5a71eba1b9242bc0530b4e00a438e871f1cda0b640ee82ed00f1214e1258eb2909339842c7843290831b1403a482580c63cea400d0c91ebd1fde01f83c884b7096c5f44713a49a2fa22ebc69d0a5214bc167923e89e33eb4275405580aa1a9c85c40559806085c02a425b97e20a3c607424996722a143038b2680ab300c3538055177e493434e832106521a6c197820504922f3438d8ded055217642ed8e1305a62f045a142498d2e2efa02acc030d4e0814926805504b6175c1248c2884b7493460e8c1f06620ca4197840507fe0fcc67e8c21184a3dcc74b85b90e26096c5ed8265184e0b4c6158257057a21f2124d24d183a014c60f85330a52148c29784f1184216e41248c231d3a493c6154249a49a307460f8329065e1c4c12d82d318560af4458405598061a9c10280290fee175c02a87131002209461c8249186120963488bf0900330dc6178c5321663a44785471386520cbc1f082d1248501565f8802900aa311c61682499eee1c4c85940558052015485786e50dc639b47428f77049230bc9278c528baf300c60d86a70d3637b436385d704d63f023fbc7f707e62ff23fbcc031e0e0ffc5fb472580523d640e282511cf51a9e8668c1a899b189c57d44ad8bb219fa228c03b00c205e4044443ba0b23fb458f43b186ce0cf42a0915d033d0eb60d684c7099201142e0845107950eae6568dd3197500868948ad50d71005e31b8a42801f005c49784ad001e1fdc1d683ab0762133439288490a0a10ec47086f91c4600848c986a701ee36ea010c4cd0762005c49787f70756388c08e8725187600822ccc7351b9e32ea2c5c2f51ed51336266801709f624ba266c017125e0ec428788e48763003c00b892f076237343e490210b1613ec49043b1899a47dc00b892f0a76150425687f707560ec442990711001162e00787f7075a19b42778133029e162c6dc8dcd0f9222fa2c5c4ad0cea2102266c017125e003c256925d08fa15bc3c28dd11b9621740078017125e497423e856f0f0a372c810878f0dbe37443fb83ab076213346dc859909ae41c4412869104211336256867310ad12b646a84ad099a1fdc1d683b109f6310441244cd899a162a256c58b0322003c19e84ad09f6249c34d855911f630ec707865d01ee159c450897d1b75249e3fb83ad0762310449348dd867a48ea2cec37f028e0bd47ba458b802e24bc3fb8e210b31133688387f70b1616740d48da50999) (ReplayFast.packedGroup 6 0xbdc17d81ed002a09bc1be80cd03963414006801b0166073c607818f03a20cd40d08cd5006609440e68d15016e330402c8215042607ac6ad8c710e3a169c6e48e6d0fe6434406d8d51042a11646ad84011a6d08d6006801b056a00bc17982f705f607b4059818f046905a6006801b056a00bc17982f705f607b4059818f02d208d634d835f03ab1794713416985e60bec11a8643001a006c15a802f03da02cc05b855f070e05a4455864b1136145444983bb0a02131424e889e82d30bcc17d82350c86063c17b81cb056a0d04326864f11ae2464109821504ea0ed471381a103aa3b646658cff02d21a1c66f82c91a0d075621a81cd03aa0a4462e8ccd19a6014c03b85cb11e207c41dd871d21a633421dac693180509d61bf837d10be2b5c44641ed83da10ac13a438790ca193443c42758b1a167c3318ca3042a1a4c64e42358fb219343fc41ed839a324c006801f024e323410a8213193a31542e5805303e21c7c16c8ef6813f063c710402f84ea0c5c13a81ed035e2af401780a1014a027c04d800d002a0e1c659912701ae02fc6318883100a08d471c8088870f09d417b826e846b08d405080a5110620142468386846b072c19b823517d22f9c7134387831e026c2158593070e148c70741ed84ea00bc05080a5013e026c00a801b076a033c20a8191212e44ac3af851d0a52389c19b8593100a07b40618cb28b27026c215872d070f0e1c844887e870f005400d80cf039a07441b483870e8a372c35e866d05a61b2466282130983035c63a4415a11220e21dac31906fe1ff435b884a84eb0df42cd8595039a073c00a801b04ea0334314826484eb0df4017809f0322425c13588f71c4e0cdc4688ec9123907b641082f705e6202c065d221100d0146050809b085620a2017c09f005e0bcc17b886510d20ce40288ae91069014684b922110e100be04f802f10c601441bf8835157a02fc6594051805e027c5f78bf11c4e09bc1ce8d2a805f072c04f8cf7005e07346858bef17e2166c2ca858d0b3e074415a825106fa439c11582d300a21c7473681db1d06348c2d88d270d62185a028c5d103da07ac68e85cb00a20f84690841518c5027e2cd85950b1a167c0e881cb05ba027c065827506fa09ac434861705d61a6c432835904560aac3558c1884eb027c16e81cd03a209d441a909706fe3cc416942758396027c43180bf035e2af46578bd717b232ec38386fb04ea21a41bb8e2706a60d441a688791006219414691b081970b740e681d1019618fc16940cb813e0b7406585950b3e19fc33681cd03a2437441a814f1d8247ec43140cb813e1f4c16e809b0b1a003400f859f03a2072c065837705da21941a6879305520aac26080f70c8606ac401812922ea453443c40cb8fa60bbc434409f85ba07340e882b5019618fc16982d1101e072c3da809f0136003400a83b501120f842c98751047231843f9807711d51d4616e8595039a072c6808d130ba21c747368f771ac237b48b043b5839e23dc0e881cb0c0a0ed419a460597ce08e460243b587ca0284052809b039a00540e5801b1aae1f8c414835706a2225c1dd81fd0b2633ec11c8cf5195e33e43c18d330c0a1d441da4d338ff222ac17488d699f7073400a81cb0036340465e8d131a661e0c3a88f28912f003400f855f0f4d1f8e40a87e306ae0d4444b82e91189203e065863f0f6a02842cd858d002a23dc30b8d572346389a3dac0a101ae203c2cd858d039e074447b83351aae185c0e58cfb0472318410b87b49aaf0d641af8353100e37e4174880a99f731b410b86991aad23de2cd858d03961a6c5f486170472301a407c191031e19a606087fc862f0ddc13740cb81420b740e681d121ba19a43fe80cb062e3b0416b88050cda47ea18bc0a1039a074486e87fd039604cc0a78821062e0aa408e86d789ee206a31fc3770bcb0df4137431781420d34405823186ce35d40d940cb8cd2028416e81cd03a2437440380cb010e203c118814f09fa2082118c3410ffa0b740e681d103963b0455e8805017e087c6578285062d032e16e8187013e19a405088070196073416e834103a243742cd81330bca08e411882850c7e31c4636921f0d5631d231fc7fd01ae06c438387fd031a166c2c6863f17b22f5c6608cbd0dae185c1b086b11c4d18fe00a863e8bcb00540e5801b1cf5032e0e581cd05ba086c0e890dd02ce005400d828f19ea318406b80dd195e33f40658f7304a2179467d46698136411c83b842b0cd223dc72ac8ab0c9e246247bc09b20ee411c16e81cd03a2437405280150396006c72a88f71c7239ee63080d7019a32ba47bc8970ca623da71cc1cd03a2157c71c81ab02f20c641684e55851e394e325889a8cd3026c823858d0b3e10ac83b86690b36072c68282390c2e3582710c3771c1f0d44713468586721a12705c37d04c937e63e680a10fa5376e32e8f669b6307cc6d84d8d8d221a246c646f18ad63e244cc40e581ca1bc42b74c7d920e31f21b6c6f9237d0b1e0088007016909161bd8565235648e487b81910d360d4c82186c307420914163413982720b8433b836d1bf1374e85f81b29b4b047419542ad84ee0bd41564c378a96028c7b24c3189fa07025acc5450e452b5e1b391ca951f0e043af470f8f2a121c8d04315862a2d043878a8f067600b45aa848706d21b5429f853b16b2)) (q (ReplayFast.packedGroup 6 0x72c0948661109e0ac48b7831905b604d236bc0cb0bca0c5c20a86d705ba0da4108880f0e8e1bec3db866d0f261cac48c47b785ba1d448808355053e0a84195886c8daf425c36b47538c861f6220ac2dd01960da482f821084b7198c093832b0ea6096c48c85470f6d0c5e2f280cb0b2a167c20a831705ea1ff42a7849d023a131c340854f10fe2f023fec5e5082a032c18b82f50ffa0b7419e858d0b3e198440189190a9a0e2c3a386fb033a03dc4108dbf10d9200e2c6859f0cc2179420a80cb062e0bd43fe82dd067a151c1c587470df6067407b8821100636fc43c48038196179420a831705ba0bd470a87fd86c2422c401431785ba16342cf8663062e1dcc19e87fd123220e41b083672116213a3fec33d0ffa22ac74686a90df60c347c147fd867a20e450e836106ce422c41d43178ac6153c7eb832b02f63fdc18b866a882b1ff42f2858d0b3e198c2b18595001a007c4328217031204bc20a8fd71dbe19aa432c58d0b3e198c3c6482f85d60b9444747e38df61f8a3fec5e501960cf40e687fd063243bc845880310ca20bc42f4865839a17943fe831921de422c40180cb039620562a6833d071a20540ec482f871a1d143c9916c904f220c05f884a8ea71d4c412c25b22e920860e881cb1e31206e1798db0902b190c3a38c3b055d201639a88868fa70aac91982a88ea30da419e81d10396153441c913f0f6d1796065875106d2167c2ca867f039a07443e982dd05d60b5c16981330bca0c641bf87fd1076227c8008dcf22dd1ff60e881cb10e11f4e1b487d318a6248a3e9c369067a072c2a687d310721edc321864d01ee227c17982ae8fa70cf4764475181960da43e982110e8a372c3a847d385ca230445c87cd8ce648d23a8d0011f7222e236bc6750fb5075e2a88ea6819720bc19f80cb0f9a0bbc0eb8ec91041075e1b486d7105e032c3e682ef067e158c3a8849d07161d146e590f30ffa1f4c0ad8fab03ad1f4e41780cb0f9a0cfc1b482ef07161d146e58fb910111d461b480cb0f9a0bbc3e946d781961f342898826819720bc065880905ca1b5c410833f1d911b5e065880905ca20bc1b1833f0dae04cc0a48dd30ff91b5e41780cb0ea2209c29f86d710122054321864b103604742ca8805099620940c048158a7e0b94403c36320191d4641785950b1a00542cf85630ea215142a4888d10362054331811d093a3fdc9118e608ea3158c065880905ca20bc1b185950b1a167c36b87510cc21a0477a47519b4a365440d46d781962024172882f06c6201c3a8900c819720bc2c6859f019620840a786d70ffa0d9c43d8663100e0bac3a88865104e4034446c5630a72151440d8ff71fae21fe18b8ee690f707340e881cb05ea46b418c88718552047481448658a7e0cfc1758daf1c851b5e06590971041032e36b82f501951b5e26885950b1a00542cf86d70cc6201c17587511c9a35fc269867f1b211b5e26886d70b2a07342cf81d10396047415483190cfe0b4a431c66b0a9e3ed2148c291061a261a41fcea50e8920e68f3838a901f0cf479691ce900b16542cf868109dd200e1b38363107d1f8e8d887d981ee0caa09ad0ad0e8a1d1c6e886fb02691f4e40d8e15105d04d68e7813511691a1e05081988c7f14fc0ec425b84b61a1c3f3425b84b618fc44d47b58ac236720dbc627018a06da3c9c67511811dce72a87538c9a394a3a8c64d105d1ade453864d12611ac61bd83531c4d1a1e3ec81010f99047e2cd858d039e072c08f8615049d18fe07c881a8bcb073400a801f03a205848ff81628b27154471a44d98266233213acd091a560a3413a4415801a007c2a78555025d0fd643987a912050e1e05f8886862f165400a8e7685930da4148cfeb1c02222a13ac28f22e9096e07d80fd100d08d624685748463003400d80b30b92047a0f6c54309b107561a189c282d312342be4059831e1a6c1af8e26805f01640b4802f0c86085c3c6402f80b207340e8802f05a23b0418b402f8396073402c8169005e0ad40ea8c911926325462a85b1051e00a40ee87110e2e1c3416c85d11e16326465283e103d70f9485941d580b205a4321800d002a006c0598ad5114e072c006801b0166075432181eb04de096c04f41eb8c9a063c2ca858d0b3e07440e5837d04d6235c1758bf119ee08ac14881a1199d07560c7869b06be027c0ea41698c7e00bc006801b02d207ac0598bd1039e167c2c68bd300b207440e682d1066a1dcc64a8c93039632440f68c8d051a05d411881890d32085c64e42318fb21f343e9865d22a61fe20f6c4a9054a130c76b8c9702f200dc2d98c5507fe1d4c78241eb839a01640e882d30b1a167c0f5869b1f1507ae0c7858d001a073c00a81d1003624bc19a835f1d8d05a600d800d00b200540178ca301662b54607809f1a4e05a40f5837d157a33040f682eb21d6210a0f6c83b017e21ea0f5c1690036003400a8ad5181e027c0e58d051a4e30340e681cf03a20b4419a8133034233541468865112208c441d41698036003400a8ad5181e027c0e58d051a4e30340e681cf03a20dfc86e833503423354146889105de1f6202cc58d039a167c15a82f302d208d43318d1500b2425c10a82131ab631c42e5805303e21c343cc81cd1a2a166c2ca858d002a393430b8d451ac20fd42d140598b1a167c17982350cc605a400d82b5005e) (ReplayFast.packedGroup 6 0x19e11b80671a2e08842034237846e101e1078d06846f335c11b828d840a345a11bc2371a8e3dcc0f78d52846f085c639803303de354c3c58ca502e60fcc029807921521b8c6b1878300121b9a110c21718e600a4032806919da1d646a341ef80b6357410b8c73080a016c6ae821718e6085469481770052014c03c86e50dc639b43868f771ada088466b8e13081a351c3c186ad011a07ba110c05b1aba0854694821718e600a4029817700f21b94736828d03ba16042d687ab1ac609447838d4708da1f8a0f7c25108da32946b490a90c5a358a02dc7fd194a07bc639840300be01142e585a70bd21e6c3cc8e6d0e1a3dbc6a3840f0112084c6948d8300b61f9a0f7c7fd194a02341108d630b4e02f46088029080e168c0f7879b0f320944736870d038a077411b82331e3e11b46a380691d691ff63ed80dd18e51fe634a8d6c8fcf335c0bc8cec8fc718b46b447df8d2635b23edc2130fb31a6469444458c0e11123e7c48d23c11ede1af91d68f270be4341400b8016001c0b1477387e6241a3a8c54f205d016602c8c1c8daf0ddc41646d58a9e3f5a342c3591fe119462ae92168c5716dc7634453862a279a227c45316850dae1b5844e8bcb46ac70845d38d364662189c30d0625160e7ad88fa88c70d4c822432d86ae2c1a13dc32d04f50b061b98dde83c70c040f1423185d61a120e8c11706ce1ed404d870e833f0d9c90491f90e8905ee1af91252065007e25084c6802b167c2ca867f1ae2073468c8015003e0e041be816519de0b0433988b881cf27346b583970d8e00b601685d301ce01641af802d090e160c11840e79052118c0e7869b0ca217941c081d103220cd41ae802f066e18ac2a0817b01ce067c37d86698f0e239a073c54101ce121c1b186d48bcb20a4334862b0bca0ec442c45e58cd218ac0e781cb0136028c05086b10bca212a358c33d06ce44441c680d922b119a623188d08bcb20d41ae85e48ca3118c0168651242a09ba328c8290c56118c20a88d10c8f150419e91f08c5700b42e9c5950b3e16342cd91488a57121c8f844738a8236fa118c42b0b3616341188ff9224a1862231c26b08c621642318473110e2af405f8397198911ce2318abd06a61a6c713809f17ad08c68198230870f0b741c74383905e0e3a14fc829212221ca0bdc80b210a21a2073c8090142219a04fc38710b101461a1845c805b027c028805901ce00b41c0837d053e0d84323838e805b005400d80cf0b3e01440bd859500b20dfc340859b0c56073401687d7110d05ee04f80e70fe60bbc42c838713b1039e04f838500a20d7c02c852b01ce0e048ea826e81cf027c028835f0a56039c02c83850706475401740e780a201641be809f00a241a4417835f035201641b0817b0672039c80488b482f7299c44740e7813e0144834859f06be14ac2a986b90bfe418c215809b0352008402c83610c9e0ce4834882f0b3e165434080f7039a072c6938d371ada341468a838b02fa05ec2d985d30e8e31c467582c1205a309204fc09f0d86234204fc05106be41f4295809f00b2039c1c08b7281cf027c3ef805100b2210c073809f16e6014204fc05106be016434d859b0b2a167c04f846306f21a043158abd08e514ae2c6859f20d23a6a073c37d020a22ba066c33d17c1014602880e70a560334361847186a62cda066c015003603344e68651039e072c017882906ba093c30984708ca307340e78e0a88e3005400d80cd0ca232240518471118919464e681cd104e028c6498ca104ae221a295c59f0b2a1a044e680150036014406681cd039e14ac132836106f22344414833d071a191e3a28dd10f2a2162295c9cd002a006c02880cd0d3611c446886c306a611ce0e68c19198a35c46b58d191c4e095c1c991af10f911c61b48829067a0e343a28dcb100901462b2855300a215da231c1910d361ac2028c47d0aca064407385530d36073c0e885790d86118c028835d1c3a0cd4414836111a20cf41c687470df6463c48140518d8606441378a8f070202f4468802f0d36389c1ac833706d20e343a486ed01c601444178a6710cd118e0c8869b039e07440e586ab0d5e093c6f3833481cf154c34d85950b1a00340e7801503a2006c04d80b3046202d41ae86c308e2118c23e81c1091a17bc730895b187e0cd41b088d101ce1bb4414874912cd118e118800d003602d405986130d36154c361835d08e215dc293857108c511c64e6800d003602d42ca81cf002a167c0e884590c8e14ac2b28563066a0334468867f06c211c400a85951c9a11ca238c0150b2a393400d80cd08e2330c65b84d3123911c6334833d071a1d146e584710d7d191e006801b016a11642bb402d8cea00b22f2c613049d160e1cb86cc882b122c4814317997602fc70c42db817e2762150c5531d4d096e0e681cf03a22fac68c8bed1ef904d632886470b0504a61b48e148197032c094893104b604d214fc2ef05ca1f6a12dc1cb06d2205209ac931062e1794065858d001a007c2cf8663024e0cac3b9882482530b7418b85e501961634006801f0b3e096c06585e5062e0b7419e86d702521fe43e78367215a385441c87470fce190c3f1412986d2032c2f28415067a0b741c587450dae19b42b18129093a43cc42f8751053e0a84195412981960cf41c587451ba2203c18b858d039a003400f859f03a2))) (q (q (ReplayFast.packedGroup 6 0x6c137802f117623441b180cb031e24c43638c1b05ca385471389132072005200dc0cb0b3616342cf81cb06ae0d6c45386b70cc6185c0178873181634146b088bb04660e0c1b18052801b00b42c6800d0b3e006c037834d06a20d3c35b8663105202cc43980a1194501be016859b0b2a16342cf80e703220c9c08f8269164a027c037411f831e166c2c6800d0396006c30b80b310e618145e840e781ce389c0dc811f117609b401741b9873e306a08fc2b5039a2fb42ca859f17e20af43408c1481cf166c2ca858d039a167c1c9837706f60de407388bb164a216404f8887031a32ec6588cb304a60daa06ec02d0b3616340e680dd11a2047c0dc818f06a2192430b802f10e622ec12d81c51c4e0e5c1c9837b1a5646bc42c82bb1dd507161b78713176e306c6038233073e2fc415e82b71d5d06e606e88d1037209b4414800d003602cc43980a117a22f4c7138397194d06e6414818b01ba2344016859b0b1a073400681cb00360e641a6834f114e185c059802f10e60a7c45d80a10df209cc64f8c91192a324c11982b90e75047e20a858d005a166c30a89310a7e073c0e5811f06a2096c2b787870f121ecc37683f504d2093c443809b01c60dcc12b83e2823f240c4988829096621cc1a7811e81bb00b4498853f0a5501e63b388e680df2f5c5ec8e2680b7403c874405384e61b82027ccc50982329a018c55d0d7100ae0368e4c804b00c46ae80251a720ff4018802b004a016c21080dc805700c46ae802b0fce1f62015c0251a72016c639802b00623574027871d0e3e372416c84010d321434694805300f1013e0188d5d00b631cc3498d6d009e330c034806f038a32947c8816702ee05b40b98d2919da335c02982a3040203ac68b8f5903e2094415a80cf01a239e400481b909be04b48528ed6838b016c63980311aba3cac75a8e871a2d01be0128d39006201bc6ae404f806235740128d3900b631cc3498d6d038a1004254804f00df0b64037404f80b631cc0188d5d004a34e40278ef319ae035c7c08ca502ce05dc0b680411a523be467641c580b631cc0188d5d004a34e402787570dd21b647c081771a5235c41058201073e341c3928d1682e338c40df40dd806235743ec81c71a8e03740ed80251a7200c46ae85a500b631cc0b88dc9038a358c2f487990e1a00ac8678435080212a4736820b1a0e3db40ee822f0c0e0a0c1008b91092e345c2318724838b07ac6b680311aba009469c805b18e600ac0b88dc9219e10d420084a9038a35c20f5c05b18e6009469c924502e1076e01881db1ab9037606e8d7083b7172c3c140dd80b631cc0128d390062357401581711b92433c6a98439194a39fc6b184350802036c66180dd2492341a06ece6d004a34e40188d5d0b4a07743278d6d0d5603720e3c0311aba009469c805b076e31ca0e2c6ab1e0505c638e86e500b631cc0128d39006235742d286930d3235b46948d710fce0e7c0298f811002059c66b82a304020c1468b82b503e1014e02987aa81bb37247368f2921ae3db421a84a9045e16ba037c79d1a19019e2cb861880b7168c018c46d006208546944031880e081468b8053004a34e40158c110b66016c0b88cd700ce1b943718dc91cda1c347428f2921ae3db40ee8f770a860a14145806f1aa600c47b98d470d5a174474a821f0572126c2148f34806335b42db822f004a34e4794843521ae3a1438682051a2e16cc0e383a31822330c06e8f091ac600c41198603194a47047358d470baa1ab474a86d104aa126c3a0863481bb345c6b487d70b9d01be0128d391e5210d406e83fb194a358c02088530b01019e1028d17004a34e402d802b2165016e01283ff1a71009602d8d5d004a11b202dc06f1a8e0094639862d0832354c3cd80671a0e0094639862d0832354c02d82031a2d019e316802518e6019c3498d6d09863d3c84c82a70c92021c095406f804a31cc78d85a2804b01bc6838025041e3572037c0251aba07146a3840d00de345c0ed82211cd1076e6618025046e35720e2c0251aba0a3403380251aba0fcc0e280290b7201246098c150eb2175467681eb1aa61e2c20b86e7089632941e68d63097e16b40ed823921521c4461281670e1a0ad406b86ad198609440dc8c7a83d700a40f541c58052019c0128d5d0b72012473983cb1a8e105c6a981c51a2e07ae3ac8ced08de330c03281ee838b019c0128d5d009239cc6a38f4f1ada012c1038d28809716c401490af051e3e32012c0250e6e345a012c0250fb6012c371870d1eb209443728e6d004a00a40e2822f1ae20e7c137404b80a618b41f2807100ce012c683802900f2059c2d3816d19da1f7c07580490776116422a87a71a1d012e10580258c5a0f940338d2910ae341c0258025194a091c84c87f88097019c371870d1e221a546768d6d01d63d3c84c86490095009601281ea8fbf3d3c3ef47378d321ff2316c0671c261f7a2d3cd5300b62f6a033c7e31a521f6c0338d5d0fc634a43f3862d18e6335c0138c110b4e200c68b80531dee1cdc37286e3026639b4386818103ba07c414182b5060a0e7c6b848038fc61ff61008d288fcf172c3d547e380ce1a646ae47db8416341a3d5c2011a2d1e6e2378cc28f07395c68b462d80ce168e3ed8d5c8b03036c661406780ce11b610b8c7280cf019c661823780e2035c652878b17b5) (ReplayFast.packedGroup 6 0x161400383ca888b0f2c36a443983ae23b421c85a70b2a20ac81885150fe910e62d381d70b9e11141b4847f08fa16cc2a484390912211a23fcee903ae11fc2a484c10ba6238a260c50109821f42222c5cf0b4e0da42d090771cb2026c222847f0b6711f42f4447f83ae23cc77484fd124911160eb83a30b66211c41b847f088916ce2a481d707460ea41d3818d0e7a1ddc3dd87650f52110c23f886a8b43075c30285a10b6518163ff8831031a0e9c1d485490e7a1d2c8cd45a18a921682301d1f70fa112262e7848906d2145420a87d08bd3105443045d586ce10522e9c4fd0a2a1fb22e8d08d02923bd424e82b389d6178c15945cf8aca169c0eb87150cd516ce2d988f284af0d6c6e080a9072202b412b45b38b2a20c22d3c5a70b6614240eb85cf03ae159467088b306d20e9c27b82e511c630dc845881107023d14440847d1fb516ce2d381d711be0e9c2448fdb110a145427e83810fd2422c48545a7922a169c2d945cf8a1214343f045a7874e0ea42d3818d0a861cfc3a281d70a12143416185cb8fc241a444a45a783ae169a2d9c5b30316150c1d483a70e7e1be48c745b38a860ea41d387ff031a1c8c2cd45a78a12211a2cac4890b290ad632682eb0a92403204fc2b5013d169634180248b1b00bc229441581821632188c03f00c60222150cee71d8615f20ebc311074e075c23e848d0b4a24142ca882b054224cc02c83811fb62222150c595105615941d38fdb0f72222443a8381151e06fc2aa835b1b8200341c841d7882a216c20a85a703ae0a844308f451061075e0eb85a48b5b0f0484d41d785420c442d385ad03ae24222d6c0a30a96463c37d874724aa23743fd8fe71185027e341809e8b4f0c4435083851da116860c5838b86d20cfc1d483a70e7e1c8c3a287b10f860e2c35285838d164082231c6fb236d0c462d385a10b5a24cc188818b0696160c2d285650cd62452188c415062215242a285b30ffe213423188508b67091c2b2866b10390c461d483a706221cfc39e87b10f9216cc18385ca86230c4418585b30f62372c2e5c59f082a1ffc2aa8ee7200221522d9c4150b661ffc7218fd1107a441c42845b3848e15943358fd1103916b62d385a1082a236442285ad1e8a20322d6c5a107460ea41d3818b0a9a1cfc3b085b3118e120c2d645b3882a075c422457b8aca15542bd45ad8146110a2d3c8d30b46169620a885a8b43105423e848d0b41168e361855321e11686469890507460e941d3885b21ee167c05e854b0146110c3b087a308ed167e123882a8b2b0e8c1d3918f0a96228a2c6c3a5074e37a40da44db87520e9433984da882b10542c686c306ea030446985990f2a3f944448dd10cda19d43a288bd05860df440d88a88a370bbc108446f9ee2110a22ac18d07520e9c2374415882a24ca21bc1230655105620a851b086e15541c284550a02247a22ac5631dce160423e8455120910de21b882a8a3710542cf8367067e16540b791890a35167e21b880d031a166c1db8549118e167c5b688ca8b3f1234059459b8e0e47da2cac36705de374a28dc33f215910de0c683a9074e153439f87230df21c1c8d8816b22dd08d62a88234882b24cc28d84150aa212347738436896b0e8c1d483a70a8a192c25a44638c921604293848d220e0eec88e893f10c510de92d891e882b10542418904882b06341d483a708aa231c3f28463086e10545ac876c88ab06341d183a9074e152439f87610886026c4698f9d08a9146e28d858d8afa0e8c1d28d49081634ea2c1c3a9074e151439f92028b03154472d451b870a1b1a260c18d07520e9c39f87230f621f0c7db868921d1125e48a8117105511be71681b288db0d9c19e8ae088c716fc22ac439087b15342a48816887306341d483a70eee1b6c21bc3a5074e030423b4415831a0ea41d283a711f215240608f9f0eed101e2b38ff688030d34749425f84be09921fdc0c30182289a1fac2d90a2e3f6a1f1c549075d0ede1d383a90e450e6619e91ee8707182c0dc42e785ca0b9c170896e80df154c35c405b80b601ba1b5c565044206fa1a4c53f1c5d047e01b811e865b1a84141864d0cca349a193c369067e14fc1c586910d2e3f1c81042d986e6121c61742bd8a7a0eba15dc6cf1aa90ae61af861c856f0cec8f8429f80e62c6a093c023024e04b40548e1a851f0d6c0d5428d864638aa145c4d31a850a16142828b127204044c5428b81f203f44f9428593aa25c407d8b16801b0034610425b801a308a12bc00d0a3509560068c2884a700346a04247801a311a007c00d001d08e600689ec846f00341964233801a31da110c00d124d05160068144841700344904207801a160a102c00d11c907c600685d283df003447041eb801a42f20edc00d117d073e00688b0839b003432b41cb801a22820e3c00d11a90716006885c8263003409841b9801a1682011c00d0045047e86b85b31ec1039e28e81be81bb0ce48f840cb86e63782059c5551dcd027e33b802480df10dc64b405ba3be10dc21e40539b96374402d81b2805f19d4012402d890e355200dc673004900567e39018801b00b4498800d06120cfc1a5834911a220a443982690c92221c3978902801b00b449880dd1256003446880cb0aaa006c1c880f7002a192448185490e9a229c83491070fe61d744894015805a0374495800d11a2)) (q (ReplayFast.packedGroup 6 0x118e504841515f6118c53181910aca0dec87b923922c618bc266912b181232840498f370146100431a446399761c1c2318b9c8c171a3c3058b748d73105c26246b782da33ba358c94f1f2a0382356ce19129d1a962cc8a408d1f10541238b748c5b0d5c2b644158c5a1a3c20a46998a9a3f7a347cbb30d1e0ef61de88ee8d2b14fc19f91f08d1f18b45ba42b1a49a0ac2345c2051b7919de8bb8e0902c519a631784cd1ad514ae19f852a8c5b18b442045cb8b9611e2316c26b0c5907be06481ee8caf08ec599462d8a2625943168bb2857f282415f8b528c6b08ec591462d8a7e0b6230ec48b1739185e55c908915f50fd624383f48c2b0d9c8c4888a803b121c00e43b18d620ec22fac5f515f1182e13585e8874f0bc41d345f58b3229822f4ca630b322bea2e9c375031a32ec05f821f1fca19b4587459f8cea28da2cdcde700b1098e13b82628adb15547cd839100820dae1bf836b011a1d7a25ac2ef101d12261aa81e104ee1f4a240d063020e10ac8508455837602ac0a2444986d20cec7fd43dd8902189c8e943bd88920c9a1dbc78f07531b7c16143a7869a09dc7fa838a874b09dc1798b3e87470cfc8d240ffa2de03fc4a7413d8d0600ba07fc0010c9a015c11d863122ea1eec07480ff0e0204f43ad868f0ded0e2e38387c321d245bc33681330fa90a5e8b982971c0d075e1de909280030f74000854107520e9c84e8668834b17d472241a181f20bb4706400180020f72090c37b0ace12d444c405383420484301800d03de01a42034001800220aa001c339247500061c581d7071600040014021a412014c3a2400180020e2c49980210a7612242b681a507460e94831842b020e02bc1ec8d2d08b234f20d2c50f11bd0086000838b126600842cf83a3074a418c21590a1020e0694846808d004601a469641a5834a06341db859a804300041c5893306be15841d183a50856419c2e98455034a310425180211a5911560c6837508aa0edc09987c3202a13ba2e9d063020e428421583a307b2008c057808d048a42340d280c1196916d622c82448b3f0d7c2e990810b3e1ed2288c14d085602be05580af0045140e2db85b50f6d1306886877e87c706a418c908a8717156c000838b07c6143c28988f30ff6045c8b289090a7a16fc46c917b1c4612741d483a7220e39644568ec5150e0bac7728861031a41b485643e3a0620f8a087c10f20c50f8e28987f487170e2c28984fb20621fb21c5c4fb1249075e28985e8834b1414428400389f6000a000c1d709f60002001c5051215000629f83a9074e000446581a500061cfc3c288ee80071e7c1d18bf308b2000a0d2c001119614fc1d183a9074a0e9c47e848b07c61e143c3873f0ec62fe45f984c117fe110c3f6840b013616fc36981a480030da41d183a507162fe45f984c10002242c28188e30816000e2438bfe80031fb41d18bf30006000425491071cb2045c7668bdd17ca1bd431f44c187462fcc1d28bf90a22141c471890b08160eec5ff848b11f90e2e29f838a83af130429f81d7035245ec19b864324be1a920ebc50503ad1816046818114aa00e401141d7898214fc35081d707520e9c30288c90d920c9c60b906c8c0b0ea41d390f510a206341ba84550e7e1c8c09987b10f86390c35e8fb9113a19b43ea88b68983144c260410f8ace127408781210c0642940ed802307b2101a301c567093a156c0c781bd1bb2307c0ed83291e4d032e10f80ca8bd314143f444c18982425c3ee853f090e40742b744c18a7e0ea41d387d1031a1c8c26045d38092384c80887b68b971b6c3e387348b3f44a43db44db8ace22641bd842b20c612d600681be896312940a9810d1d3d125e24184428913075c244890f0a8623fa244c53b0a7a23e20ddc381040a06ea029c1f300a510e60e58f14882b1b2c03a43dd83ae24b2122c35f0ac22efc3da80491e9e0f3c2de87b681cf0dec0738ed483af12c427b8415123e10e412283dd03ae122427e88de8913075c2df84fd108e2db43f04245848a10540eb881109fa208a1eec2450b3e10e2122c3dd11a6075c2588245092e12d4244449783160ea41d3854d0e4613f43e18496896b12c4339841503ae12d482885a4896b13f428087e0891312c40eb84fd11e5091625886730316105491c81330912153425a8245126512d61bd85ab004912c620a891e892f4064423448987520e9c3ba84da882b105421cc3dd11a5105620a81970aaa3b541238563087a03dc0eb88ed1266216c28a818d096a125c3fa4415882a12242b1843d086a10e4499882b07460e9c2584489890610562b181d7120a23b42a8857708fa14543fa90f510b60dd420a443d8aa61b0c2bc44398a7215e41ee84390d8620342a588c6887310f4418854b12110f7621c83dd0912216a1eec4390a2a0f743fa443983ae10e446d85d31022173c0eb856311c6140491085ca8ba7075c21c88db0ba61f0c2e785650ac6211c4718367200117562b285ce8ba7062c0eb843911b60ea41d385cf0ac6238c2809221013e1c8c3f084f7112a22cc2a688df0d0a23ca2e7c551178a15da2d9c7b30df646c43a98df48b4f158c77a45a1839e008c1e284c68b2b197470e44c18e0e180a244c4850ba911fe02a853687bb075c4768485074e159467088bd1fb622241c08a8f211602f448f917d0ede3de21edc3db07ba) (ReplayFast.packedGroup 6 0x9c40008037048e158476a820705621cb415c91c10926105475d86831cf2401201bc00104e22d2c1388247040e00dc0764207890e2eba076c26b040d00de13880ed220e000485082b1055a0d4c32881e70ac21cb40558ed503963aac21a869b06f6091c0c7849508b611643db8655006e08140dd908700c201b431d84210bd608aa01bc3e5009a09c4266862f1a0634d41cf8f29006e349403f875718de1ba485840ed800209c42b082471daa4284076812d224601ca076c0010ac209c43968ed506f6063c1a9869b002603ac0768ebb1e1e4462156c27104d60ab2158c2710c9209a4156cafb0b962e7214ac1f305f6290a138cb7504e2298c1b386571ba21d1414a896714110a561568b7504e2298c06086d113b109c65ba82b1055a00041b482711572166c19d8a0901422e84904844916a61d1457d837f1fce372c4d1902117c219b440d8b3284e3064434d835d1c3a19243218a09067a1aa432e8b3305d60b0c50687450e8e13346e587310702088c8108335052e09c47f3829501f2268a354cba717421a945a98fe713451a961779133239d166e15882ad000219242cd42b1855a00045ba8b9d0d4a2824051918f0a961be46e88dcb06d2495432b86bd05623f9c14b430d861a1aa2352c6d10d4a30e453146e186fe016236cc38100b11b4617582ef166641a44d146a580b20dfc347c683052e0092334c727197518962828ab0855b0ab45d74481815a008a156c2ad16ea282415ac4870c8d0ab65ba83690c2e2ae4904874b0ece0af45ce82b50e8a374400082ad0902195a30bc2670569160e8428ab888e70da4239417b8d9a05ea2bdc63d01e6129a22ac36723110b1e24986cd1aa90ab61568c50856b0fd457d42b1927a29cc4ca42ad8a26268a14bc67516a50a461728c3682e30e04111835b0cee038c0dd8205028a46e46ec40e3827e041c0b840019766000413580e2851316247a341c98aa215c4246847e827b0b1c75040e38c2e09b400040c9817202761588ca680030004064813d16ea0cfc071809d06d21a3a04ec1c90a9a0cfc0c8856507023f9c6ec81bf0b560da40638145004a07646df8c3d071a190c2ff87470df646d48d8809b01ee0a2404e8583052e1b1c60d4289878a132a0e4c54d06d20a4453981d91b7e19a43218aa9023a0d541d182ad1691038e5ba80c9000204f40e4828906d2038c22a89b481c719240714289867e15941c08fe71bb206fc1b480c7028a069c2bd41c983920da415a90690da23964144809d03b115ee7aa89e288ab03048ac919a856b462c4da41c9973a3f9c3dc81c906c6278c12b8a8a83932824834825703922a0209ec001019204f48cd87451ba2372c15a857b129e1cd451142b59fce1a0c012873508c50a462a68a7303b2192c5c942898a8a15245c9413d95be000406486a51fce04f459e41c9856a2aa204ec64d0c962caa000c2910db200048c58a6080031b6414886e101920da448d833f04a201cc8cd8b310e8a1d1c6e586fb0f661afc7f586250c462e9422a8a07031615346df875b236237d404e82890002072439d44559cb206a483b8ab706360c3c8bf8b9b034e1152370c6d9052246a457c46d9877a0a4233bc35b1c0919a64f28b22882b0d446708415211d18d6057879e85230a441358b748c673f74473460b91ce1c1490c45f18a7e15bc3df87a88b0719d4545457b8182030c51144638cea2b4a20ac51d22690b263bd91b685630ac405280a313810ac655480a113f10a463628668840f18bc2668d4e819303245d941358906030435640e1817e0bbc4ec40c981c2105406491a912ca0ac41b48135132a06442b2829112b248243a387490df61ecc3769101127a081c3a78a8f12ea02f40638feb13363b8421c8def13190a4609a8995045e192449e854d06d21fac8cd8c3d03b21d142d48dcb052104d609a82b1a316253209ac30f12b20da42e5896504ae24f48c78c370df21c0c6e587bd0b0637d2070c2b101920384071c36901c619dc90440e3a3361d146e8863481c3105423182b1026a032407080e301161d1c37d91011411038e2b28191040e1d3c54780bd018e466c3a486ed070a038c04d843916660b245d340e381c611f4363857a81c310d4437836901c2270428d87450e8e372c3d990c11bea16a4148c6bf2042188c31285f10c66182a070c3690aca0644103874f151e2a0405e80c705d20a444458ab10e923b8421c86ed153e026c03b848501c1118e158846301911b468cd87451ba218d418791f714a518d68fb8a1a8563032409a86350da21924504838505621b1c60c42b186d21534577833f071a07643a386430df646c407b8b3306aa382413b82b08da303241b480c9067e0e343a28dcb136e2d4a365c69d1cf918d6064863506d20cfc347c38d0cef1d146e886578f2a298a31ac415026a095c0648a0906d229cc5ce42578aaa095a304c6090c171e843054135819246a457d4001800204d2002c0010009182e00087788bd347a48c74463973a0c3c55c42bf86b615b2064c9a30c162dd420a8463141217a40648a630cae0d340828b53057e0e2a064c56501923b848ee8ba6819343dc05e80c9247206441bc80551716195c03b86770dd62ae22f4ca09082a17a40c8856506f643dc91c912b01263cdc31784cd1812100432b405b80b6477a231ca0908c62e7425982691571))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10d424e84a900f20a0c117856b0d9e1aa490e83bb1a76077c91182a71a11069601380790ad61b343c084b0804f0ad401341018bb613ba013c0dd004e15ac36685c9228e239c3c786df064e283a06ec4870ad60b1a03cc2bb004e01e406e8101034a07c42a088e70f0e1bec028921301ee48946dc8a3c83e326bc3688db90ad614f490a89e8834b0aec080849d01ba01e40c88567090e06942a088e70f0e1bec3d980512426428c07b92251306310477283d10bc618c45b4869b0ab214dc26484270caa1dac05e861c834b121c2b381910202127403c80270ad61b4434d85590a6e109c90a89e90a7a0ebc3c28dcb0f463ee411289de8203037403c856b034a150447387870df61ecc74681010c6248545b841a5804e01e428289ea81bb01e415d802713a6121c2a0856f0f0a1e1c6e88dcb0f461bec0f880dd16261a6c2ac81a5093a06442b38537084e3ee45818225858a056c05e922d080d07c603c824c834b47dc51540dd8dc646dc5854079890e0aec0138079034a03742a083b1067a239c3c3878f0df61b7c8c78dbb11ba28bc07b8a29244a28c48e68943070e432a0d2c1a505861d146e8913b137106962b589ad1ffa14fc29e89dd242a275a06ec54101b901e6323856703220aec013856b0dca089424e80790d360d742ac85370752310477285e30d9a06940f843a9a12e183203cc49d0ad61b243478c411dca0f442f1866d076e0b1405e80790a2e11dc1d48770876f19b4267921d22aa01e2112c0270dca0edc2b586cd0d1e08942e489f71dca239c3368e410f090ede8a383b68dcb009c4ed46e3a43a48cc91246d193a61b444f843b7876e239a368d25f20a90aee243856b05761b342e4848f1aa908961ae851f09461ad41128e44856705242b382b31dc91aa624382bb8ad6125415d468fa12e0c141738d2a82030144909810116c5195e1e084208ca300fc3e0461d858a1a02308c1932415183618282e7232918161b38bb08beb019472e45838c1a3dfc3db4507812a10ca173c58305ce141a2cdc50515b9160e17385828b1705740aa80228963121c258458385de0bac4b6450792f60bb458144f39da62c4c3258b0c89631b3c89044ad8a3e3da2240c5850bb20f3c21043dd8a0a2bd21a4c3d70bd61072056c0a901590b66424853680f3408403c87c8815b02b40ed428f825a1ed213fc66d2379094e0a7858a845b0534256422b81521202112c6110ccd05c60a684eb00c60602013c0271b7214e4147812781360dd4387403587a213ba013c035004e049c883894a824f049c32485131292250c09dc53d0275049e2898944806b009c01a90970ace19241ad818f093a156c8838eab0c020d2412990a50722049c007832900d214dc27981538866165c2c78680806b05c40138153006a447c2898649077a159c112842b013602a40ed81bd017a08ac24390828457141415e8992844b14144cf4035a12e159c2b58305044a00d4364911712f10896182856b0d421b2488b850512e5054e0b89097004e15ac112822b214201340a9422b85060c143648d2b05d20b7c4c0422585061a84364858282e305c41ad855b051e014c1c84171804e261201ad063085642845ab80130152013401a41538506159c324817120c610ac5ab8013015200d60a9803482e32e640b8813b07ea2bb20b8c13b0a0e0b644b0413b8672122c8f84103864a46ac112404d8ace0e046ec81bf02a6081201ac0cf037900ce2828a3e804f05c433b81670c92065c2b584d1045628d483381151066411c3648cd90152008c026814d19de03a409d86f70de6040c0138033006a31d46848d3b00fa39ba115c35b0352192452282c30e961d9c28282bd14a105c60b8856706b606a4324859b045a12c413f822b17320f72115c35b035215ac366822a87bb2b3c1ee8b28845b425c1ad81a90c920a0c11682c30e8a1d2c6e587671f72141415e8b46845b425c2b3835b035215ac366822b0459166e0b8909706b606a4324856b0d421b242cd84b10cca09fc6b783a30c962c12258d08d029212c22cdc6a10506160e3268b94896312c408a8605208d12b60a18022882b008c12d906e8693180430142b180d2008a13fcb0b0b962b0a116c22d049a0d242828b70849b1414586422d8a0a2cea115c1910ac210ac819907d089e18446f84207800209c43618baf040e00dc2c18a08840f09c4134800104e21b0c01b8baf0d86282410385410ade1e146e584cd0d7e0dcc57d4037800200dc138822d06a63e5c34741f7829640940fc827f0cfe129c84a84150f6d00de138826b045a09c434782f906ee00042b0872d214237fc158822b0d86418c083809b006e07dc057824c83ef01ec0a581f705a20b5c10d82ad84fe12b2033c3350c763e4c3db858900cd08b60008271045a0d4c59b868e845b09c4135827100020ab42b0872d006e1a6c2cd80ab0d1e0ddc17b822d1572298c5998afb0682174a116c2f706ee063c11b840103ee08b47a085970b1e19fa2cdc03704e2000436185610e5a026c126c24d14c60c5c57d42ad80023fe400082710c92158439680370d86093413482ad0be9105622785688027004c003812c81bf32ec05f80de855b026c53183170a262592126c61d175d08ae83c824d0f6d03b6891920f134100de000856104e20dec850872d06a600dc07180ed015602bc0a28ffe81db) (ReplayFast.packedGroup 6 0xb22f3c4d10e3116a689786c88b3717ac2f681b88a6314c427543418e0242141a0453f893a28e229dc34d0dc514ae33991fa8967143c54e4005800a06ca245c3f500ad0f762828a5c858f141450c42bb8a8214ec5014057959a1cbc3ad82c700ae0f742df82bb14e906d600281b485771a844e784b30a1e0aec27d800085772bc415d8aea80af0b1c29f852b0eb60b1c27d850f0b3616a456c82bb15b6103c24585f0800b015c002819c858f0b1c27d8afa8b5313ec56f42c796021d6c16383dc83c70bd40a7867d05ae179c27740c989f603220efc53f0a762bda0d5c1df07ea1d9c56681ab03c6009c30941e383c62b6c2458a6d1b8616a44e441e38ed606ae1bd904b0ad61b1434d90f508c60d3413b9109211e06ac0f18ab30c111dae7ad89c9210a1cbc536476787ea1d6e28989688e9716443f7473b950a2c9c3d48b388e57028c0508a7c8e47422453c46a39aee48da342cd851d75182604980228b533d6c1ab81a9208e1a8c8468b6a83570dec178910b210d04862af8ed5024206aa239c5a90c11118e341846300490d06289893a852f1a0c0128673052d077e1fa81df06d20d04904872f14d50d061fa81df070a1d146e5902320423ee428282710cda2b043958ac883bf0fd40ef872f0682419c23982b5137511ce239848717420adc4e3853b0d0a272a1a0c74b06821cec289848717420adc4af853b0e46258a3a5c4730e77144c4a941df87ea077c397c4fb081d0d06289893683bf1cbc239873b0e963d6c0ef83408e970ef4289896a83bf077c295472f94ee14fc397473b877a2742397c52b14ed184e27d82708abb1574309872e8d4735dc759434194ee0da490487470e961bec3b39091057a27447ad8af2852709cc1a087470d461cc414945a18aae1682351c7450e8e1cec3d986a28c0f0c6c07a40dd8eb60374303475b87ee100c2028c808eb333240b68c5c8eaf321c1f88c828ea701241e540ed82ce03b2160c1870546060210fc21f05811d3e1778ec88e930b9433a87488e9b087c33982c0821709f408590028e9332a410840478ace011a3a0c68316a20092076c50101d91cf621681c48e5f0d648ec42538cda094a021c35f0ac240dc02145ad8046073c2d6470f86d21e422a1c3011b6d042608481190045126e2b08dff206240cc7c7907c887310a431385430ce6126c7e286c083973894800404d893a153c2b2874f151e031c02681cb1e7a10e230cc18d20c904d67ce809b026917de2a784c888930d2c6134229863a08a489b4201998e48da074c27106d2409c90440a7934a03a422480a704d208044cc894112d2410c2ff85f70eda11e22fbc0a30a96467a2f9c62f197d0806053904304963e72053d0430bfe26644ae820112d2087c2f98941068e029a2f9c96912ba091c82b8950840325744cc9043179e16ec30c85f70be617fc36183530aa6029410089410e1e152c87f420186f20e8489a820104c91126074872f13120da44ae89990892385c4a0444992ba1cf44b4844913111cf64c486d912a21cf46e88dcb22de253c82490e9026602f4310866d0cea28044bf473d86d237f44ae472f84ce25a42e589988deb176400d45df8bbe0094344868d1ab5181e6cf83ff190d10fe4ad8c7c81d310fc07486c4887f01d4074c9990e5e03a430d89a912ba1bd430384b30f6225046e88dcb048e25448b790191f7243a409989a312fe19b42d387d5133a199421f40e9933209a43a0400581d20012397c72f133226244d489a5061e257439e895104ae1d062e589688e7b26a48c589888e6f04cc2d3472f933226244a0872786d229ca392c493180111761788f5081931b9c01b80c8860f0c1c22e472384ee0bcc75b471f845208fa2f8c5f114d90b5675c82d502590326103840f01911c768508eb920c51c66341801a8e23121c15b46e78a261b9c4cc40ff8c621ec46e880fe8dcf1c4428986e70e32013484287b9128242844d44719804e257238ac48b056d1c46386851312a11c3e4ae8fbd12811c3629e8db88c2318445ab4705943e181c53446f383e6086a11fc37d1d25029e7de80a7047d1b9e37986e68e03144c28289568def02944d543af86960eba2fdc5fb08651bd64ae87a913511bce28986f28bf717ec19a45ad8ab216b2379c6f30f0a0af2379cdcb0e6a25a2375c5130a1e14144c543ad8a5a0eb20d0c34303410a561be82948a23050c288440186ee100204fc4d1013d185e1dd87ce80d70b2c035440f804e185a188c40f06210eb629083ac8dd30d941b38a2688eb0b8c23a46e787ea144c4b04475867a48a20edc3730c4e1b0423a866d202d011e0ed81bc8087079c02380430f691b962ed84e88dc70ddc80946d1807e0f3a354c12b19a91a3e762909a8a6314c4277464786ee1b2a320c1cf0311187624e89348c1b0f5c2ec84ee83373bf40cd45958b1238f2013c26d004d14c625186808963127429884b1011114c601f803b098d12c603080631fed101e72b8fad05ad0ede0c48f4f08410ebe1a289da87533b6c62e817518c50e1e2c28f4c854f14c4153435d83261c62153c52f0c820cd20efc53f0a7a2bca06ec40907fa31fa03cc3b9054e393a013d22b00f2009c3c081df01b9009e01383278a0a2dba163c5591bb50aee08e9224849b044491141f1893a13a40368ef4834b0cf491e4027804e01e40d2859503bf)) (q (ReplayFast.packedGroup 6 0x2c22041c0830b41039617a811e816f159c2e8405786a2048201ec057159500d62f18480803b00742a0803d006a36e450f402da0b603fa00ec035003a00b42df89c4806b421405b801d005a16fc27d80c123ee28247f28dd10cea1e14229814f006902de00e802d0b7e00f484289b8814b096c6f18022806736346b1402d805a2ad46e280b6805b1414016856b014a19945968bad0c9a00ca052c487016e029400e842b0136141418b826b15e902de282803d14b9029601e8505014a0aec6dc40a5a10a26ca019c6c51add0076072803d0066284c00e870d152500ce05b8033014a042c05b8033022e039400e802d1616049c871863316d1049e09387b4821702dc01980e5003a00f451e80a5814a13ec1388e230766130415e403381ca007401e919d1b7200ca072c0e50a7a3ff408540e582160d9c072801d005a08c453e410b81ca00f400e8a17005a04ec50840e581ca14f438a40e9829e37da072c0e9003a02dc01e802d01ca06141b3810b22f6190c31f89971651061652c871081cb02dc07281d10217039400e802d132e141459040e5803a00f452b40c7894e15a201ac3750182121c3ca88e71fca1c2c28b866d0db600d200ec0c70216039400e8b7a81cb15ac36680c7016e40cc19380e50c2505fe17d86f2821700f452280c7816e031c08b810b007a06740bf8455030905fe01e80b70216031c08b819d06ce00b42b586cd2066039413881a702fe0e320d3c339150906760168a11244209c4912850f142906161b3802d150e0e32063c10b007a0b1c22a8605005a031a085c19f021505fe80d8744828b37443a28002822b4884138410b816e00f4016810b146a141417584fb071e09c43a387b320aa297c2878117244a293a085c03d016e15ac28284fb04e21b348198a5d01cb045c71184610f69031e2828a7e8177050408540b7816e27bc8428a98816f00f405b83b10a8200f424382b7143d02de4dc819f1389020e0ca8082813b04bc0c98eca8107155c29b842f0b4100f601e84fb010602dc2df90f50172081c04e40b7807a13ec138856702923bd41f18083016e121c8aa866d005a15bc85587870df61ecc08a81451b86415407240b7807a13ec138817f010713ec05b837b21ea00041038353010502de01e84fb005a15ac138908d016e061424e8567029213ac1598069019e4874217808d127e11a205bc49d0ace0524275838101760acc03480c7016d061624e8567029213ac77a85e303221a6c73a842d038a48741dc82b307aa070c18c803082ff159c0a48ef5093a13ac0c8869b0ab23c340bf82c502160acc03480950b5905fe2b381491dea064424e84eb0ab21a6c78685e30d02165c219809521190516243814516161ee45894145856e1a5429e8b2881cb0adc4f840b7839e488a041c3030741019e67984d51b5500f628280e5028a14140bf80e5007a29c457687b915ed00f60728083032200b434d9063214210ac15c835f016e423c047803d06f6019a01ec0830a0a05fc07282b9211e423401b81ab007a05162e59089154d00f601e8adc81cb0394041817f0a0a051487a813e828b0674243818507ea077c15b40e58106069c0bf81ab0a0a418c2158107015602bc0a281ad006e43d4846908b06c2067419c80e4835b134457a9089046d067656e9089152900f619c803d07ea2b420bfc0831f5e04fe27d803681cb01a43a184ef05ba19b483040e3834e038c09f868b0289038e1c081bb037e041c07185250c0d020e07290f50106141415a81fa81cb06b4041850503f615040169085090e239c5588a7f0f0a1e1c1a18dcb0df63de40ce8a8901ee051c17c908f02fe02f403880e483f7421454a41ad870a184a0c2c3f514e100d601a847681071414501405d85f641d201ec2df0e1d00b6141848b010615ac362803d00ba456c0164115953626f48db8a92810700f43c0856b04d61b3201ec03d047e296c01e8083047e098c1c2823d00ba0c040fd8833022a0d5c8b8855f035a02ac057822d030908fe11f8083032e0e94131833b234a114a0c2c07b030908fe02e8083022a150c11f423d80ba419c041c03d04a6287c129824d010608de27d86248107094c11f823706b21a6c02e8833047a09dc17a91c7023e03d40a78083004508f62a082530c1608f2129c03d07ba098c1a0836700ba141490487451b96408c7dc90e913fe094c4f043418762098e282826b16dd08de11b803d058e4214902424d8a0a26fa11fc505096508f62828a88846f451c6dc42238dee26c450b41fb9fc240ac019830f058d047e13b91c7021203d60ca871e807b0e0402e811f04ee051c2ce82f5238e3b040fd908b19c2423c29280c7021205fc07a81bb007a3bec15740838106061208fc11f0702017484581f58e3209c208fc05d05fe098c02e90f507021824825405d8a260a0c245805d0ad6047c0fa8269047a3824378872483eb01742f3840e823f01741aa82830916088c2b5811f0d8a09a4207823d0bce306411f411f84d21572064c01b0001017602e80c880f31284126405d80ba12a414181f50f0213ec000849d005a0f941dd8d3b00f2047c68441f58ad601742f885a880bb0a0c245856b0be21b3489186eb00ba0d042af861f046d01761f284d104a207d41ec8d1900ba3522304c5e7040d17c6141826b091510fe21f895b0ee6207a016c56b092a) (ReplayFast.packedGroup 6 0x112487987070df206d40d941c5816e28d41c28020816f071487a80b707c62c440e889da838b007459a8fe71612153c7538207002a276c0e28b111ef21f0c3d9801d166a1b0c6188b270e76172c1348acc838b074405b81c483a3007459a8fe716120d8c2a78ea7091a0a4459341c5803a081c59a8fe7013e2c2207fc5b316590086588836701fe071416e82ef12ee01bc4ed833d15ae2b341338021150903fe00e8b35161203fc08289db035a25da0e2c01d16220d9c59a838f0e8a37446e581b320424064099866d1666169c0e28977038f0bbc61c41c5965a2c441ba806f13b60cf42a38ad71b7e2b341338a848387165471f41bb823a1974264405f80be44e20d8c6b718e906b62aa8dff00dd06ae2b18580835315943af90a504a905fe34e869f037105862aa90f880fb1aac262406f80de01f40a340af82fe069a037d06300de10ac083816100f602ba0d3ce991b0e1a446d9417f8c861a2474c86971b11058600a8037028e01bc2aa808709223b9a037c015006e063c0a385630aaa1a6c77380e3085642842268537094640c41af819702c2140c333806f08b6496407481a682c305840a3835f02fe01bc2158555002a00dc81f8ee682ff051c0bf90310856155400a8037031e158c34d8ee701c6428422685370946065c84a82fb034f1a042c64161828e40c400a8037031e155434d8ee701c610ac850844d02fe065c0b08f0d05f616320bfc1470aaa005401b8ee7030e05fc288849082ff10ac8509063020e105404890310ac21a6c0c781871dfe058621185b50841052e22c8f86822f007442040e384da0172063cad90b962d6a02ec14700ba01f62aa8015006e158c82e405d802a00dc0a381c706b6155433b8649035237047738563177e160c34d8011002a00dc0c78491086645ac1ec807d006a10842818232802b0054021d06900e5005608b80150b7e04e200ac14b034e010c08b86491dba00540718dd51469010e0a586490086031c215903109a219cc012805d0d05052e08b814b034e058408b80c7002a1b64818817e834f045c588414b822e031c00a82571cb2052c0bfc17f06ce2cb430c8b2682ff13dc51841618c3609243638d64822f045c1358014822f19cc26881170b4901d61b18074822f488400a80c7022e058435086650d8e13cc6b741178aaa40c408b86c70af214942638ee30b823b1414a866282c348840b0903116f5017600a84d112520bec02e80af00f6471c0fc82ad02fd017600a81f31252418c1af869b06fa3f9c2aa84d1031e44d41149137048a126c13286cb01223cbc253853700ba13942b88ebd1c66107c740817e818f007406384d10e81031e0a380c70d420d443628f96818f007400a8185018e082c53240c7828e418c083842b05f215841a88f97002a494c2df84d1031e06bc06381f70c69031e0a385bf002a0d441348f97035e10ac83181070ac2494c268818f045244dc3238091018d061600e8bb480eb0d141c4900d0a320a4a01ec6cf027d005601e9069002a01d40c285bf09ee2b220c2c015007a41a403a8ac3030a1f34567418580ea00f4834801515860da48188ac9030a3f9c56082e50e1e09bc185864920ca2b1a0c2c015007a41a403a925b144101d601e801500ea16fc834813989ee2cb203ac4d1007a01d47f3871880eb179c01e9069002a01d40d3833f02722b5c0c241a7a0d21c8c72c814b89ee2c3203ac03d002a01d40a5803d20d200542958185a11228420a5c03d002a04e60e3814b0c9241a409c85cb145d04e61b280bf15ae32ec4ec83090e16373416e8ddd0f9209640f4901505ad01d68348a2b162602fc3398075043e29e203ad06920622c345158371031a192421c8b0a807b005403a8073007901d600e801500ea069c2688373027206148338840830b00740618184834f00748478ce1017a14746ff867306e6061631386c10f8e377436d8ecf08f219c45414075802a01cc00e852b146501ce00e8072802b488400a80751fce091c33984d10d060a0c0d384f50309069e36392110cca13cc6da4185802a091c1379063020e10ac81885550d3613442b28283031e160c05484330a6e129c31c91d4828f00746284075803a0054268807510821b343a0842b028e0be40c24015a442005209cc01d16a1005600a81390b7e13dc57a4139802a09bc72c84f715b9005600a81390b7e13dc52e4139948a00560d385bf017e04e400a84f70e9a2ad200ac5bf068a192427b8b970c9a152400a41a784de39640b04139a442069c0d681bb1602069c0d681bb14d202fc0c68373034e06ac0d681bb0c9240643e187c50f8e1f2439c8ddd1b9a04e40d88133062a2afc1bb82f906262de20ddd0510bcd06b600e8afd003a14ac53241ab834e06ac0d685bf09ee2eb20d6c6c31ff2126a0d5c1a70b7e13dc00e8ba8834f13d40d38a4715ca06ac72c826e83572da40f68b70834f40c40b0c4f716dd04fe00e8074804f189c571401d803a13ec20780270a2642144ae4027803a144c4a08513004d04ee34d8610804f009c00e813f077a26a2013c487027e0e1409d8026827f00744c4826b02c1009e013813e833b0b3400d41858d0a061a0bdc9a3212e25fa00ec72f003905861fa84fb081e00743ad413b8ad605ea013c6e7004e0072093c5dd05ad04860308160823f0d0c570410b8c4e289a07fcb110e92))) (q (q (ReplayFast.packedGroup 6 0x2d9c2d18ba3001e27ec12bc09f0476029a026c04d173a027c87280a6809b095c0d389fb013e029c0f6836904b2295c883804d036a2bc4616888a84b3095c24e81ed0ac6027c05382ef05b643cc578874511ea099c5564257813e029c126c50d172d03d607a8e09226d069e0f6824d0ac6027c05382ef06d2146c4078745172e372c0d38a57204207b433686750b4e056c5a6424d84ae2e720d3c09f014e32b428d883f1739027e12681ed034e06d483489fb013e2d347f3905114ae0e9c5d1409f83da069c0da906913f6027c5ce90f501da295c5d18fd5016e2e5a126c24d173a2d9c0f681a7036a41a44fd8257867a0da480087cb0dbe482491e8aad04ce2bc2126c1ed16ce09340f681a7036a41a44fd833d0e922d3456b814f04ee0bd48738af0834f0a0c12b828303da2d9c12c90f501da295c5d1864d04c627ec2df8b970cca0dd42a28e431c5e1ec45a68dcb05f2053c35e81870cda085c0d3426383da2d9c12c80ed17460a0c132826320b62d3212ccb67173a09644fd85bf09ee2e5a12cc1ed16ce09cc5a6905117463f9c12c8a5684e72e74139870914ae0b840f684d9247109960f6825716ce06d416e82e1169a41445d1834506ee07b41368aad1fce295c13585d315e1098e0f6825716ce41445d18fe714ae0be40da8901065a16fc4fd802d988a00b212ccc451739095e0da81ed070a265c126ca571fce2d345d08b66848f371c8004239836a03f4501422186d24182102c49d094a04b20fdc41307bd06762be8ec30aed054e27081530a6d05d60c88261134e08120abc26b01ce07da078cc8f02ea32aa06bcc6d193e035c65e40e784da09ac92380e716021b0c1a98b3708c603b62b1843c81cf29d407381910aca43dc007837b22c644ac05e89cf012a062c050854d22021e946508bd30df211ac241873f15e212642a8853681cf289c06883fb06ea47dc3838dcd0df61f2488089cf1f3a155404d8cbf0d5a11f477390010999032e3828a56816327147e489fa80af0cbc92682a8801f003c02b84db048e02c4126861b0926095c6a640b18162091c13481f68163003c44c80bd00ae091c31380cb0b9609b40fd400f801e03c2046c39f027d003e12380b10c92003c0fb908903f1003e0768ebb06f606fc28e872d011a039c020820504c2003a058c0ed048e0dec0df83511d76147489a80b10e5903b61a8837b006e063c07691e30a5214743968ed500820884047819d066903b60ab8239006e00540a88635014e091c07640f1848e0962007c37b06a2063c13191e3037e03c400783350a463b52131c37b06a21474294835d1da902c60588257092609a412dc62f003a353a12bc48303d9087e20d803f079907a626a8d3e836b087c0108a3501fe2ce400285a3162100160108a35043e00144bb8fe717422c22002c1e901fe2ce410f8021146a1594002897705de0da40da8b330a2a2c742e7810f164e30dc4ed41b5800a25dc10f8021146a03fc59c8cad013e276c3708b0881ff03fc59981390a0225da07fc21f01fe096c25480ff027225dc35081b513b604ac07d86650c9633720dac021146a425c25480ff02721a8410f82470cca0b9c182864b1b2503fe350821f004228d407f89db048e1b1a009c35b04ae37041c880ad0152004c0678e2881ff065c09c89770d42008451a821f212e2c241b780ff162248e433a91dd004a16547638b2d09c2153c61540ff827225dc10f82e308ea203c07f87468273008451a821f036a0ebc1318b1102722ccc7d791691599098e0108a35000a2cb487a84f7166504e60028138836b091c0d64005804228d410f8005242100860da802084b740e4596401d803a19e2053c01d014d096600e874084a7007414f424d803a2bfa11fc01d1c8d08f600e8a24846f00745d74233803a2992118c01d16b908a600e8b76843f007459a420b803a26920fdc01d155507e600e8aba83ef007457e41ed803a2e7a0e8c01d1415071600e8b54836f00745c741b5803a07444ed8b3506ea06d44bb81c5166607dc2a780050af215f429287950e0e1bec0f680f7098e07e4542834f04d206da0fcc01d166a3ef48808b271672115c82141f7965a07e40fb8acc83f307444ed8cbb0e0e1bec870826d150907de59681d113b6151c1ba8269150a46ec83f41c5803a2cd40e889db0ac607142bc843d0aa22ce459380a305922b3413480b90c36092464f41b586ea07444ed87950e0e1bec3b181ed01ee03ec59681f7036a007424e8b350ac61b0c82185ff0ea2187423e83b31d1e2c9c2a5844083ef140459941ed803a2cd48d891bf16722c9c36185c9150a077e1a3868683a307444bb81df16da2cca0efc021003a2cd42aa8f9d0136077c23e826b062e2b320f4c50d1659077e00e8ee7166904ee227813a83a30dd40e880151665074600e8b350aaa158c2bc800500422cb4071843d150a2ce48fe91870f6106de7cb8acd036e2c220e2c01d166a1b0c0dac01d16722cd42b180b7165a19947e7864b1b161ec407b8dcb21e643a428f868d0a12495c7738d5b082e2c7205bc3750b661f0c38390e9036619b439b40058952059c05b8a35036a081c00a8021003a276c59a88a50d862ce41d7854d06ea19cc8008fe50f861f2437d8dcd000906d600e80b7146a2cd42a784a902ce22942b1849d038a2c4436185bf1672276c1d7854d06ea) (ReplayFast.packedGroup 6 0x14526918b00a500160298005002646a45378381018e15941c281bf0cea19cc5a2815b04e1004e029836924120e143a28dcb00261f341384013a12e3ee45a2400580a600144fa8649000a27d41b4801300ba2d1413b82f304b23d5c091864303b215142a48b7c80bb031c1c2800513ea017405382e32319004e0638385000a27d402e80a7067e004c5a282e322a1004e009822f018e0afc11983ab1459001600283a316890016009800505e61222009c369018e0e1400981ad13ea2a8402940138026263c30a8a4c8027004c029c0e11721004e1c2811505060da40638053034e27d42aa8012834f15340ea8a1d1315014e02a80c70aca064414183690a9e127429b81a706b618041d68eab00a6180a0d3caa113e903fe3a7827081c3069c19e89f5018e0cdc0708a4d0ada0712070c1a7067a27d41c280c7035a063c19c833b0d3606bc0d480a701fe03845a28aa3000a382457541a7834e293456b8aeb033e099c55141a98c922a8c0cf8a4c834f0da406381a7085642841b58b45247619d43a28dcb0d761b647e041a7835227d439381a6835317540634145995a09c2096c67304e103fe0638385020a1d2411e80a680a715542b2812d040a06a42e780530632370489a40c7870a051a010c02104622a8c063826915d5008600180c7086a08fc0a280a704a6158c24e90f30df200843d88b6d0a9e12a465d8707172209cc11b85491c8603fc1a789f505e2452c0918f5080431b0c3c08d9713ea152c7ef802084a72db45c5414586ea16fc82882f913ea152c129800120021f0c3e486fb1b9a45bc099818301ee0474909814484a7158c24e90cb21e603dc1b6423f8186124477440c7800610d40638b450cea336c87482710f92158c24e8dcd22de04cc2d384eb0b2a178c2678292818f000c11f843504a202fc7f2866d0ce609c42d3814f014e0384063423f800608c411f874504a62b642368a6f0c0a27d4562812304b1094e1188253074a08ca129c003046208fc3a282c304ce2a4211fc3751ba2372c8b786bd203204cc33685a704e108c611f87070e8e097c12982c31976055c118425f847e1c1c8b781330f860dd480c86bd0cda169c1388cbb04d62b9a11fc22f0df63ef44fa84350f661ea48fb8dd10e8a08fc12f84350572123c241913084bf47dc37d8fbd13ea37343e4837520321af401b866d0b4e2f0409983d1179908fe11781b70ab6063c8838b1f05862d841a88f9d0b7e44dc05380910a022e342b1849d08fd08f60d689f4846f2e2c5c385b3172108ce562826714f508a658a8e8d16f9082e07b8fbf050907e673389d683ef05ac05341d18a4e15e20e2cba1168905d60ba82612212002a0d2c5c5240d06662e7849080bb41a402e4185832e0a140a2d1b1163d030e3418ff300490076061801d0be503361a6845c81870304061823c818b0284066408d812e0cd201ec6450341000e001803d038a082c0468105046502360468003041600f40e2836f028e003c0e8834301f2031433686bd0f861bec398869900a206640d08185009a02843218353047e00c2062c03d005e0712046c0730369000e01e81c5018a08dc7bc87cb0dbe02340ab803d038a08a40398003036902360628237002a00f40e28f790f961b7c04681d1034a08a2062c0c503ee07e47d78233028a055c1144145807a0714039910f028a06d20fcc0c503ee02f40609179046503160fc80bd211a031411941f984be43d40fc425f84be01cc114803d038a06d419c82df1419097e128801c83f308cc01e901f038900f603981b5007a08cc0fc8997045107e601e823303df16640ab403d807a09440ab8146807b01cc0da803d03a20d0c0fb81ef22d208a20f7c1f7011b422413681f8807b01cc0da800f045201bc1b4820b11161d146e582b5011a01cc0078229007a01bc0da833904160ba41b4888b0e8a372c1af837f20c6428484b8037141a4084310866d09a60b5468e81ef1c96097a15bc2ed03690ad639a81f6811b02340a3415184a2055a081c37f221206fc0a88102856710a424b42ad8ce6167a154cfb102550a7e2c49240852b1d2c77d4293888a0a4636a8049065508e60da80f9047109fe17e82a884e701345c8905315450996799857884c7183c1c1425985e6196a12bc9690b322542126c24d080a100c1f68c84849b1d5c20483f31b4d016e02d804c82df33a40b78d2483db147c7b1416b8eb205cc0b58c5e827740441e48deb0061027e2568ee6809b01345ce809f0a02029a026c04d16ce027c05381ed04ae2e8c09d8b4d049a295c00789fb0a1a2e5c2d987c31f71093609d8b4d013e0414053413b809a2d9c09d82571746425c52b809f014e0e9c4fd91070499095e0f68563009a10f45b3413b83da01345b3813b0266027c053923914ae04dc5ce825701da2e8a12bc09f014e04ec0268b6703da04cc91c8a57026e2e740da825713f63efc7ce8041040a027c053804d16ce07b4099923914ae04dc5ce856304fe13b209dc1b5009a2d9c0f6813b0d862e8c12b89fb001e295c7e1826b1f4104ee0da809f014e07b412c8a5704c62e8c09d89fb068645bc38386fb239a2e5c81c82648277027c053813b04cb14045ce413b83da01345b38f9d0aa6413c04f8563207204ea131c25914ae06d40f6834522de1c1c6e687b30f9240645ce90391fa509660da81ed009a)) (q (ReplayFast.packedGroup 6 0xb3416440b785ea245c101818680eb147428f807480b3016405b8d31046234fa05bc275047e34b203acea909d1016669e8d2f046e352a016c05912fe00b45d0898880b302dc1bf802d1312000c053817b12821924316805912ba06d403a89a882f700b44c48369067a05ec12389a282f7070c016898906d202dc0c887f10006029c21a815b038a1d143a38dcb0f66408435f87350cda1734337862312d2169c0bd899d13523a34870869b036a38244ae41c5805a0e644c441c3816e00b44c486f90df6372c3a3902120461cd4108866d134625a416e815b20e905ee6fa90c1220211ca05bc0b712ba2544016819f131102de1338256805b00b44d184f7133a00b44d18003014e02dc4a885651dc2097a05bc02d134606bc0e291b2805b05ec0018563014e15440168951032248e484b81ab12fe015433a8025038613841f082bf1ef615da016c003036e250436189a906961fc405b802d133a06d47e883a70f623eec4bf417b8006158c05385510af101d6175864d244201d40bd432d889612fa079c0f322050c9e2a7868f0655019e03384d709a633c218cc28518c90c5e633823318c90c5681e80ae802b005401b40c38382030c69e4313849a08cc6d140218a9e12747fb80210a6d0c2e22b8f208613158c73a430781a2033c032923885930b24698416d98c605b467142eda27a3d2c23342e98aaa00547d9803685cf165c88d42e5869e3e5a171c4ef0826027a170c39f1f650b7e12f800085b712b47d942d59bf60afe15f8d3f046634c2166c285045234ba164c1f91a950b1e69d82851abd0afe12682851a590af67d982bb8a3e12b47d689108573496c13842b5860e1e52158c2b1047a08cc6d042b19b3207e46d442938a9e375a143c56303da13c404f41d18a4207420f4c1e919cd00161ff8004850b0ff4002427f8a12001213ac3f9000909ce202800484cb13fc002425f89fa0012129c3f3000909361f88004847f0fbc002423d87da001211bc3eb000908ce1f4800484630f9c002422f88120012114c4030009005e87d8016844f0d3413f41bb8ab206ea06ec55901b9087e270857a80af0c8402b420b8b72087a063c0c72401075e00381d6841305fc11341ff9bf6489c06c41f987ee00120fbc50b0009077e24e81f11dea050c04141d98bf614da0eac42100ba12347a741cb8ac6099203bc0770009071606089508383121400241b7814e19244ae908902ad06a62bf8ee6834f1cac0fc406f98f201bc62d8c8a83331a0c057418583120ea40534139800a13a471f843e820b06040fb40e7939e16644dc40dd8caa445206cc0dd084a0012063c55300e5030e1e9800480df036c06c8c5680bb108c126800480a710fc0024021812a0ac200bc72d00dd004e28a8005800a000c00b85650b9e000c00b85a31722004c02989f5236e2e0200bc00301861b0c09c8a4d002e01742e4802109221d4202ec05313ea293400180c3208617fc0ab8aa3068e02843349034802f000c06186c300ba004c00b805313ea082c8df81df0452172454e8e8d14f50086010850116fd030e09c801300a627d406186991721030e02e805313ea004c58f8017030a293400180c100a627d47f28673016e2c6202ec05d0026000c00b80c30d8638ec02989f5014e262c2e490e112a9030e02e8a4d00a627d45c880c3074e2d12061c05313ea2e441a58017020a3ee481d898a80bb293402e853b00a627d41d380030d8600845c180030d86005c4c88b6d018e2e3202eca4d0026000c00b805313ea2d1406180f72362017436180e680bb017400140c3818629345a28003002e014c4fa832b0cba02dc073c1051321004e00180132322168c52640138332069c0d48a4d0272039c37c8dd10df6000c02989f50e5202dc0098b188353066409c80e70df6014c4fa81a723ba29240098b16834f066409c80e70df62c7c0098a4e833306640018139034e3ba471d41a78006000427b81a70a9e2e1a0d3c0031d4e06660018565033104e600b898e81cf000c09c80e7034e1be46e580170b4606a40db9019131906de09c800301ce069c00b85a303521be46e88729171506a64a385011495069e00b89910a022e3209cc7030f7a000c02989f502721b0c3188b9082730a0c09a801700a604ac001820b19b104d681c800281cf1c0c3de80530c6227d2070c0a3088d00be1438a8c802f000c0708017207203b40738b45026a0bfc09c920d005d04e6853820f0f1904d600b800301da038481c813881cf0ddc17c8f970a76053c18d8665030e0b44104878c802f000c070805313ea04d41a180c306ee0be47cb8fe720a20d3c00b8a4f154a174c07340178506193413a8d6f1ca207fc00b41398cca10ec6b7413581c22c7429d80c281c3038408ac6c30005038608a90f5000203840db856509ee2e24839866a81c3045487a800101c22d14001856506de04d41368aa2826b13dc0e58b81170e07043354115972203845a280c30d8a293402989f51f7202dc3e1906b170d038600186c31fce2e44526805313ea0e9c474802d0271014e029855f000a0d4400180e1022a00547cb9051000207047734115931e04540018053018e2db401b4115800a003c52640e180a6000c06180c78ac6173a029c053000b00145af405da072030a029c00f149a2e0409a8002802704141c58b44800b001491a8052800b) (ReplayFast.packedGroup 6 0xe7c1db8bbc80e7000c01d869b0a52148c2bc83330a6614bc16386c703920e7c039841901d230cc34e852906521a6c197852f0d2e1a446258c4d059e029a074c3290d360cbc928923f0bae029e05382d1029e05e402b8294814f1a6c9068595228604747634073876e49445e5403b800614a419985330a5e148c2bc82c7082643340c381fd247e30d4619402f8e361ae2014c0030a520ccc299852f0a4615e416381c90052104c35380a704062ff45f6879717e100a60018533066614bc29485230af20724053802f000601cc5ef82830a520ccc299852f0a4615e41638bbb024e0a8c60787130b6200a40ee87170eaa17845fb8417076900be0018533066614bc29485230af20724053924d06621a6c01d807317be00bc0958f23049e2f4c072ce67009901ce0b98bba8077000c29983330a5e14a429185790392029c1638413007601cc00185290a4615e434d924a80e71a6c30d8c07049202c407c8bde8077000c05385290a4615e4926833106660ca434d852f005e04ac467803b1e4600640758073049e095410380e50446032c5ea40e5826e2f8a06fce6b1e2502ae11580aa817f338c26a8d1c8177120c02640538842014a055cdc1000500860018563004102760038eec801b007401a81b7011e00341328000801b02ac7ce809b0122055c06f809d042600d40db800d04d618bc007810b02dd027600780ab011e00d40db85551f7e3e740c780bb00aa09b42b18041089a027429b40bb811e02440e08c68801b02ac0478035036e3efc7ce80410aaa0244007818f001a11440ab8c5904da158c2bc8577089a0b1c04ec49d03ee2972047c26d003a00d40db80db015600d40db8fbf1f3a01042aa801d001e3b9c2b181ab089a15e475991c1073e023c0748e5d04d6055c317862702dd023e1358157011e02fc5ec408f8c5e186c065810b189d00d60558fbf1f3a01042aa801d06a2063c07182e920d216fc00a8ee7020e0e5c1cf8563089a02740d58415011e00d404380ba806b00540208035054e05e40e9409d8ac60e7c1cb82c7002e052c153808f045a008c0c38063042e0afa048c01d022e02440db82e9073e027201ac665089a063c89b861b0922023c01a409d812206dc03880150aaa3b9c17480bb0ae23e747df804101c616fc834801d06a2063c0c3822d013a023c30d8665008211340388491072e00d61538537065e493401a84e908220f5c20585c702fd02462aa8fbf1f3a003c0b38077012204fc2b181ab0af20e7c0728e5d04da470201ac595006a05fc340863d03b104fe0488683003a0322048c0910aaa007417080db8a020002048c0e5024e3efc7ce800d06a20ddc1d0807702ce05dc65980db1a3e1234048813b8a02081a048cf9d1f7e01042c5809101d1049e0bb8bf081d3158c7ce8fbf008215540c7853704860812072c07102ee05b205dc01505f21eba055c117003b007409f9033085602ac22d857c815700741a88b37003a04fc1749063085602ac8f6856106a244dc0478ead238206dc04d86b50d36003c0c7863b02be0cd41b083790726055c09f857d02de11f408580bf0e4102ae7fc801d803a055c128800f01a100760a886c3001e007204ec79f1e921df405580eb1d72008c0a6801480eb16f43684073894a244201cc1950326008a00bc017092a02ea00bc07500aa02ec01c814f0ac615cc07482fb080e432c7fb8911007601cc296809d002e052c15f82fb0592039203ac0bb00ea40e424a40758176053c093849505d23ecc16d8181030e01d40e1867d1e3a3982093c0bb029e0af424a40bb817607046aa40e5816e049c2f740bb829e02ec27780e5016e0172072c14f018f0a1c00140bb829e02ec17d84068177053c72b80bb05ae0be404f86cc817701540a7867d09c613747308011000e02dc06c8083030e060417c80bb07aa117c2c986cc81771b4c1e5823f097d02de1648e3e8107020c624822f178d020e1398229179100e6063803920a207ec0414039816e00e43634083818e01540a780e50cc900e606381ad0ac602dc0a785530d561abc2bb8491010603a405d8147007242541ef8910817700fc09d4039894a051c8c18039025e0bec8654083818e158c2a98577092201540a780bb093a169c7fb86550cb2020c33e8fad037217bc0b8842d098609d473a4147818e01540a780e58582039483d40c78382051c0ab849504a2096a05bc13f207202dc17a833b0cc902de3d7814f057901ce0398fb3029e0bd420380731dce13bc33d81e30922031c05b86c6818f098c06340e5829e158c17a840709d614b427782bd03c60a9478080e505ea18bc10191ad122e0c9436385fd03990cee2a98fb283f73ba42b1814f05f248c477a81870bc607ea175c06105d50cde36181ac81c741a4071431986d2371c810431784ee0bc41a691450199076604681d88487063c1a6837704ee1004121808f226d0bae2a780890962002a16ec2c90bdd0b3618b800504a634b2164c5ed042a16e42db821705921a5c69b800518e10b2663180051a350b1e2b9847e8577161411f80111cc109d65fa80050461095e3558fa6811b023429b4247830a1b4c06c41398b2a13842738138847f161c1e18432846f281407c80fb965e03ec4ee4231863231aa108c20d019901ce03985510386071600980a6838701cc0a782f50576061a0bdc2c70ae6)))) (q (q (q (ReplayFast.packedGroup 6 0x3e148f98119214d038e1198186800b00140c3818901d603a407681770cca06b4114817d01c6044c22681a3043e02ba0d6c66501d604bc024833b00a500160dd8187029a062407580e902ee18d40d58005023605b2002c12f0092001208ec491048d04660c48187029a042408c834d029e03a40ef811d035606b419b41df832a05dc02980d909be139c09b80af0c7602320ddc187029e062408e805309ce02bc31d84df029a03a40bb8173026a19040ca81df072e04d208ec187029e06247a78049015e13840dd8173023a04d41408397030e08b40ca80e902ee077e1ce808c837701242ca83ce81d3148c014824280b31a0c01286730999007e8ad801e807f0e1c104861a803f06ec0748055007e007c08e81df0602060c03081eb00b2049c22584b7041a2eaa02cc1bb03be01ec6fd8059014d06ee00f803f229a06ec22b81ec83bf04740c482ff0d8e03a20b6c1ad03bd03a6180817305ea01646f98dfb1abe09346a440598602085c6f9401f80b2085c08e8173066214940a584cb0cba1b1c02c811d0602060c030801f013e37ec1988525042a03a4108816481d30dec13980e880b304741808188807f12440b9820500b2453408e81fb03da0bfc8c08331007e37ca05fc16d002608c420980bf066a081c695423182a2078c09d421584e20b3c00040a1842a399c05089fc842b399c5574029864200a2074c67301d1001e06c800700b903e624e810101f1084e14c812a81d30c4c6cd82851b59029e05380e883ff05dc2758f3909d906a602e841f009206a2047c08f04e1071608b8242837f197407b8264837b04540a8417d81660052098c1bd037e0e046bb40fb81f60a0c07e823681f303640b78004803f05cc088801e81a71a6c24e8177048205ec2c5403180620b7204ec49d23b5022624e81008107045c0984081849a2fea031c5db05b90166041805905ba12442ed80f880b30164044808309220364031808080b3020c24880588113020c248805900de07fa041c083073e12448a0817303f607b412b40839f4a19440c2407d826e049c03e8f22800b08c411780051a61020604480810389001e003809d1cd1001e06983db00aa12740bb8173010614dc15d83cb0ea6001c0be40d381a60f1c3fb83c90b0a1eb402e41cb82ee05cc25840318426176411e80310ce609c436381ca8097354468f8c691a7a012c67e4031847a084c08b8031048604b2018c491042e08540c482cd08ae112c08b869b1c2601243598031230a049c18f84be847b08f410b82cc847b085410b81891c2609542ec8049230a0a9c37a800084271764012420ba41a38da0d6c177045a13840bd407b80f606b40f58087010207241058deb04261e320e4c1e3026a1274248844b039106b610b823d010e084c7d68e36806b00d40d6423d842e021c15f423389ce38da10cc1770a6106a62dc81a882fb05cc149808300120b620bdc10b032a387a083c0e10ec21da46e88703056904060bb82dd016e1b9204fc49d066101d616e80b7020101be1198243022e042c04f833f03c601d411e838705ba186c0bb824b00de09a40ce406f883e061c0fe847b01a201bc3488024813f090c0f18075047a054406c817d02f2027c780878c80eb01d42dd817b05420864121810b022e078c0838ef10b5d041e10682a080eb0a8410c81830486042c0f18075022e0cfc19d841d020d05ee15082430216045c19f817a820f041c34b82b0867f0e1c04382dc82f7090c08b81e30cca0a8410c8183021601d40bd841d0677139c05742198486042c0f18075010e08640bd42a1831205441cf82a0847b0124738423386060a82083c233047a041a119cd7b046635f219bcdeb015d0c562f1831480070cdc00140e381c6000a175c2eb000505ee0bd800285d30ba40014335a462000a171c2e300050cce488800285270a4c00143319e86000a184c30900050c1e1838002864f0c9c00141d583aa000a0d5c1ab00050cbe2fb800283a307440014235846a000a0e5c1cb00050a461488002816702cc00142a98552000a195c5a300050ca621b8002813f027c0014325a05e000a076c0ed000506a60d4800283db07b400143199f62000a0cec19d00050bd67d9800282c3058400141ad835a000a170c6d9000507260e4800285b7365c00142d78ada000a167c43d00050a861508002858f169c00142c18b02000a15ec61700050a9e5e0800282d305a400142a5951e000a151d0b700050a1e43b800284eb1b5400142738b56000a132c32b0005098e7df800284b748e40014255979e000a128d0f70005093e908800284873b9c001423fa0a2000a115d043000508a67ce8002840b3fbc00141fb9da2000a0fccfe7000507de714800283c73ba400141dd9dc2000a0e6c57f0005070e7538002836f19ac00141778ac6000a0b9c54f000505c62b2800282df123400141518afa000a0a5c5790005051e2bb8002827f15d400141378ae6000a093c5710005045e2a9800282171544001410783f235e207cc0f91a7a08cc69740f9847a07e469640e99a7a08a469f40a7847a09346a5408f8ce60c62039c90d000500a600185290a4615e429983330a5e0b1c014808f0077000c34d85290a464172014c0030a520ccc299852f0a4615e4163869f0d3a00a42cd80030d3614a42918579066614cc29782c70d8e072401d807300e2) (ReplayFast.packedGroup 6 0x3e600082da81db000416740e9800246aa071c0010bc90366000853681af00040a540d5800204fa043c00104ba021a019c00108fa00ca068c001036d001e1eb85db0396001a064c5f90c51031e3498d66816f1b1c15140b5877605bc34d921d06921cf4184402582920092059c15d1f4502c613586a2815f072c07c40a780020b02052c00103b90116000804508be02d2050c1731855000e001871c811f000c5ab4043808647d2015c02b0301023601482868007000c174408982e6131203dc38102e901b619a82a701d63b5c31588cf0cad018e13282750782102c76b807a804700040b9803109763ea200ac0230506005407d8665000a04ac3278cd480472eb400ac23b1406194c07e82830cca0014354400182ee008c1038063002a11c4000406382ee0a5a02dc203122d008e00a850100cd005600a8023067a05dc047402382e2016c5224015804605c402d8177002a26e202dc1770571009601581868047008c0608024804700940118d73129e00960b88a4502ee09c481187cb0dbe05c40458950804705dc096401f8822018a008c173003e05dc24e81e300520234050806d00b614dc01281ab004600440a981f0804703ac72e8023012a0942012c49d02e605dc29b80eb011207c4012408982ee165409c832d0795016e036808d0142007c0c885f51fd20294044805a814b06ac75190d480db023405081e302ee04d424e8173013e099432f80a5032a064c29a802303e201b4267858f0bb20c2c02d82bd00920612052c029069a05cc29b844b030a0e5414d81d88143007c77781250322027c1e081c8811b078c014849d02ee0d340b982f106ee09dc046858b0a7e04940c2408d832a0232029c49f097219fc2ec8052813b0d34128802f221102660f18029058e0cd42f1849d02ee3c5c1a6817307b206ac205810504ea0494267829d00460ddc0ca81d8812f04543c040939cc6177a043ce650a6d001e24880068103021403f802280f70274199407582e204c2037c27100cf0014016405d82ee08d202dc05d049a016a02ecbc904a6310a02dc22f178501662508330809f09c412a800080970d3412d825100ca469a024c39f0295010e0bc802a8083038c08d817702d900ae043802b00f637ea015c02b00aa00140208127026e124403d8271009207a467282bf0102010c0c182fb0d05012603d800504e202dc6724043889614dc19690408083031c02180b70081010e00280c704e20704033402b808601ec0a88413000a00ac1384043800a01ec1388dfb0057352426a8cee804b008c2178490800b009410b802b037a0c0c002878d1c6e0a5477d801f207901066fd80a6806702ec0858146805700ac0128005045642d410b808705a900ae0128087000a0b7a012c3030056009400281871f32014c0c48e130f1900ae0028015004a00ac02e805302de00cc1cf839d024e04dc1db8189030e01240758041025e0efc021826d03cd010e012802b00a600cc1cf8189000a00540c380eb009201740b7839d024e04dc1db8041025e12e41cb8029033202940ca81d90596086a020c005003e3e141e782ab062e161c13d850708660944008816480670094015805d02de014c019801f05fe412c7c283b723e500ce0128005006607e4195824f0cca1a0c409403383a20094015805d02de014c002801500660be41728f970312061c05c831d00920504052809904d60342019c0050d060094015805d02de0c0c1db80ae80570c0c01540318b2e2a5a017c09304c20c1a015c02b000a392c0128189030e03ac03681fd1c9a00bc0b2832b049e0c52017c37705a60c6c7cb402b800a392c00a8025073e06240c380eb00da07f4015810b02de070c06c81d702ca0eec36b812e805700141cf818700da39342c7859103fa0624075839d072e04547258025005603640148127026e00bc0b2819104a2141c29b84a7003e073c7c991d0805f009436b874b015d00ae1cf8187017607f4012840b1b010096012802b006608fc00280c8804b00ac0028031004a05a4019802e804b00ac0028033005e0014019801504da09ac05c8303030e010400080050c5e016414580248083001419580d5009d00ce020823f03f2001401980150cda02dc0b7826b01a209b40ab80b90c36035c8fd80ca8083001434140338bb200140a881bd016e1a0c14f8efb0cfe1e4c20f83770b2e06246f2826d00920a2475f81cd073a083c13586cb05da02ec025402b8bb60014181802b030d00be00d8206800b0014017810100ea0b7426f823c805f0014076803302e6007c0f1849d0822105c01780730c6e09d2019c303035603b4019826d0c3500ce1368005059206ac043818701da43d4020852d043e128c2cd86610066032c135862f0bfa087482681568083016c0438187028606240d580e902ee01bc05c8041089a010c0d1406f81da001402d841100e617ac0438189030e050c0a7814d026603dc0d580e921ea05dc114868100de165c29a81d10866002404b812f069a0e5c896406f845201bc05880cb08ca0dd429b922f036614e4050819a80df09ac06880d680b706ac0028087031202cc03781a9081a09b405c805a800b01ec181800481c705dc04f83c502d9001607481770312061c0a68005003e0d3408480e3021606ac0bd82f509be046402983230349038e0718005003e04740c481d500a6)) (q (ReplayFast.packedGroup 6 0x3c9448b81211d7a00640c984a100b201e4131811b00ae00fc022803d8446032c0784037800600743418637006200dc7928916806f000c00e80310d06009c75e82108063425401e401d804e000c0b3801d006e0ddc018812104fa0bdc10182d2806300c40018027003a00dc3ea80ed0cc900c600e8031002605cc068841301ae339410340318026009c0b381211d7a00c402c401d80260074153841301a10076009802702ce007402181c5082601242774043803a004c33282e30006009c0b380611cbe39741068226803b000c00e86650faa055400182f1069a003410680431ea100760098003003a08ac0e285bb082613bc03981550c72010c1088666807b19947bf8353022a020a01bc5a5000a0ab2013c03d0006096c00780370506059c0428ed70656005401380da806f00dc053803c806f000c12d82510322059c01b8173036a0d3417e820d232e01040258119093a078c0408029012a0362020c09d0052034201bc037007b000c1288167016100de001800f04b60cac0b380851a1e00dc1a682fd041a085c7a8820b055d00de0018251001e380c136803380060cac007861b0492069c64f403188320342013c09f064e0c4415340078062141a001c013000e000c01382a30d8e043c0204027800600cc013803704e243944f740378006040402380070176009c4f782ef006e01c436e80bd058a01ba01bc027008e27bc05d803701ca0bbc00386ef017a0a941374037800e0bbc01b90970322000c24e8047004e059c02a8305229a1974049807d082e099c7e5803c80ab001c84b869b0322000c0b9849d01b202fc0288159082e037c06e8d8e806f03440014007800a001c52240338d8e0402003c013000a000c019805f036a0ce401389b906be1a6c0c7817302ce0da4161874f0e8a00dc6e587a3093a02d406c842700ee3eac15380bb00aa001c07d91a50192289c229837d021201ac14640779f560b1a02fc005004e26e48838002806700cc0268047800602940094033800a29a4177830f0a92287c01981b504ce1934374900c8067001401389b914d2152417780030066114c403864306520102019c0050006009c4dc812314d20c3c12c8a1e80070014001804714ba00cc3ae8a68808f000c013804700be0bbc50781291405017e013804713dd01761aa924d03ca040a023c0b700070174034824500ee000c1ac82d7085642840438161021a02ac0548501002600dc02380ad07b2017c3068218810f017403b82e104dd01de0028a45000a01a403b804d0b96289a03bc06900ba063c00183590d36045c07a802700dd017601389ef004e280c02e802700ee13e41384077a12e01be5d0845280bb009c00289b8800700140138003137201a40c7869b022e059c2159063011e2d948f680ef0b0610cc06c400380ba0b84001808f156607da02ec05d004e14344f54069814e004a02ec16702560bbc8728271212e0c1411c8cce80ab1a6c08b8065010d01463c68e37075207f40ea403d818e3562013c03d00a2009c352851b0e8a372c133873515e901460028027007a0cf41778051036a1a9452e8cad044246945d3866d169e056c17990fc80a30bbc0628ab5061a12d201ec027006714345b740278066009c17780a5009a0da461b4033804e00cc2f4804c8067009c19e8167006602bc07f403380ee00cc02a802702ce112c0a281cb17720c22019c1c103c631a41388dfb0185009e009803302d2013405d854b014610a402080270df21bfc3d1876505660ecc04f827501ee190c0288b41007a06d43c0917516f5014600282251489010628082708067029409d8005009a2064522819102e6127406c8427000a009c37e87330dfe1d94051854b148a00cc84b8b41088603841d985ff013e09d407b864322ea06845bd914d0369009e8db8051237e2dec0df81b4800b07bc037805d000a2dbc0528040800b01bc013800500d2464427c91c9040e06ac026406f8026009a034c005032e06bc034806f02de2e1409e804d0146329a037c0c1011232e403780ba811301bc0d78005032e02ec026813d0146326a037c10b01a901a6013807702ce03040d78c7504023312013c02700bb44ec6e8874522ae0012013c067004e010605d804d000a041c2ff842900822dbc0448b7b229a06d41ba811e80830014051854b085206348c891bf095e12ac2374027814e00b4033802704be01ba013c0550382030400b8b4124321c2c36d80270922042c13f8b6f093a01040ff833507a201a423b842717ae0362013c1e304fe2dba002c05d004e06bc016800513de067c4e2826701cd017601381c713de009c0d7826b01cd009e0198035018247dc80f802d1ba2114c3a2808b0122026c06091b3006e3f943368fe30c4200d4016802715320e940f9805d0d8e04740598d1101a6000a059c013035e331c7458035031e02cc05a8ea1051d017606091b3006e00d4016805d0249026e0608fe30136099c013409ba3ee37443a28035011600b2048c0c1012208a404d86b0824b2a6408ed1f70e161bb406091130099017602e80128237078411340f388620362044c54b0146062c8db86f90dfe1c0c39f87650f7a12642218df50766190c044404981e601ca000c0010091046600082ea822700040e9410980020762082c0010551040e00081028203000418c40fd8002067207dc00103b5) (ReplayFast.packedGroup 4 0x340078003003a045400c81670256078c15b801300c601b41cf801f00a202fa007c13b00390026001801d022a00640b38191001e096c009802702563b5c06880a5001200a401182910142081c00d81fd00a5009e001825b01d60944032800f02ce009c0b1802f008235dc687402f84d6000a013c00304b60944032800f0032059c0088d0f001209ac067401d803a059c082800d00050076001800d0202000c1a68167238a007401391c30a763972013c167238a000c1788e5d032209441bd808d005e084a00ec1b10033007406880130032106413a8501009d00760028027007d00660028031002600dc00e8637004e000c0b382fd0086011432f804700720064088827900f2430c08d861b007900e624e817300fe021401c8081009206e40bf80f280930f5c33e815f0669011e0918262808b000c006801d008639242e180030062004c2ca80cd010a059c687805a808700140018031004e025c01fc50d14b900c60098037003a000c0188173093a00fc042833100860454001800d02ce00dc0098003003a00c43a5863702e61274042803f06621a0417b83771dae12f410182d08087004c0b3832501f23b5c0894037803a00dc14a80ed000500fe20c8ec5022a035201bc005002600dc001801d0d060ddc31b802702ce025c13b865f05e2))) (q (q (ReplayFast.packedGroup 3 0x417c1cc4009800600ea003c0fd0007019c000c005000600040b9803e800701a4001826d003200241d4800301da098c003801501720bf40194007800609440c880ed003200240b583a902e6034406b80290736002c006832f000e0362006c17300060dec00681670a5a1274071400b805205cc001837b01d20644006801902ce004400580e31e6e3f644be400d801a05cc000c0090032000c00083a8801b003c00680030656002413180150369003e001800d212e096c128832b032200240b3834d05e2033413b8057080201ec02e82e71ea50036002803e8013004c002800d0012003c01f80190006004404c400d8006) (ReplayFast.packedGroup 2 0x524002400d8006000484680048007000c0fa800103f20012005c0350001001e0c88005800600145228369000e259c0028001006a26e2003c005000e002c0b78001006a1d1c37d804d231e26e2005c003000a000400586750ce609c400b8a3a80030004016400b800a000c5228001005a0da401a80051372)) (q (ReplayFast.packedGroup 1 0x4bc009800d0012003c0018007000a008200ac00f00560002002c00f00ea0012009c00d1566000c0008faf000900460018005004a0002007c0030002) (ReplayFast.packedGroup 0 0x6000418080108007005400980050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26713 : (runProg 6 (evenMask 217) (s26713,get4 s26713 0) p26713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h56 h60 h63 h64 h72 h80 h84 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s26713 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4124,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z5173,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1834,(R (R Z6318 u16 16) u80 80),Z1834,Z1834⟩,Z2743⟩,⟨⟨(R u84 Z181 84),Z4383,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1304,Z5437,Z1304,Z1304⟩,⟨(R u39 Z2032 39),Z6842,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z478,(R (R Z4605 u56 56) u120 120),Z478,Z478⟩,⟨(R u84 Z1453 84),(R (R Z5582 u56 56) u120 120),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z7406 u16 16) u80 80),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3456⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5000,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1593 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),Z7706,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4166,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1065,Z5222,Z1065,Z1065⟩,⟨(R Z1868 u108 108),Z6364,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2787⟩,⟨⟨(R u8 Z261 8),Z4448,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1346,Z5468,Z1346,Z1346⟩,⟨(R u109 Z2116 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3158⟩,⟨⟨Z503,(R (R Z4680 u56 56) u120 120),Z503,Z503⟩,⟨(R u93 Z1488 93),Z5618,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3506⟩,⟨⟨Z714,Z5042,Z714,Z714⟩,⟨(R Z1655 u80 80),Z5809,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),Z7745,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4208,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1121 u24 24),Z5262,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1945,Z6548,Z1945,Z1945⟩,(R u113 Z2939 113)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4506,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1380,Z5509,Z1380,Z1380⟩,⟨Z2181,(R (R Z7079 u16 16) u80 80),Z2181,Z2181⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨Z541,(R (R Z4917 u56 56) u120 120),Z541,Z541⟩,⟨(R u29 Z1505 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),(R (R Z7456 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3596⟩,⟨⟨(R Z774 u80 80),Z5096,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1753,Z5992,Z1753,Z1753⟩,(R u113 Z2556 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4247,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1177 88),Z5298,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1969,(R (R Z6779 u16 16) u80 80),Z1969,Z1969⟩,(R Z2993 u124 124)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4564,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u60 Z1417 60),Z5537,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2231,(R (R Z7294 u16 16) u80 80),Z2231,Z2231⟩,Z3341⟩,⟨⟨Z560,Z4970,Z560,Z560⟩,⟨Z1553,Z5715,Z1553,Z1553⟩,⟨(R u109 Z2365 109),(R (R Z7480 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3671⟩,⟨⟨(R u84 Z920 84),Z5131,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1815,(R (R Z6234 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2613 113),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4142,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1025 84),(R (R Z5179 u56 56) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u44 Z1838 44),(R (R Z6336 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z189 u72 72),(R (R Z4407 u56 56) u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1317,Z5447,Z1317,Z1317⟩,⟨(R u8 Z2043 8),(R (R Z6886 u16 16) u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z488,Z4615,Z488,Z488⟩,⟨(R u29 Z1470 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3463⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5008 u56 56) u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5772,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z7721,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4174 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),Z5235,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6392,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z281,(R (R Z4455 u56 56) u120 120),Z281,Z281⟩,⟨Z1354,Z5475,Z1354,Z1354⟩,⟨Z2136,Z6984,Z2136,Z2136⟩,(R Z3183 u61 61)⟩,⟨⟨Z507,(R (R Z4693 u56 56) u120 120),Z507,Z507⟩,⟨(R u93 Z1492 93),Z5623,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2320 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3536⟩,⟨⟨(R Z720 u80 80),(R (R Z5052 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5843 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2527 49),Z7773,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4216,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1135 88),Z5270,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1950,Z6606,Z1950,Z1950⟩,(R u60 Z2957 60)⟩,⟨⟨Z343,Z4527,Z343,Z343⟩,⟨Z1396,Z5514,Z1396,Z1396⟩,⟨(R Z2185 u108 108),(R (R Z7173 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z545,Z4928,Z545,Z545⟩,⟨(R u29 Z1509 29),Z5674,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5104,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1760,Z6006,Z1760,Z1760⟩,(R u49 Z2578 49),Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4326,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1229 88),(R (R Z5308 u56 56) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1975,(R (R Z6785 u16 16) u80 80),Z1975,Z1975⟩,Z2997⟩,⟨⟨(R u1 Z408 1),(R (R Z4573 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1425,Z5546,Z1425,Z1425⟩,⟨(R Z2236 u108 108),(R (R Z7303 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3359⟩,⟨⟨Z567,(R (R Z4975 u56 56) u120 120),Z567,Z567⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5723,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7484 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3679⟩,⟨⟨Z936,Z5139,Z936,Z936⟩,⟨(R u44 Z1820 44),(R (R Z6296 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R (R Z2651 u20 20) u56 56),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4151,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1031 84),Z5209,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1850,(R (R Z6341 u16 16) u80 80),Z1850,Z1850⟩,Z2778⟩,⟨⟨(R u65 Z227 65),Z4426,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,Z5454,Z1327,Z1327⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6932 u16 16) u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z495,Z4656,Z495,Z495⟩,⟨(R u29 Z1475 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u44 Z2260 44),(R (R Z7417 u16 16) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3488⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5019,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5784 u56 56) u120 120),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z7730,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4183,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,Z5240,Z1101,Z1101⟩,⟨(R u109 Z1917 109),Z6444,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z293,Z4474,Z293,Z293⟩,⟨Z1358,Z5488,Z1358,Z1358⟩,⟨(R u44 Z2152 44),(R (R Z7069 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3202⟩,⟨⟨Z511,(R (R Z4714 u56 56) u120 120),Z511,Z511⟩,⟨(R u93 Z1497 93),Z5638,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),(R (R Z7447 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3564⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5064,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5855,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z7806,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4227,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,Z5278,Z1148,Z1148⟩,⟨Z1957,Z6696,Z1957,Z1957⟩,Z2964⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4538 u56 56) u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1407,Z5525,Z1407,Z1407⟩,⟨Z2189,(R (R Z7192 u16 16) u80 80),Z2189,Z2189⟩,Z3318⟩,⟨⟨Z550,(R (R Z4933 u56 56) u120 120),Z550,Z550⟩,⟨(R u93 Z1529 93),Z5693,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),(R (R Z7465 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5113,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,(R (R Z6042 u16 16) u80 80),Z1765,Z1765⟩,(R u49 Z2589 49),Z4055⟩⟩,⟨⟨⟨Z141,Z4346,Z141,Z141⟩,⟨Z1254,Z5424,Z1254,Z1254⟩,⟨(R u39 Z1987 39),(R (R Z6790 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨(R u65 Z446 65),Z4582,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,(R (R Z5555 u56 56) u120 120),Z1440,Z1440⟩,⟨(R Z2240 u108 108),Z7362,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3399⟩,⟨⟨Z579,Z4981,Z579,Z579⟩,⟨(R u29 Z1567 29),Z5736,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2469,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2469,Z2469⟩,Z3688⟩,⟨⟨(R Z960 u20 20),Z5146,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u44 Z1826 44),(R (R Z6308 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u49 Z2682 49),(R (R Z4105 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4156,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1035 84),Z5215,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1857,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1857,Z1857⟩,(R Z2783 u120 120)⟩,⟨⟨Z244,Z4436,Z244,Z244⟩,⟨Z1336,(R (R Z5460 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2083,(R (R Z6937 u16 16) u80 80),Z2083,Z2083⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z499,Z4666,Z499,Z499⟩,⟨(R u93 Z1484 93),Z5611,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2301 45),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3496⟩,⟨⟨(R Z692 u16 16),(R (R Z5025 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u88 Z1643 88),Z5800,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2516 113),Z7738,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4198,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨Z1937,Z6528,Z1937,Z1937⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z297 u72 72),Z4490,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1365,(R (R Z5495 u56 56) u120 120),Z1365,Z1365⟩,⟨Z2171,(R (R Z7074 u16 16) u80 80),Z2171,Z2171⟩,Z3209⟩,⟨⟨Z531,Z4911,Z531,Z531⟩,⟨(R u29 Z1501 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R (R Z7451 u16 16) u80 80),Z2329,Z2329⟩,Z3575⟩,⟨⟨Z768,(R (R Z5069 u56 56) u120 120),Z768,Z768⟩,⟨Z1737,(R (R Z5970 u16 16) u80 80),Z1737,Z1737⟩,(R u113 Z2551 113),Z3877⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4238 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1169 u24 24),Z5283,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1963,(R (R Z6733 u16 16) u80 80),Z1963,Z1963⟩,Z2989⟩,⟨⟨(R u8 Z357 8),Z4547,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1411,Z5532,Z1411,Z1411⟩,⟨Z2205,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2205,Z2205⟩,Z3328⟩,⟨⟨Z556,Z4960,Z556,Z556⟩,⟨(R u93 Z1533 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3642⟩,⟨⟨(R Z905 u20 20),Z5122,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1800,(R (R Z6112 u16 16) u80 80),Z1800,Z1800⟩,(R u113 Z2603 113),Z4070⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4362,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1286 93),Z5432,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6831,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R u63 Z3018 63)⟩,⟨⟨Z471,Z4595,Z471,Z471⟩,⟨Z1445,Z5572,Z1445,Z1445⟩,⟨(R u44 Z2246 44),(R (R Z7401 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3451⟩,⟨⟨Z593,Z4989,Z593,Z593⟩,⟨(R u93 Z1581 93),Z5745,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7688,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3735⟩,⟨⟨Z979,Z5159,Z979,Z979⟩,⟨Z1830,(R (R Z6313 u16 16) u80 80),Z1830,Z1830⟩,(R u113 Z2719 113),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4130,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5174 u56 56) u120 120),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u44 Z1835 44),(R (R Z6328 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2744⟩,⟨⟨Z182,Z4386,Z182,Z182⟩,⟨Z1307,Z5438,Z1307,Z1307⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6848,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z480,(R (R Z4606 u56 56) u120 120),Z480,Z480⟩,⟨(R u84 Z1456 84),Z5587,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u44 Z2253 44),(R (R Z7407 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3458⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5003,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1604 u127 127),Z5759,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2505 49),Z7710,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4167,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1070 93),Z5229,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u108 108),Z6366,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u63 (R u39 Z2801 39) 63)⟩,⟨⟨(R u8 Z262 8),Z4452,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1349,(R (R Z5469 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u109 Z2121 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z504,Z4686,Z504,Z504⟩,⟨(R u93 Z1489 93),Z5619,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3525⟩,⟨⟨Z715,(R (R Z5043 u56 56) u120 120),Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5812 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z7757,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4210,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1124 88),Z5263,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1946,Z6578,Z1946,Z1946⟩,Z2946⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4507,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1382,Z5510,Z1382,Z1382⟩,⟨Z2182,(R (R Z7080 u16 16) u80 80),Z2182,Z2182⟩,Z3306⟩,⟨⟨Z542,Z4924,Z542,Z542⟩,⟨(R u29 Z1506 29),Z5666,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),(R (R Z7457 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3613⟩,⟨⟨Z776,Z5097,Z776,Z776⟩,⟨Z1755,Z5994,Z1755,Z1755⟩,(R u113 Z2557 113),Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4314,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1180 88),(R (R Z5299 u56 56) u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1971,(R (R Z6782 u16 16) u80 80),Z1971,Z1971⟩,(R Z2994 u124 124)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4567,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1419,(R (R Z5538 u56 56) u120 120),Z1419,Z1419⟩,⟨Z2232,(R (R Z7296 u16 16) u80 80),Z2232,Z2232⟩,Z3351⟩,⟨⟨Z562,Z4972,Z562,Z562⟩,⟨(R u29 Z1554 29),Z5718,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3672⟩,⟨⟨(R u84 Z923 84),Z5132,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1817 u103 103),(R (R Z6236 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2615 113),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4146,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z5183 u56 56) u120 120),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1845,(R (R Z6337 u16 16) u80 80),Z1845,Z1845⟩,Z2768⟩,⟨⟨(R u1 Z195 1),(R (R Z4408 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1318,Z5448,Z1318,Z1318⟩,⟨(R u8 Z2045 8),Z6890,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u60 Z3056 60)⟩,⟨⟨Z489,Z4651,Z489,Z489⟩,⟨(R u29 Z1471 29),Z5599,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 Z2257 44),(R (R Z7412 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3464⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5014,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5775 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7722 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4175 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),Z5236,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6396,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z282,Z4462,Z282,Z282⟩,⟨Z1355,Z5476,Z1355,Z1355⟩,⟨(R u44 Z2140 44),Z6987,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3195⟩,⟨⟨Z508,(R (R Z4694 u56 56) u120 120),Z508,Z508⟩,⟨(R u93 Z1493 93),Z5632,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3538⟩,⟨⟨(R Z721 u80 80),Z5058,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5845,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z7774,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4218,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1137 88),Z5271,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1951,Z6664,Z1951,Z1951⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z347 u72 72),Z4531,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1400,Z5516,Z1400,Z1400⟩,⟨(R Z2186 u108 108),(R (R Z7188 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z546,Z4930,Z546,Z546⟩,⟨(R u29 Z1510 29),Z5675,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),(R (R Z7462 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5108,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1761,Z6008,Z1761,Z1761⟩,(R u49 Z2579 49),Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4331,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5418,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u39 Z1980 39),(R (R Z6787 u16 16) u80 80),(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z4574 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1426 60),(R (R Z5547 u56 56) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2237 u108 108),(R (R Z7304 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3393⟩,⟨⟨(R u44 Z569 44),Z4977,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1564 29),Z5732,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2435,Z2435⟩,Z3680⟩,⟨⟨(R Z957 u20 20),Z5141,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1821,(R (R Z6298 u16 16) u80 80),Z1821,Z1821⟩,(R u84 Z2664 84),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z5211,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1851,(R (R Z6342 u16 16) u80 80),Z1851,Z1851⟩,Z2780⟩,⟨⟨(R u65 Z232 65),Z4430,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1329,Z5455,Z1329,Z1329⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6933 u16 16) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z496,(R (R Z4658 u56 56) u120 120),Z496,Z496⟩,⟨(R u29 Z1477 29),Z5606,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z7418 u16 16) u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3489⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5022,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 Z1637 88),Z5796,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2513 113),(R Z7731 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4184,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,Z5242,Z1102,Z1102⟩,⟨(R Z1920 u103 103),Z6512,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z294 u72 72),Z4475,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1359,Z5489,Z1359,Z1359⟩,⟨Z2156,(R (R Z7071 u16 16) u80 80),Z2156,Z2156⟩,Z3205⟩,⟨⟨Z512,(R (R Z4715 u56 56) u120 120),Z512,Z512⟩,⟨(R u93 Z1498 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3566⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5066,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1712,(R (R Z5858 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z7840,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4228,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,Z5279,Z1161,Z1161⟩,⟨Z1960,Z6704,Z1960,Z1960⟩,Z2965⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4539 u56 56) u120 120),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1408,Z5526,Z1408,Z1408⟩,⟨(R u44 Z2197 44),(R (R Z7196 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3319⟩,⟨⟨Z551,Z4952,Z551,Z551⟩,⟨(R u93 Z1530 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3633⟩,⟨⟨Z883,Z5116,Z883,Z883⟩,⟨(R u39 Z1770 39),(R (R Z6044 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2590 49),Z4062⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z4354 u56 56) u120 120),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u29 Z1255 29),Z5426,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1996 39),(R (R Z6791 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R u65 Z447 65),Z4583,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1441 84),Z5557,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2241,Z7375,Z2241,Z2241⟩,Z3413⟩,⟨⟨(R u44 Z580 44),Z4984,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5738,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2475,(R Z7521 u64 64),Z2475,Z2475⟩,Z3707⟩,⟨⟨(R u84 Z967 84),Z5150,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u44 Z1827 44),(R (R Z6309 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u113 Z2708 113),(R (R Z4106 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4162,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1039 84),Z5216,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1860,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1860,Z1860⟩,(R Z2784 u120 120)⟩,⟨⟨Z247,Z4442,Z247,Z247⟩,⟨Z1337,Z5462,Z1337,Z1337⟩,⟨(R u45 Z2084 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z500,Z4673,Z500,Z500⟩,⟨(R u93 Z1485 93),Z5612,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R Z7434 u16 16) u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3498⟩,⟨⟨(R Z693 u16 16),Z5036,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1645,Z5802,Z1645,Z1645⟩,⟨(R u113 Z2517 113),Z7739,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4202,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1116 u24 24),(R (R Z5254 u56 56) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1938,Z6534,Z1938,Z1938⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z299 u72 72),(R (R Z4498 u56 56) u120 120),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1368,(R (R Z5499 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2172,(R (R Z7076 u16 16) u80 80),Z2172,Z2172⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z534,Z4914,Z534,Z534⟩,⟨(R u29 Z1502 29),Z5656,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3589⟩,⟨⟨(R Z771 u80 80),Z5088,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1749,(R (R Z5972 u16 16) u80 80),Z1749,Z1749⟩,(R u113 Z2553 113),Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4239 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1172 u24 24),Z5292,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1966,Z6737,Z1966,Z1966⟩,Z2990⟩,⟨⟨(R u8 Z360 8),Z4555,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1412,Z5533,Z1412,Z1412⟩,⟨(R Z2215 u47 47),(R Z7247 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3335⟩,⟨⟨Z557,Z4961,Z557,Z557⟩,⟨(R u93 Z1534 93),Z5708,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),(R (R Z7476 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3644⟩,⟨⟨(R Z906 u20 20),(R (R Z5123 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1812 u103 103),Z6116,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2604 113),Z4074⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4370,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1287 93),Z5433,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z6838 u64 64),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,Z3041⟩,⟨⟨Z472,Z4596,Z472,Z472⟩,⟨(R u84 Z1447 84),(R (R Z5573 u56 56) u120 120),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R Z7402 u16 16) u80 80),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3452⟩,⟨⟨Z594,Z4991,Z594,Z594⟩,⟨(R u93 Z1582 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2485 u80 80),Z7689,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3737⟩,⟨⟨Z980,(R (R Z5161 u56 56) u120 120),Z980,Z980⟩,⟨Z1831,(R (R Z6314 u16 16) u80 80),Z1831,Z1831⟩,(R u113 Z2726 113),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4134,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z5176,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u44 Z1836 44),(R (R Z6330 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2752⟩,⟨⟨(R u84 Z183 84),Z4395,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1309,(R (R Z5439 u56 56) u120 120),Z1309,Z1309⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6850,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z483,(R (R Z4607 u56 56) u120 120),Z483,Z483⟩,⟨(R Z1462 u124 124),Z5591,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z7408 u16 16) u80 80),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3460⟩,⟨⟨(R Z615 u108 108),Z5005,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1606,Z5769,Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R Z7711 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4168,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),Z5230,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),Z6368,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u63 (R u39 Z2804 39) 63)⟩,⟨⟨(R u8 Z263 8),(R (R Z4453 u56 56) u120 120),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1352,Z5471,Z1352,Z1352⟩,⟨(R u109 Z2122 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z505,Z4687,Z505,Z505⟩,⟨(R u93 Z1490 93),Z5620,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2318 109),(R (R Z7440 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3528⟩,⟨⟨(R Z718 u80 80),(R (R Z5047 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5838,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),(R Z7758 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4211,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1125 88),(R (R Z5264 u56 56) u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1947,Z6580,Z1947,Z1947⟩,(R u60 Z2947 60)⟩,⟨⟨(R u39 Z320 39),Z4518,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1383,Z5511,Z1383,Z1383⟩,⟨(R Z2183 u108 108),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z543,Z4926,Z543,Z543⟩,⟨(R u29 Z1507 29),(R (R Z5668 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5098 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,Z5996,Z1756,Z1756⟩,(R u113 Z2558 113),Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4318,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,(R (R Z5303 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1972,(R (R Z6783 u16 16) u80 80),Z1972,Z1972⟩,(R Z2995 u124 124)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4568,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u60 Z1420 60),Z5540,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2233,(R (R Z7298 u16 16) u80 80),Z2233,Z2233⟩,Z3352⟩,⟨⟨Z564,Z4973,Z564,Z564⟩,⟨(R u29 Z1555 29),Z5720,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3675⟩,⟨⟨Z926,Z5133,Z926,Z926⟩,⟨Z1818,(R (R Z6293 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2616 113),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z5185,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1847,(R (R Z6338 u16 16) u80 80),Z1847,Z1847⟩,Z2769⟩,⟨⟨(R u65 Z221 65),Z4414,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,Z5449,Z1321,Z1321⟩,⟨Z2067,(R (R Z6902 u16 16) u80 80),Z2067,Z2067⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z491,Z4652,Z491,Z491⟩,⟨(R u29 Z1473 29),Z5601,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R Z7414 u16 16) u80 80),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3465⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5015,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5777,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),Z7724,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4176 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1091,Z5237,Z1091,Z1091⟩,⟨(R u109 Z1905 109),Z6416,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z290,Z4463,Z290,Z290⟩,⟨Z1356,(R (R Z5477 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u44 Z2150 44),(R (R Z7053 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3196⟩,⟨⟨Z509,(R (R Z4695 u56 56) u120 120),Z509,Z509⟩,⟨(R u93 Z1494 93),(R (R Z5634 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3540⟩,⟨⟨Z722,Z5060,Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5848 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z7785,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3866⟩⟩,⟨⟨⟨Z88,Z4219,Z88,Z88⟩,⟨Z1140,(R (R Z5273 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1954,Z6668,Z1954,Z1954⟩,(R u60 Z2959 60)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4534,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1402,(R (R Z5517 u56 56) u120 120),Z1402,Z1402⟩,⟨Z2187,(R (R Z7189 u16 16) u80 80),Z2187,Z2187⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z547,Z4931,Z547,Z547⟩,⟨(R u93 Z1527 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),(R (R Z7463 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5110,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1762,Z6020,Z1762,Z1762⟩,(R u49 Z2586 49),Z4050⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4342,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5420,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u39 Z1983 39),(R (R Z6788 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2999⟩,⟨⟨(R u65 Z440 65),(R (R Z4575 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1429 60),Z5552,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2238 u108 108),(R (R Z7305 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3395⟩,⟨⟨(R u44 Z574 44),Z4979,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1565 29),Z5733,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u44 Z2446 44),(R (R Z7486 u16 16) u80 80),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3682⟩,⟨⟨(R Z958 u20 20),Z5143,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u44 Z1823 44),(R (R Z6300 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u84 Z2670 84),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4154,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z5212,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1854,(R (R Z6344 u16 16) u80 80),Z1854,Z1854⟩,(R Z2781 u120 120)⟩,⟨⟨(R u65 Z233 65),Z4431,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,Z5457,Z1330,Z1330⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6935 u16 16) u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R u60 Z3067 60)⟩,⟨⟨Z497,(R (R Z4659 u56 56) u120 120),Z497,Z497⟩,⟨(R u29 Z1478 29),Z5608,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u60 (R u44 Z2262 44) 60),(R (R Z7420 u16 16) u80 80),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3493⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5023,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1639,Z5797,Z1639,Z1639⟩,⟨(R u113 Z2514 113),Z7733,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4194,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,(R (R Z5243 u56 56) u120 120),Z1112,Z1112⟩,⟨Z1924,Z6520,Z1924,Z1924⟩,(R Z2916 u61 61)⟩,⟨⟨(R Z295 u72 72),Z4486,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1360,(R (R Z5490 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2161,(R (R Z7072 u16 16) u80 80),Z2161,Z2161⟩,Z3207⟩,⟨⟨Z518,(R (R Z4716 u56 56) u120 120),Z518,Z518⟩,⟨(R u93 Z1499 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),(R (R Z7449 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3572⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5067,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1735,(R (R Z5864 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u113 Z2549 113),(R Z7852 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4231,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1165,Z5280,Z1165,Z1165⟩,⟨Z1961,(R (R Z6716 u16 16) u80 80),Z1961,Z1961⟩,Z2978⟩,⟨⟨(R Z352 u103 103),(R (R Z4540 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1409,Z5527,Z1409,Z1409⟩,⟨(R u44 Z2198 44),(R (R Z7199 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3320⟩,⟨⟨Z554,Z4956,Z554,Z554⟩,⟨(R u93 Z1531 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3639⟩,⟨⟨Z900,Z5117,Z900,Z900⟩,⟨Z1789,Z6084,Z1789,Z1789⟩,(R u49 Z2591 49),Z4064⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z4355 u56 56) u120 120),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u29 Z1261 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z455,Z4584,Z455,Z455⟩,⟨Z1442,(R (R Z5568 u56 56) u120 120),Z1442,Z1442⟩,⟨(R u44 Z2243 44),(R (R Z7398 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3417⟩,⟨⟨(R u44 Z581 44),Z4985,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5739 u56 56) u120 120),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2482 u108 108),(R Z7587 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3719⟩,⟨⟨(R u84 Z968 84),(R (R Z5153 u56 56) u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1828,(R (R Z6310 u16 16) u80 80),Z1828,Z1828⟩,(R u113 Z2713 113),(R (R Z4107 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4163,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z5217,Z1042,Z1042⟩,⟨(R Z1865 u108 108),Z6352,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2785⟩,⟨⟨(R u8 Z249 8),Z4443,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1343,Z5466,Z1343,Z1343⟩,⟨(R u109 Z2110 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z501,(R (R Z4678 u56 56) u120 120),Z501,Z501⟩,⟨(R u93 Z1486 93),(R (R Z5613 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3500⟩,⟨⟨(R Z694 u16 16),(R (R Z5038 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u88 Z1647 88),(R (R Z5803 u56 56) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2518 113),(R Z7740 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4203,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1118 u24 24),Z5259,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1940,Z6536,Z1940,Z1940⟩,(R u113 Z2933 113)⟩,⟨⟨Z300,(R (R Z4499 u56 56) u120 120),Z300,Z300⟩,⟨Z1369,Z5501,Z1369,Z1369⟩,⟨Z2179,(R (R Z7077 u16 16) u80 80),Z2179,Z2179⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z536,Z4915,Z536,Z536⟩,⟨(R u29 Z1503 29),Z5657,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),(R (R Z7453 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3591⟩,⟨⟨(R Z772 u80 80),Z5091,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1751,Z5980,Z1751,Z1751⟩,(R u113 Z2554 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4240 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1173 u24 24),(R (R Z5294 u56 56) u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1967,(R (R Z6749 u16 16) u80 80),Z1967,Z1967⟩,Z2991⟩,⟨⟨(R u8 Z366 8),Z4556,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1413,Z5535,Z1413,Z1413⟩,⟨Z2229,(R Z7291 u64 64),Z2229,Z2229⟩,Z3337⟩,⟨⟨Z558,(R (R Z4962 u56 56) u120 120),Z558,Z558⟩,⟨(R u93 Z1535 93),Z5712,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3649⟩,⟨⟨(R Z907 u20 20),Z5125,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1813 u103 103),(R (R Z6173 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2605 113),Z4075⟩⟩,⟨⟨⟨Z176,Z4374,Z176,Z176⟩,⟨(R u93 Z1292 93),Z5434,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z6839,Z2030,Z2030⟩,Z3045⟩,⟨⟨Z475,Z4599,Z475,Z475⟩,⟨(R u84 Z1450 84),(R (R Z5577 u56 56) u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z7403 u16 16) u80 80),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3454⟩,⟨⟨Z605,Z4997,Z605,Z605⟩,⟨(R u93 Z1590 93),Z5754,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7697,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3738⟩,⟨⟨Z988,Z5163,Z988,Z988⟩,⟨(R u44 Z1832 44),(R (R Z6316 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2731,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4138,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1024 84),Z5178,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1837,(R (R Z6332 u16 16) u80 80),Z1837,Z1837⟩,Z2754⟩,⟨⟨(R u84 Z187 84),(R (R Z4406 u56 56) u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1315,Z5441,Z1315,Z1315⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6857,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R u60 Z3054 60)⟩,⟨⟨Z486,(R (R Z4608 u56 56) u120 120),Z486,Z486⟩,⟨(R u29 Z1468 29),Z5593,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2255 44),(R (R Z7409 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3462⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5007,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5770 u56 56) u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2507 113),Z7720,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4170,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,Z6388,Z1871,Z1871⟩,(R u63 (R u39 Z2807 39) 63)⟩,⟨⟨Z267,(R (R Z4454 u56 56) u120 120),Z267,Z267⟩,⟨Z1353,Z5474,Z1353,Z1353⟩,⟨Z2133,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2133,Z2133⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z506,Z4688,Z506,Z506⟩,⟨(R u93 Z1491 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2319 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3531⟩,⟨⟨(R Z719 u80 80),Z5049,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5839 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2526 49),Z7770,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4215,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1133 88),Z5266,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1948,Z6592,Z1948,Z1948⟩,Z2953⟩,⟨⟨Z340,Z4519,Z340,Z340⟩,⟨Z1389,Z5512,Z1389,Z1389⟩,⟨(R Z2184 u108 108),Z7120,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z544,Z4927,Z544,Z544⟩,⟨(R u29 Z1508 29),Z5673,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5103,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1759,Z5998,Z1759,Z1759⟩,Z2574,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4322,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5305,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1974,(R (R Z6784 u16 16) u80 80),Z1974,Z1974⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4572,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u60 Z1423 60),Z5545,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2235,(R (R Z7301 u16 16) u80 80),Z2235,Z2235⟩,Z3357⟩,⟨⟨Z565,Z4974,Z565,Z565⟩,⟨(R u29 Z1556 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),(R (R Z7483 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3677⟩,⟨⟨Z934,(R (R Z5134 u56 56) u120 120),Z934,Z934⟩,⟨Z1819,(R (R Z6294 u16 16) u80 80),Z1819,Z1819⟩,(R u113 Z2617 113),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4150,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5188 u56 56) u120 120),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1848,(R (R Z6340 u16 16) u80 80),Z1848,Z1848⟩,Z2777⟩,⟨⟨(R u65 Z226 65),Z4422,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,(R (R Z5450 u56 56) u120 120),Z1322,Z1322⟩,⟨(R (R Z2078 u72 72) u103 103),Z6912,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u60 Z3061 60)⟩,⟨⟨Z492,Z4655,Z492,Z492⟩,⟨(R u29 Z1474 29),Z5603,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R (R Z7415 u16 16) u80 80),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3467⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5017 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5781,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R Z7726 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4182,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5238,Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z6440,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨Z291,Z4470,Z291,Z291⟩,⟨Z1357,Z5479,Z1357,Z1357⟩,⟨(R u44 Z2151 44),(R (R Z7068 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3197⟩,⟨⟨Z510,(R (R Z4696 u56 56) u120 120),Z510,Z510⟩,⟨(R u93 Z1495 93),Z5636,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3543⟩,⟨⟨Z724,Z5062,Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5853 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7786 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4226,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,Z5275,Z1146,Z1146⟩,⟨Z1956,Z6676,Z1956,Z1956⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4536,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1406,Z5519,Z1406,Z1406⟩,⟨(R Z2188 u108 108),(R (R Z7191 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z548,Z4932,Z548,Z548⟩,⟨(R u93 Z1528 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),(R (R Z7464 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5111 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1763,Z6024,Z1763,Z1763⟩,(R u49 Z2588 49),Z4054⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4345,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z5421,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨(R u39 Z1984 39),(R (R Z6789 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z4576 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1432 60),Z5554,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2239 u108 108),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3397⟩,⟨⟨(R u44 Z575 44),Z4980,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5734 u56 56) u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3684⟩,⟨⟨(R Z959 u20 20),(R (R Z5144 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1824,(R (R Z6306 u16 16) u80 80),Z1824,Z1824⟩,(R (R Z2675 u120 120) u124 124),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4155,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z5213,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1856,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1856,Z1856⟩,(R Z2782 u120 120)⟩,⟨⟨(R u65 Z239 65),Z4434,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1335,Z5459,Z1335,Z1335⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z6936 u16 16) u80 80),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z498,(R (R Z4660 u56 56) u120 120),Z498,Z498⟩,⟨(R (R u29 Z1483 29) u61 61),Z5610,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2299 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3495⟩,⟨⟨Z671,Z5024,Z671,Z671⟩,⟨(R u88 Z1641 88),(R (R Z5798 u56 56) u120 120),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2515 113),Z7735,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4195,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,Z5252,Z1113,Z1113⟩,⟨Z1936,Z6524,Z1936,Z1936⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z296 u72 72),Z4487,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1362,Z5494,Z1362,Z1362⟩,⟨Z2170,(R (R Z7073 u16 16) u80 80),Z2170,Z2170⟩,Z3208⟩,⟨⟨Z519,Z4907,Z519,Z519⟩,⟨Z1500,Z5645,Z1500,Z1500⟩,⟨(R u109 Z2328 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3574⟩,⟨⟨(R Z750 u47 47),Z5068,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1736,(R (R Z5894 u16 16) u80 80),Z1736,Z1736⟩,(R u113 Z2550 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4232,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,(R (R Z5281 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1962,Z6720,Z1962,Z1962⟩,Z2979⟩,⟨⟨(R u8 Z354 8),Z4546,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1410,(R (R Z5528 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u44 Z2199 44),(R (R Z7200 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3323⟩,⟨⟨Z555,Z4959,Z555,Z555⟩,⟨(R u93 Z1532 93),Z5700,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3641⟩,⟨⟨(R Z904 u20 20),Z5118,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1799,(R (R Z6110 u16 16) u80 80),Z1799,Z1799⟩,(R u113 Z2602 113),Z4068⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4356 u56 56) u120 120),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u93 Z1281 93),Z5429,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6817 u64 64),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R u60 Z3009 60)⟩,⟨⟨Z459,Z4594,Z459,Z459⟩,⟨(R u84 Z1444 84),Z5570,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 (R u44 Z2245 44) 60),(R (R Z7400 u16 16) u80 80),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3424⟩,⟨⟨(R u44 Z585 44),(R (R Z4987 u56 56) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1580 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7622 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3733⟩,⟨⟨(R u84 Z970 84),Z5158,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u44 Z1829 44),(R (R Z6312 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u113 Z2714 113),(R (R Z4108 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4164,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),(R (R Z5218 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u108 108),Z6360,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2786 u120 120)⟩,⟨⟨(R u8 Z259 8),Z4446,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1345,Z5467,Z1345,Z1345⟩,⟨(R u109 Z2115 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z502,(R (R Z4679 u56 56) u120 120),Z502,Z502⟩,⟨(R u93 Z1487 93),Z5615,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3505⟩,⟨⟨(R Z695 u16 16),Z5040,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u88 Z1650 88),(R (R Z5807 u56 56) u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2519 113),Z7742,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4206,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1119 u24 24),Z5261,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,Z6546,Z1943,Z1943⟩,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z308 8),(R (R Z4500 u56 56) u120 120),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1370,(R (R Z5504 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2180,(R (R Z7078 u16 16) u80 80),Z2180,Z2180⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z539,Z4916,Z539,Z539⟩,⟨(R u29 Z1504 29),Z5658,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3595⟩,⟨⟨(R Z773 u80 80),Z5095,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1752,Z5988,Z1752,Z1752⟩,(R u113 Z2555 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4246,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1175 88),Z5296,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1968,(R (R Z6764 u16 16) u80 80),Z1968,Z1968⟩,Z2992⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4563,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1414,Z5536,Z1414,Z1414⟩,⟨Z2230,(R (R Z7293 u16 16) u80 80),Z2230,Z2230⟩,Z3339⟩,⟨⟨Z559,Z4967,Z559,Z559⟩,⟨(R u93 Z1536 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3651⟩,⟨⟨Z908,Z5127,Z908,Z908⟩,⟨(R Z1814 u103 103),(R (R Z6176 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2612 113),Z4078⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4378,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1293 93),Z5436,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2031 39),Z6840,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z476,Z4603,Z476,Z476⟩,⟨Z1451,Z5579,Z1451,Z1451⟩,⟨(R u44 Z2251 44),(R (R Z7405 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3455⟩,⟨⟨(R Z612 u80 80),(R (R Z4998 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1591 93),Z5755,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7702,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3739⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z5172,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u44 Z1833 44),(R (R Z6317 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2734,Z4123⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26713 ok26713)
