import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s37069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 107763280150566) (lf 57349)) (node (lf 88255274414894044227608610) (lf 900815587817930768) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564827) (lf 130852286586990) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 1107994370387132486) (lf 15101321431) (lf 15101321431))) (node (node (lf 13356032135) (lf 3514795) (lf 7231952429390097743908) (lf 13356032135)) (node (lf 59926672416781) (lf 117657945423896) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663171) (lf 10403037198) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 6493992579054663139336) (lf 16040927463) (lf 16040927463))) (node (node (lf 95667109314694) (lf 107212853018652) (lf 9076689893756261417008) (lf 95667109314694)) (node (lf 4362477615) (lf 918839882200645672) (lf 4362477615) (lf 4362477615)) (node (lf 1679437) (lf 1130533258909286422) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 127552744914956) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 13422362691) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424633159703) (lf 7379562419573154644020) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667603) (lf 1130531060959739942) (lf 7986667603) (lf 7986667603)) (node (lf 140203773386943) (lf 7305649324896429572116) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597575) (lf 3211577) (lf 107764488110136) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 918844280247222288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559221) (lf 1130500272620437512) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 1130537662727225452) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869319544422404) (lf 3178869) (lf 9076843009546522525732) (lf 79791760605869319544422404)) (node (lf 103915460010125) (lf 7822230220953321111580) (lf 103915460010125) (lf 103915460010125)) (node (lf 8412670172896167502018) (lf 1071941932995690510) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108541542600) (lf 8781397851398063046664) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013707411) (lf 98966985670696) (lf 8781713129760258621496) (lf 12013707411)) (node (lf 105564995961004) (lf 17046683688) (lf 105564995961004) (lf 105564995961004)) (node (lf 121509793800333) (lf 16845832248) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826975031351) (lf 8707908114877520871436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1677893641) (lf 15033720928) (lf 1677893641) (lf 1677893641)) (node (lf 135801968418967) (lf 7527136373262611120182) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553853078) (lf 1130512369932877872) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3285391) (lf 1153049057888632852) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 134153707094086) (lf 4630683653)) (node (lf 26940786663433) (lf 819738698689347608) (lf 26940786663433) (lf 26940786663433)) (node (lf 1040447) (lf 1130538755527983112) (lf 1040447) (lf 1040447)) (node (lf 7315726437) (lf 1152998479547695112) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3383707) (lf 8560118003799113007142) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 117658213859356) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8486466154191170060422) (lf 828747553519894548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1067481769849749676) (lf 8781478916191355863048) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525670547) (lf 819749701120606252) (lf 1153049061244076102) (lf 117108525670547)) (node (lf 31339638464533) (lf 7527172396562072010796) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034056904) (lf 2097307) (lf 15034056904) (lf 15034056904)) (node (lf 140204310323415) (lf 130851414065166) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1269899) (lf 1143997876691730448) (lf 1269899) (lf 1269899)) (node (lf 31339772715033) (lf 139650191573046) (lf 31339772715033) (lf 31339772715033)) (node (lf 1549291054011318296) (lf 1044936279022436408) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3375377) (lf 7305649325995941199894) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3539279) (lf 17181884534) (lf 4764803079)) (node (lf 3154485291) (lf 7084369463003828371480) (lf 3154485291) (lf 3154485291)) (node (lf 141300197744817) (lf 882790748511567884) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676901) (lf 7231799291609604079624) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552966797) (lf 1597456) (lf 9076870032243798425638) (lf 112711552966797)) (node (lf 131403384938639) (lf 954858784151683112) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638012103) (lf 140754333892628) (lf 15638012103) (lf 15638012103)) (node (lf 139654017663150) (lf 8781713103371979554824) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7822230220957683957892) (lf 12080930868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 8265006131814288850990) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433429) (lf 1071946881670430756) (lf 7852433429) (lf 7852433429)) (node (lf 135256306679992) (lf 8781532962685419290638) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 19193643030) (lf 112155286634512) (lf 19193643030) (lf 19193643030)) (node (lf 12953526425) (lf 123158724870216) (lf 12953526425) (lf 12953526425)) (node (lf 2056395) (lf 1071964473856475204) (lf 2056395) (lf 2056395)) (node (lf 3440925) (lf 8560181045397803286550) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 286727) (lf 3375405) (lf 130853024677926) (lf 286727)) (node (lf 99517413499013) (lf 954862082686615568) (lf 99517413499013) (lf 99517413499013)) (node (lf 2056371) (lf 1130481580922486792) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 140754334302278) (lf 1843297) (lf 1843297))) (node (node (lf 22541129293831) (lf 3178857) (lf 8781478931584518651940) (lf 22541129293831)) (node (lf 90673421184014633310388236) (lf 783712100156768284) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 55531042086981) (lf 747682759824424974) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577847527) (lf 8560027915313891016712) (lf 16577847527) (lf 16577847527))) (node (node (lf 9346855575561) (lf 810737553593761820) (lf 1153052358302613552) (lf 9346855575561)) (node (lf 3288703017) (lf 918844280247222312) (lf 3288703017) (lf 3288703017)) (node (lf 59928551661581) (lf 1130537656955863062) (lf 59928551661581) (lf 59928551661581)) (node (lf 1675403390463279188) (lf 6493992581253686394892) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 963870386017198226) (lf 13691543628) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 93696104730988573316399126) (lf 105565196386356) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 47834326425623) (lf 1130534359494672422) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445881521099197104318) (lf 6789194534027151147028) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1335443) (lf 3391803) (lf 130854232637496) (lf 1335443)) (node (lf 127005875364007) (lf 13690830864) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685058205) (lf 1130511267736879112) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 1130538762373087342) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370117) (lf 3309941) (lf 1153055656032239652) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 8264961085922410414108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8412670172895966150788) (lf 1107970730014720014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726091) (lf 6789194527430081380360) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 109962102112296) (lf 8560181070686570725444) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 95669054717996) (lf 3691421747) (lf 3691421747)) (node (lf 5033746447) (lf 16845946950) (lf 5033746447) (lf 5033746447)) (node (lf 13798732086115580952630) (lf 8781316789903305113614) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 84122774184073) (lf 17046683715) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 105565330604086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167513) (lf 1130533260654116912) (lf 5839167513) (lf 5839167513)) (node (lf 3482023) (lf 91269531746326) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 130857453863016) (lf 11074084997)) (node (lf 57727112241161) (lf 1008889885857480728) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819292335) (lf 698139315498287116) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 8559928836122088685576) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957921293) (lf 3506559) (lf 1153022670817132582) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 810742494416699432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729259987013) (lf 891797948303196180) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 8781532959386884407304) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 963864884028997667) (lf 1153056757825585222) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 112161729380396) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 792723704772952100) (lf 14430150867) (lf 14430150867)) (node (lf 17249001717) (lf 6493992582353198022670) (lf 17249001717) (lf 17249001717))) (node (node (lf 1279072875734867988) (lf 810733698323546128) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 35737953443865) (lf 116561118134336) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827037) (lf 1130534360702631992) (lf 1827037) (lf 1827037)) (node (lf 3522833) (lf 8560036930209727168534) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617434119) (lf 3293529) (lf 7305658340891777351716) (lf 2617434119)) (node (lf 15772000427) (lf 100065759117336) (lf 15772000427) (lf 15772000427)) (node (lf 869299194305118384) (lf 1130531059214909452) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074085041038983332) (lf 90169080578056) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828892453707914) (lf 89620398538776) (lf 9076626843361478115376) (lf 918828892453707914)) (node (lf 8781505959783715651726) (lf 864790088797028392) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13490495625) (lf 1130493676490096662) (lf 13490495625) (lf 13490495625)) (node (lf 7449944113) (lf 1153052355618258952) (lf 7449944113) (lf 7449944113))) (node (node (lf 5838675991) (lf 963870386754863158) (lf 5838675991) (lf 5838675991)) (node (lf 9002857885867424759956) (lf 9371846805035894243374) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319253) (lf 1107975678689460260) (lf 134704470319253) (lf 134704470319253)) (node (lf 1007731) (lf 1153003977911222292) (lf 1007731) (lf 1007731))) (node (node (lf 319523) (lf 139646432772112) (lf 319523) (lf 319523)) (node (lf 516139) (lf 117661435084876) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 1107993270875504708) (lf 6510321749) (lf 6510321749)) (node (lf 3440927) (lf 96768029491236) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3408175) (lf 107763951239216) (lf 1106053)) (node (lf 1026919682631049378) (lf 918834384642424848) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 9224227824150015983770) (lf 1130485978969063432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 140752589668572) (lf 1130534363923857512) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 40134925950981) (lf 3342697) (lf 8707745998485074772004) (lf 40134925950981)) (node (lf 97318390292621) (lf 10469310492) (lf 97318390292621) (lf 97318390292621)) (node (lf 97926681115941660810297348) (lf 828747553117241358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 9076536749378697986056) (lf 16577781927) (lf 16577781927))) (node (node (lf 1224988445433233416) (lf 10940022812) (lf 8707746009480191049784) (lf 1224988445433233416)) (node (lf 35737416572945) (lf 1144024264971190312) (lf 35737416572945) (lf 35737416572945)) (node (lf 13758980237) (lf 11007123492) (lf 13758980237) (lf 13758980237)) (node (lf 1675403389523623988) (lf 8707610877302113878028) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 1253401) (lf 963886881576763476) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 9371846808334429126708) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 1130538757541249062) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358772929) (lf 7231952420594004721684) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 872488965) (lf 3350935) (lf 127556503011396) (lf 872488965)) (node (lf 1035923583015338118) (lf 14362001424) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4362592303) (lf 1130531058946473992) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1130538762775740532) (lf 1892515) (lf 1892515))) (node (node (lf 900803497552822404) (lf 3277175) (lf 8560081975002093977638) (lf 900803497552822404)) (node (lf 8707709976289488437388) (lf 8265006121918684200988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 98531217821732469624815622) (lf 10403086356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 8707655911099364409352) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 116561319460904) (lf 1153030369411907652) (lf 46732801155093)) (node (lf 12282388627) (lf 7822230229749414133804) (lf 12282388627) (lf 12282388627)) (node (lf 183623408467982) (lf 16846258284) (lf 183623408467982) (lf 183623408467982)) (node (lf 17114783975) (lf 90169483231246) (lf 17114783975) (lf 17114783975))) (node (node (lf 828746454143238280) (lf 783709901133381648) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 9371846809433940754486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510256201) (lf 1107982275759226928) (lf 6510256201) (lf 6510256201)) (node (lf 3211529) (lf 108861718052886) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 134156257230956) (lf 13221601413)) (node (lf 31338833158153) (lf 94568200896536) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581121) (lf 16845471756) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 8559955857719852957704) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017446539126980612) (lf 13086556176) (lf 8560181054193896308774) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 963864884028997672) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729259986953) (lf 1130533258775068692) (lf 57729259986953) (lf 57729259986953)) (node (lf 909359) (lf 8560181037701221892104) (lf 909359) (lf 909359))) (node (node (lf 99516339626117) (lf 900815587817930787) (lf 1153056760107286632) (lf 99516339626117)) (node (lf 101716973740181) (lf 123156845821996) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 882795697320525860) (lf 14430134419) (lf 14430134419)) (node (lf 17249001657) (lf 8781397854696597929998) (lf 17249001657) (lf 17249001657))) (node (node (lf 846763051944411276) (lf 10469212176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 101717107974297) (lf 139650862661696) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 140749837656120) (lf 1810587) (lf 1810587)) (node (lf 3195157) (lf 7305703369191469744150) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3473755) (lf 1153012775078117412) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 7896107267041817853976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1153027620231119024) (lf 1130534357749841932) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274567) (lf 107761266884616) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154255887) (lf 900803493190197272) (lf 8781532981377116962864) (lf 3154255887)) (node (lf 26941189365801) (lf 963869282075574312) (lf 26941189365801) (lf 26941189365801)) (node (lf 1663051) (lf 1130500273559961622) (lf 1663051) (lf 1663051)) (node (lf 202317522337840) (lf 8707529812508821061644) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 47832446984211) (lf 13087719478) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 9371909855430677545006) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 1130500274633703462) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089087) (lf 101165002326036) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 864785690750451728) (lf 1368227) (lf 1368227)) (node (lf 11585104751533025017898) (lf 9371909876321398472788) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6241820701) (lf 1044943975603830854) (lf 6241820701) (lf 6241820701)) (node (lf 3178789) (lf 127554355527716) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 130853695766576) (lf 1597573)) (node (lf 1368103) (lf 1144014369366392848) (lf 1368103) (lf 1368103)) (node (lf 4362575901) (lf 1130493675550572552) (lf 4362575901) (lf 4362575901)) (node (lf 942183) (lf 140753058881640) (lf 942183) (lf 942183))) (node (node (lf 40134926082057) (lf 3408241) (lf 8781541981979301953572) (lf 40134926082057)) (node (lf 130304007577765) (lf 7895981168451274506268) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713432342661) (lf 1130512367651176462) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047028777) (lf 7231871349203642138632) (lf 7047028777) (lf 7047028777))) (node (node (lf 1225005488064790536) (lf 94568939094056) (lf 9002902921859335503928) (lf 1225005488064790536)) (node (lf 106114751783085) (lf 1144030862041055272) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906480325) (lf 11812429872) (lf 15906480325) (lf 15906480325)) (node (lf 16443547829) (lf 9076590794773249785868) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759301641) (lf 14362632278) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669479) (lf 9371900851529957670964) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 1130504673351368752) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3187075) (lf 8560181044298291658772) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 17181474884) (lf 1409392645)) (node (lf 31338833174565) (lf 6715317487938654404632) (lf 31338833174565) (lf 31338833174565)) (node (lf 516151) (lf 1130534357481406472) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 6124949611188743929864) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3187075) (lf 9076590809066900946982) (lf 1006739467)) (node (lf 61026184060943) (lf 109961632350236) (lf 61026184060943) (lf 61026184060943)) (node (lf 127008023044231) (lf 747682760227078164) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307900154029) (lf 7231952413996934955016) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 86321931657363) (lf 139648916504616) (lf 1153055658179723332) (lf 86321931657363)) (node (lf 1482805) (lf 7084369473998944649260) (lf 1482805) (lf 1482805)) (node (lf 15034056904) (lf 16846323828) (lf 15034056904) (lf 15034056904)) (node (lf 16577781943) (lf 107761669537806) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165338640520) (lf 900803493189845008) (lf 101165338640520) (lf 101165338640520)) (node (lf 31339772813353) (lf 8265105215404137693238) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549291054145634376) (lf 882806692436803640) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3457291) (lf 135249997512726) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1105927) (lf 3359055) (lf 135255903092846) (lf 1105927)) (node (lf 57728186064937) (lf 6715425574329711493144) (lf 57728186064937) (lf 57728186064937)) (node (lf 1441187619047702576) (lf 792718755963994124) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241477) (lf 6051207670890045292552) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835723) (lf 112163272884240) (lf 8707908129171172032550) (lf 112711552835723)) (node (lf 131403519221903) (lf 810743593928343592) (lf 131403519221903) (lf 131403519221903)) (node (lf 7047028745) (lf 1130537656821645332) (lf 7047028745) (lf 7047028745)) (node (lf 140203773452463) (lf 8707908112678497615880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6641530511650192507012) (lf 11677491246) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 7379517380278345973806) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933445) (lf 1044925283906158628) (lf 5704933445) (lf 5704933445)) (node (lf 16443580601) (lf 8707655914397899292686) (lf 16443580601) (lf 16443580601))) (node (node (lf 8117414155484147122316) (lf 98959536488464) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12416639129) (lf 7896161336625625464904) (lf 12416639129) (lf 12416639129)) (node (lf 1826971) (lf 1044942876092203076) (lf 1826971) (lf 1826971)) (node (lf 3326231) (lf 8560117995003019984918) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 8560081973902582349860) (lf 11208351879)) (node (lf 59926403964941) (lf 7896161310237346398232) (lf 59926403964941) (lf 59926403964941)) (node (lf 614467) (lf 140747891376140) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 130851011411976) (lf 7449927719) (lf 7449927719))) (node (node (lf 122887) (lf 10201096216) (lf 8560181059691454447664) (lf 122887)) (node (lf 35737416622121) (lf 900819985864507432) (lf 35737416622121) (lf 35737416622121)) (node (lf 15772262603) (lf 891797948437413910) (lf 15772262603) (lf 15772262603)) (node (lf 16577896691) (lf 91268860657676) (lf 16577896691) (lf 16577896691))) (node (node (lf 118207768879251) (lf 13087801408) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424767508519) (lf 7084369478396991160372) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 1130511269750145062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902529086) (lf 134150351650836) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 29140078370853) (lf 1144008871808172048) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548443) (lf 139652339056726) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 1071965573368102982) (lf 15101304989) (lf 15101304989)) (node (lf 3309861) (lf 135250937036836) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 108862791794726) (lf 155653)) (node (lf 88255274378863047984037892) (lf 954858784151683088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 2056383) (lf 698134917183275016) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 1107994368239648838) (lf 17114603743) (lf 17114603743))) (node (node (lf 7305658333200028598407) (lf 3539297) (lf 7305739405685070168100) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 123155503644696) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728707) (lf 16845488142) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 6789140484234552836104) (lf 16577798375) (lf 16577798375))) (node (node (lf 11678113930) (lf 774708756574732316) (lf 1153030368069730352) (lf 11678113930)) (node (lf 3288719377) (lf 1008911876090232872) (lf 3288719377) (lf 3288719377)) (node (lf 42336231399437) (lf 1071941933532561430) (lf 42336231399437) (lf 42336231399437)) (node (lf 16309182643) (lf 129751768203276) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145159) (lf 13423370312) (lf 118209782145159) (lf 118209782145159)) (node (lf 93694038668630720082395158) (lf 7822284277342989189172) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667591) (lf 1062940781927301158) (lf 7986667591) (lf 7986667591)) (node (lf 9445881521099734106334) (lf 8560027921910960783380) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1204363) (lf 3277113) (lf 108863999754296) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 954873077803057168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559213) (lf 828747552714588168) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 1099009161364930670) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869320014209030) (lf 3195253) (lf 1153049058962374692) (lf 79791760605869320014209030)) (node (lf 130304812884133) (lf 8264952078723155656732) (lf 130304812884133) (lf 130304812884133)) (node (lf 7822338331541218279556) (lf 1071934784895041550) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 9002758780282980319240) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 100059182333987) (lf 1153051259327840312) (lf 14161191059)) (node (lf 12886352046) (lf 6641611587432091074604) (lf 12886352046) (lf 12886352046)) (node (lf 130305886822541) (lf 13154607172) (lf 130305886822541) (lf 130305886822541)) (node (lf 13798732086116386390102) (lf 1153049057351761932) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 3825410069) (lf 15033172035) (lf 3825410069) (lf 3825410069)) (node (lf 105015642742935) (lf 7822284278442500816950) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 1044931880975925296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 1153051256911921172) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 135253218738246) (lf 4630814725)) (node (lf 57727649128487) (lf 864774695634141208) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575607) (lf 140747891343368) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 78074452492296) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3408255) (lf 8707691956389057855526) (lf 13624500363)) (node (lf 91277957943850287122169894) (lf 123155772080156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1035945575395639430) (lf 1130504671472320532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307833036972) (lf 9002839845076273135624) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 117110136283283) (lf 864785697394393132) (lf 8781713137456840015942) (lf 117110136283283)) (node (lf 64325255864357) (lf 7822320301741961707564) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 2097403) (lf 1728595) (lf 1728595)) (node (lf 140204310323383) (lf 134149948997646) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286173) (lf 85764591550480) (lf 1286173) (lf 1286173)) (node (lf 35737953542185) (lf 109964048269376) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 1130531062167699512) (lf 761931) (lf 761931)) (node (lf 3408145) (lf 8560027923010472411158) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543626759) (lf 3178841) (lf 6494001601647080685604) (lf 1543626759)) (node (lf 3154468875) (lf 7822239225953552613400) (lf 3154468875) (lf 3154468875)) (node (lf 106115557171377) (lf 891797947766325260) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547845) (lf 8559964864919107715080) (lf 16443547845) (lf 16443547845))) (node (node (lf 774704907278172292) (lf 139646432993296) (lf 7231952435987167510576) (lf 774704907278172292)) (node (lf 7010555477762724118670) (lf 1008901980485435432) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13490512009) (lf 10403102742) (lf 13490512009) (lf 13490512009)) (node (lf 139654017630382) (lf 9003074032256896827400) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7822230220957885309060) (lf 12080144436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 105564793733166) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 1130534359360454692) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753999036600) (lf 8781541969884674048014) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 19193643022) (lf 116553870016528) (lf 19193643022) (lf 19193643022)) (node (lf 864792845495992472) (lf 139651399532616) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1663131) (lf 1130534361507938372) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 1153030366324899862) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548871) (lf 3391789) (lf 135251071254566) (lf 548871)) (node (lf 125906229502117) (lf 12080021520) (lf 125906229502117) (lf 125906229502117)) (node (lf 1400987) (lf 698139315229851656) (lf 1400987) (lf 1400987)) (node (lf 23623114844) (lf 1062977065811017832) (lf 23623114844) (lf 23623114844))) (node (node (lf 40133315338247) (lf 3211625) (lf 9002839860469435924516) (lf 40133315338247)) (node (lf 90673421238059478307651596) (lf 810733698323644444) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681115943860034904130) (lf 1130494775464869902) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911047) (lf 8707601867903835865096) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854093) (lf 900805692213452828) (lf 1153055656837546032) (lf 26939175854093)) (node (lf 35737416605713) (lf 954873077803057192) (lf 35737416605713) (lf 35737416605713)) (node (lf 12249052438445024641036) (lf 1107970730551590934) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1675403390463279156) (lf 8707601870102859120652) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 7896026202252887867526) (lf 13690830915) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957927) (lf 7822320306140008218676) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003799) (lf 1098969578946330662) (lf 65426781003799) (lf 65426781003799)) (node (lf 9408965512754617893054) (lf 7305703368091958116372) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3473723) (lf 135252279214136) (lf 1597587)) (node (lf 127005338427527) (lf 1144026463994478608) (lf 127005338427527) (lf 127005338427527)) (node (lf 12684992669) (lf 891797947497889800) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 140753461534830) (lf 1925351) (lf 1925351))) (node (node (lf 83572078723204) (lf 3162487) (lf 6789194543922755797030) (lf 83572078723204)) (node (lf 8707655931444491223180) (lf 100066027552796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1630279) (lf 1130538755930636302) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 7231916385199915925512) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 109955995164712) (lf 8707755023276515573828) (lf 1220629)) (node (lf 12282405043) (lf 9371729710346070769708) (lf 12282405043) (lf 12282405043)) (node (lf 7449698319) (lf 15570526312) (lf 7449698319) (lf 7449698319)) (node (lf 17114783987) (lf 82472901722126) (lf 17114783987) (lf 17114783987))) (node (node (lf 101715094462613) (lf 17047249022) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 9371810780636921724982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272585) (lf 1071953478740197424) (lf 6510272585) (lf 6510272585)) (node (lf 3514795) (lf 96767089967126) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 135255500439656) (lf 13221568645)) (node (lf 31339370061861) (lf 10200875032) (lf 31339370061861) (lf 31339370061861)) (node (lf 17114325175) (lf 1130484879725854732) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 81372987424776) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143965709) (lf 3539327) (lf 7305793449980110340134) (lf 42333143965709)) (node (lf 97318524510375) (lf 864785690750451752) (lf 97318524510375) (lf 97318524510375)) (node (lf 40136939708425) (lf 1130512368053829652) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735147) (lf 9002893888271801679880) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516071190661) (lf 11544059948) (lf 8781713156148537688168) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 8265096202707324796972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 1130500274499485732) (lf 16309199059) (lf 16309199059)) (node (lf 16577896681) (lf 1153011674090078222) (lf 16577896681) (lf 16577896681))) (node (node (lf 1279072875734867980) (lf 819740897712504848) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 11511025036863824265240) (lf 9371900858127027437632) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810643) (lf 1130537659237564472) (lf 1810643) (lf 1810643)) (node (lf 3391763) (lf 9002758787979561713686) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4764917767) (lf 3342681) (lf 8560036937906308562980) (lf 4764917767)) (node (lf 11745452171) (lf 7527136356769936703512) (lf 11745452171) (lf 11745452171)) (node (lf 9445602264933595545776) (lf 1062934733606715404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 91268592222216) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 774708756306296856) (lf 1153022671488221232) (lf 7527046286980775231620)) (node (lf 8781505959783715618958) (lf 900818886352863272) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595131529) (lf 747682760361295894) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726385) (lf 1153055654153191432) (lf 7315726385) (lf 7315726385))) (node (node (lf 47832447000599) (lf 963877534855512118) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 7896161322331974303790) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007206597) (lf 1130538757407031332) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089211) (lf 90169885884436) (lf 2089211) (lf 2089211))) (node (node (lf 352291) (lf 783720896249823248) (lf 352291) (lf 352291)) (node (lf 1007679) (lf 123158993305676) (lf 1007679) (lf 1007679)) (node (lf 6510321741) (lf 1130538759554515012) (lf 6510321741) (lf 6510321741)) (node (lf 3473695) (lf 101166076067876) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 108863462883376) (lf 1138821)) (node (lf 1026915284114751620) (lf 954863182198259728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1548349) (lf 10402988040) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 1130537662458789992) (lf 843877) (lf 843877))) (node (node (lf 22541666230281) (lf 3244397) (lf 1153029267752779812) (lf 22541666230281)) (node (lf 130303739125925) (lf 6641602571436743295004) (lf 130303739125925) (lf 130303739125925)) (node (lf 97926681115943859833552900) (lf 1130504671069667342) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 1153011673687425032) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035244958226898321416) (lf 10469531676) (lf 9002893914660080746552) (lf 10035244958226898321416)) (node (lf 4362477609) (lf 13690830888) (lf 4362477609) (lf 4362477609)) (node (lf 130305886871749) (lf 16845668388) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662549) (lf 7231916387398939181068) (lf 16443662549) (lf 16443662549))) (node (node (lf 13745439023113) (lf 14228414548) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 7822338320538517733428) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116164759) (lf 140748629696550) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248821441) (lf 7305739396888977145876) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 130855037943876) (lf 1409359877)) (node (lf 1035927981061849222) (lf 15033171984) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 532543) (lf 1062934733338279944) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 140753864188020) (lf 1990891) (lf 1990891))) (node (node (lf 109961364447366) (lf 3309943) (lf 8707655927592038826022) (lf 109961364447366)) (node (lf 1433647) (lf 105563585773596) (lf 1433647) (lf 1433647)) (node (lf 127008023060679) (lf 16845537300) (lf 127008023060679) (lf 127008023060679)) (node (lf 59930564993069) (lf 9002803816279254106120) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 46732801187861) (lf 117660831105064) (lf 8707908145663846449220) (lf 46732801187861)) (node (lf 16308953267) (lf 7896017206044386557996) (lf 16308953267) (lf 16308953267)) (node (lf 183625824419854) (lf 15973179502) (lf 183625824419854) (lf 183625824419854)) (node (lf 17114783959) (lf 91268994875406) (lf 17114783959) (lf 17114783959))) (node (node (lf 84122707067016) (lf 810731499300257808) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653868811560468630) (lf 112162400469046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510256153) (lf 1130538758212337712) (lf 6510256153) (lf 6510256153)) (node (lf 3260681) (lf 127553416003606) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 135255768875116) (lf 11074183301)) (node (lf 57728185999397) (lf 7822203197156533583896) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806208975238779568176) (lf 738675560435449868) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 8707529810309797806088) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136196747268) (lf 107213926793232) (lf 8781541983078813581350) (lf 81000834017453136196747268)) (node (lf 131403519221927) (lf 1008900880973791272) (lf 131403519221927) (lf 131403519221927)) (node (lf 7047028805) (lf 1071941933398343700) (lf 7047028805) (lf 7047028805)) (node (lf 8523735147) (lf 8707754990291166740488) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108525670533) (lf 900815593925050414) (lf 9003083094431732973676) (lf 117108525670533)) (node (lf 134702591025331) (lf 139649520484396) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309182611) (lf 1130511269615927332) (lf 16309182611) (lf 16309182611)) (node (lf 16577798329) (lf 1153012773601722382) (lf 16577798329) (lf 16577798329))) (node (node (lf 990878240020267148) (lf 1144000075715018768) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12416639157) (lf 7822338331533634011208) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 140754334187576) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 8707655918795945803798) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 6789194542823244169252) (lf 11208302727)) (node (lf 1417261) (lf 109961363914776) (lf 1417261) (lf 1417261)) (node (lf 1153027620096901296) (lf 1098963530625744908) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047274535) (lf 108860778528776) (lf 7047274535) (lf 7047274535))) (node (node (lf 139279) (lf 918823944382414872) (lf 9002893910262034235440) (lf 139279)) (node (lf 35737416622125) (lf 12080021544) (lf 35737416622125) (lf 35737416622125)) (node (lf 630859) (lf 1130504671606538262) (lf 630859) (lf 630859)) (node (lf 202317388120112) (lf 6493929530858903093260) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 5838921751) (lf 954868679756505152) (lf 5838921751) (lf 5838921751)) (node (lf 31339772796967) (lf 123156980039726) (lf 31339772796967) (lf 31339772796967)) (node (lf 990909030104334484) (lf 828753601303609382) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1720444884832141422) (lf 107762072190996) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1400995) (lf 900814488306286608) (lf 1400995) (lf 1400995)) (node (lf 1564861) (lf 123159530176596) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1130531063107223622) (lf 6241755165) (lf 6241755165)) (node (lf 3195173) (lf 129753378816036) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 134152230699056) (lf 1138823)) (node (lf 30239724216359) (lf 954868679756480528) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094074925) (lf 747682759421771784) (lf 4094074925) (lf 4094074925)) (node (lf 843811) (lf 140754334580840) (lf 843811) (lf 843811))) (node (node (lf 79790579942186610048679940) (lf 3457393) (lf 1153030367264423972) (lf 79790579942186610048679940)) (node (lf 103915728511117) (lf 94568469331996) (lf 103915728511117) (lf 103915728511117)) (node (lf 125908377215173) (lf 1044920335231418382) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282128667113555558440) (lf 7305658325498614562824) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1543675923) (lf 107213926793256) (lf 1153030368606601272) (lf 1543675923)) (node (lf 105564995961004) (lf 14362001448) (lf 105564995961004) (lf 105564995961004)) (node (lf 13758931085) (lf 11812167728) (lf 13758931085) (lf 13758931085)) (node (lf 16443416757) (lf 8707691942095406694412) (lf 16443416757) (lf 16443416757))) (node (node (lf 1677910025) (lf 14362001475) (lf 1677910025) (lf 1677910025)) (node (lf 135802102669463) (lf 117659824472116) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917328870719638) (lf 882802294390292528) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195139) (lf 8707754996888236507156) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 127556637229126) (lf 2483134469)) (node (lf 22542605918217) (lf 8264843990133075312664) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523341879) (lf 1098963530357309448) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 6493884492663606050824) (lf 1990819) (lf 1990819))) (node (node (lf 9814001136676590682123) (lf 3219847) (lf 1153018272770555942) (lf 9814001136676590682123)) (node (lf 25841409253391) (lf 112160655638556) (lf 25841409253391) (lf 25841409253391)) (node (lf 1035945575462789314) (lf 1130494775867523092) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 130307497500845) (lf 7305739390291907379208) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190675) (lf 783720904101576748) (lf 8781695123058330501190) (lf 99516071190675)) (node (lf 31339638579237) (lf 100067101294636) (lf 31339638579237) (lf 31339638579237)) (node (lf 1671368) (lf 16510050422) (lf 1671368) (lf 1671368)) (node (lf 16577650871) (lf 108861181181966) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165338624136) (lf 954846689523597328) (lf 101165338624136) (lf 101165338624136)) (node (lf 31339772813337) (lf 117659958689846) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549291054145634328) (lf 1130511270958104632) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3178765) (lf 17181098006) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 17181818990) (lf 1006706695)) (node (lf 57727649128457) (lf 7084360455804573614104) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441187619047669808) (lf 1130500272888872972) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241445) (lf 6124994647185017716744) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049477) (lf 117660831105040) (lf 9003056034351061729318) (lf 95118293049477)) (node (lf 131403384971431) (lf 864786790262095912) (lf 131403384971431) (lf 131403384971431)) (node (lf 13490512069) (lf 1107970730417373204) (lf 13490512069) (lf 13490512069)) (node (lf 139654017663206) (lf 9003056017858387312648) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7822122132367603810436) (lf 13087653934) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 7896026214343152943150) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933397) (lf 1130531060825522212) (lf 5704933397) (lf 5704933397)) (node (lf 17248886969) (lf 8781442890692871716878) (lf 17248886969) (lf 17248886969))) (node (node (lf 4228046863) (lf 100059182333968) (lf 4228046863) (lf 4228046863)) (node (lf 106115288703129) (lf 116561655005256) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 1130531062973005892) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 1153022669743390742) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 8707655926492527198244) (lf 13355835527)) (node (lf 33538393350181) (lf 116558433779736) (lf 33538393350181) (lf 33538393350181)) (node (lf 680003) (lf 698139315632504846) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 135249057988616) (lf 7986798663) (lf 7986798663))) (node (node (lf 385039) (lf 13087473688) (lf 8707755012281399296048) (lf 385039)) (node (lf 26941189333009) (lf 963870381587218472) (lf 26941189333009) (lf 26941189333009)) (node (lf 13758980235) (lf 1130512368188047382) (lf 13758980235) (lf 13758980235)) (node (lf 16443662547) (lf 96766418878476) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834823) (lf 1144019866924638272) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508503) (lf 7896026217641687826484) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653250196) (lf 891803996086911014) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304358953199) (lf 135249863294996) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 24741763391493) (lf 810743593928343568) (lf 24741763391493) (lf 24741763391493)) (node (lf 2056381) (lf 139653010145376) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 1130534361642156102) (lf 14832804045) (lf 14832804045)) (node (lf 3326245) (lf 17181212708) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 127554489745446) (lf 90119)) (node (lf 88255274414891845003001860) (lf 11677319184) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1466539) (lf 1130480481410842632) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 1130538759688732742) (lf 17114587351) (lf 17114587351))) (node (node (lf 1122313) (lf 3162467) (lf 8560118002699601379364) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 139648178307096) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1613893) (lf 738675560569667598) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 7231862342004387381256) (lf 15638257863) (lf 15638257863))) (node (node (lf 11678113926) (lf 878296495806578716) (lf 8707908134668730171440) (lf 11678113926)) (node (lf 35737416605737) (lf 12885426216) (lf 35737416605737) (lf 35737416605737)) (node (lf 59928551710733) (lf 1130534358420930582) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224480056519836713138) (lf 135249326424076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 819738705199775878) (lf 1144024264971190339) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 93696104730989123407855654) (lf 7896071253637961613364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839052823) (lf 1130533259983028262) (lf 5839052823) (lf 5839052823)) (node (lf 9445881521099734106302) (lf 1153011674492731412) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335435) (lf 3309881) (lf 127555697705016) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 13422362640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559197) (lf 1130504670667014152) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 1130537662861443182) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209028) (lf 3228021) (lf 8781713118765142343716) (lf 79791760605869320014209028)) (node (lf 130303739076749) (lf 98966515908636) (lf 130303739076749) (lf 130303739076749)) (node (lf 8412634141899923931268) (lf 1130534357884059662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 9076545756577952743432) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 105564055535656) (lf 9076870042139403075640) (lf 14161207443)) (node (lf 12886352044) (lf 7084333445201925619756) (lf 12886352044) (lf 12886352044)) (node (lf 8707854107422429315212) (lf 16845930564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13798732086116386258998) (lf 8781713105571002810380) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 3825410057) (lf 15033983072) (lf 3825410057) (lf 3825410057)) (node (lf 135802505322663) (lf 7896071254737473241142) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510272597) (lf 1130531061630828592) (lf 6510272597) (lf 6510272597)) (node (lf 3326211) (lf 1153052356423565332) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 17181491270) (lf 9463472261)) (node (lf 31338833174537) (lf 900803493189976088) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575599) (lf 140754333794312) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 6124958618387998687240) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 8781478932684030279718) (lf 7453250302387237781643)) (node (lf 91277957880799342247591950) (lf 139648446742556) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1646665) (lf 882790749048438804) (lf 1646665) (lf 1646665)) (node (lf 1067481769849749676) (lf 1153022668803866632) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 86321931657349) (lf 918828892922937388) (lf 1153052359779008582) (lf 86321931657349)) (node (lf 64325255864341) (lf 109962706092076) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 747687708499165220) (lf 5839167571) (lf 5839167571)) (node (lf 140204310192311) (lf 135249460641806) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1279055281468375052) (lf 774704900767711248) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 35737953542169) (lf 112163071557696) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 1130533261190987832) (lf 680011) (lf 680011)) (node (lf 3457297) (lf 6494001593950499291158) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3211609) (lf 6789149506826970382372) (lf 2617368583)) (node (lf 11745468587) (lf 7896026202248525037592) (lf 11745468587) (lf 11745468587)) (node (lf 141300197728441) (lf 1130512367516958732) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 8707538817509052563464) (lf 16443547813) (lf 16443547813))) (node (node (lf 918820095354028164) (lf 139651063988240) (lf 8560118009296671146032) (lf 918820095354028164)) (node (lf 8781505959783715651750) (lf 1144009971319816232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595147913) (lf 16845553686) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976937) (lf 1153051256106614792) (lf 7449976937) (lf 7449976937))) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 7822320302841473335342) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319301) (lf 1098968479434702884) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753864818872) (lf 8707908115977032499214) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 157234323701774) (lf 117653515862032) (lf 157234323701774) (lf 157234323701774)) (node (lf 516157) (lf 116561923440716) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 1098986071620747332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359007) (lf 8707908120375079010326) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548875) (lf 3522861) (lf 17181229094) (lf 548875)) (node (lf 125906229436549) (lf 1144013269854748688) (lf 125906229436549) (lf 125906229436549)) (node (lf 2056363) (lf 1130484879457419272) (lf 2056363) (lf 2056363)) (node (lf 17248821471) (lf 1130533264412213352) (lf 17248821471) (lf 17248821471))) (node (node (lf 13745036271621) (lf 3260777) (lf 1153022670682914852) (lf 13745036271621)) (node (lf 90673421238059478307602444) (lf 918820090991149084) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 97926090784102505085681668) (lf 792718756098211854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 8781388844198808289288) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854089) (lf 954852741669879836) (lf 1153056756349190192) (lf 26939175854089)) (node (lf 4362477613) (lf 963880277192015912) (lf 4362477613) (lf 4362477613)) (node (lf 12249124504285601153036) (lf 1130538756467507222) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1675403390463148084) (lf 6494001588452941152268) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 963870386017198214) (lf 13691805772) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107957911) (lf 7896107282434980642868) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 1130537658029604902) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249067233) (lf 8707655917696434176020) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 17181376568) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 14227767312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1564735) (lf 1130512367248523272) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 140754334629998) (lf 1990887) (lf 1990887))) (node (node (lf 900803497552822404) (lf 3211639) (lf 7231916401692590342182) (lf 900803497552822404)) (node (lf 8707709976289488486540) (lf 7527136358968959959068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839069255) (lf 140747891392526) (lf 5839069255) (lf 5839069255)) (node (lf 15772246187) (lf 7305703361494888349704) (lf 15772246187) (lf 15772246187))) (node (node (lf 29139004497941) (lf 112163272884264) (lf 8781541999571487998020) (lf 29139004497941)) (node (lf 12148170899) (lf 7084360466799689891884) (lf 12148170899) (lf 12148170899)) (node (lf 7449665551) (lf 16846225512) (lf 7449665551) (lf 7449665551)) (node (lf 16577880279) (lf 6789077437138304417806) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462601) (lf 702645106632753168) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 7896107283534492270646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272537) (lf 1130534360165761072) (lf 6510272537) (lf 6510272537)) (node (lf 3547567) (lf 101165136543766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 17181769832) (lf 10000375941)) (node (lf 26940786647049) (lf 6715389545532692463640) (lf 26940786647049) (lf 26940786647049)) (node (lf 17114325167) (lf 698140415009931276) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 6493920521460625080328) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217707533) (lf 107212584452112) (lf 8707745999584586399782) (lf 42334217707533)) (node (lf 97318524510351) (lf 900814488306286632) (lf 97318524510351) (lf 97318524510351)) (node (lf 7047028807) (lf 1044920335634071572) (lf 7047028807) (lf 7047028807)) (node (lf 1040495) (lf 9076680864566774104072) (lf 1040495) (lf 1040495))) (node (node (lf 117108257235077) (lf 13087637548) (lf 9003074085033454960744) (lf 117108257235077)) (node (lf 93091568025198314593222676) (lf 116559775957036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14295916691) (lf 828752501791981604) (lf 14295916691) (lf 14295916691)) (node (lf 16577896633) (lf 6494001589552452780046) (lf 16577896633) (lf 16577896633))) (node (node (lf 10478164998020038557708) (lf 900805692213133328) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11511056563710483300376) (lf 117660629778496) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1810635) (lf 1107986673805738040) (lf 1810635) (lf 1810635)) (node (lf 3522835) (lf 6789194535126662774806) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 8707610890496253411364) (lf 4765048839)) (node (lf 15772016811) (lf 105563317338136) (lf 15772016811) (lf 15772016811)) (node (lf 1153027620231151800) (lf 1130533258238197772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 96766150443016) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828892453707908) (lf 878296495538143256) (lf 7305793455477668479024) (lf 918828892453707908)) (node (lf 8781505959233624260750) (lf 918833285130780712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15638012041) (lf 1130494776001740822) (lf 15638012041) (lf 15638012041)) (node (lf 1657385143260479536) (lf 1153056753664835592) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 3691175955) (lf 12215148598) (lf 3691175955) (lf 3691175955)) (node (lf 9002857884217955877012) (lf 116559910174766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 140748495478820) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056435) (lf 91269397528596) (lf 2056435) (lf 2056435))) (node (node (lf 417827) (lf 810742494416699408) (lf 417827) (lf 417827)) (node (lf 417835) (lf 139651667968076) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 140750642962500) (lf 6510321693) (lf 6510321693)) (node (lf 3490079) (lf 107763145932836) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 127555160834096) (lf 1204357)) (node (lf 1026919682161262724) (lf 963870381587218448) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362575925) (lf 16845438984) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 1108013062084804712) (lf 942181) (lf 942181))) (node (node (lf 40133852274697) (lf 3285391) (lf 8560181053094384680996) (lf 40133852274697)) (node (lf 103915728511141) (lf 7379472334386467536924) (lf 103915728511141) (lf 103915728511141)) (node (lf 117111747322053) (lf 882790748645785614) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266164902) (lf 6494001586253917896712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225005488064806924) (lf 13087506460) (lf 1153029269094957112) (lf 1225005488064806924)) (node (lf 3288670225) (lf 1144026463994478632) (lf 3288670225) (lf 3288670225)) (node (lf 112713566560397) (lf 11141341222) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662517) (lf 7305703363693911605260) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759301653) (lf 14227767363) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802505339063) (lf 112162266251316) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 140754334040102) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304291655872) (lf 8560117993903508357140) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 134153572876356) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 17046683664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523358271) (lf 1130533257969762312) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 140754334679156) (lf 1925315) (lf 1925315))) (node (node (lf 109961364447364) (lf 3342711) (lf 8781442903887011250214) (lf 109961364447364)) (node (lf 26941189316623) (lf 9371810766343270563868) (lf 26941189316623) (lf 26941189316623)) (node (lf 118210990497927) (lf 738675560972320788) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315497005) (lf 9076590792574226530312) (lf 7315497005) (lf 7315497005))) (node (node (lf 83418980732527781374738436) (lf 1335336) (lf 1153049061109858372) (lf 83418980732527781374738436)) (node (lf 16308920467) (lf 98967589650476) (lf 16308920467) (lf 16308920467)) (node (lf 183625824387086) (lf 16846274670) (lf 183625824387086) (lf 183625824387086)) (node (lf 17114783927) (lf 96766553096206) (lf 17114783927) (lf 17114783927))) (node (node (lf 101165338640532) (lf 819738698689216528) (lf 101165338640532) (lf 101165338640532)) (node (lf 1515577) (lf 9371864823832450269238) (lf 1515577) (lf 1515577)) (node (lf 5704851481) (lf 140749300785200) (lf 5704851481) (lf 5704851481)) (node (lf 3293449) (lf 130851950936086) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 17181802604) (lf 13221666949)) (node (lf 57727112224777) (lf 7895990173451506008088) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806208975238779568176) (lf 1130493675819008012) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 1153002877594271752) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049483) (lf 107215269134352) (lf 9002902911963730853926) (lf 95118293049483)) (node (lf 105015240155279) (lf 11543085096) (lf 105015240155279) (lf 105015240155279)) (node (lf 4899512329) (lf 1130534358286712852) (lf 4899512329) (lf 4899512329)) (node (lf 8523735087) (lf 8781541966586139164680) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136348821) (lf 900815587818102830) (lf 1153055660998295662) (lf 117110136348821)) (node (lf 99517816152213) (lf 7527082325669036064814) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 891802896575283236) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248985321) (lf 7305703364793423233038) (lf 17248985321) (lf 17248985321))) (node (node (lf 990895282651873428) (lf 94560953106448) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288719513) (lf 112163608428616) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 891820488761327684) (lf 1827019) (lf 1827019)) (node (lf 3162391) (lf 9076590800270807924758) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 7231916400593078714404) (lf 13355786375)) (node (lf 26941055131685) (lf 9371846792941266337816) (lf 26941055131685) (lf 26941055131685)) (node (lf 565315) (lf 1130537656284774412) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 127552476479496) (lf 7986864231) (lf 7986864231))) (node (node (lf 3154255887) (lf 10200834072) (lf 9076680886557006659632) (lf 3154255887)) (node (lf 26941189365777) (lf 1144013269854748712) (lf 26941189365777) (lf 26941189365777)) (node (lf 876619) (lf 882790749182656534) (lf 876619) (lf 876619)) (node (lf 7986913395) (lf 8707538819708075819020) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517546404981246148614) (lf 12886237248) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 9371954891426951331886) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364884) (lf 1130504672680280102) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1720444884832141374) (lf 108861583835156) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1466531) (lf 918828887084204048) (lf 1466531) (lf 1466531)) (node (lf 1548467) (lf 139652204838996) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 1062958374113345606) (lf 15101305045) (lf 15101305045)) (node (lf 3227941) (lf 130852890460196) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 135251742343216) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 12885426192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4094074909) (lf 1130494775062216712) (lf 4094074909) (lf 4094074909)) (node (lf 942187) (lf 1071986464089030764) (lf 942187) (lf 942187))) (node (node (lf 79791760533807327459983364) (lf 3482023) (lf 8707908128071660404772) (lf 79791760533807327459983364)) (node (lf 130304812916909) (lf 9371720694350722990108) (lf 130304812916909) (lf 130304812916909)) (node (lf 125908377247941) (lf 1130531059349127182) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257865) (lf 8560036922513145774088) (lf 15638257865) (lf 15638257865))) (node (node (lf 10109185075051545919507) (lf 95668450738216) (lf 8707908139066776682552) (lf 10109185075051545919507)) (node (lf 105564995961004) (lf 1144031961552699432) (lf 105564995961004) (lf 105564995961004)) (node (lf 15906480269) (lf 16845766704) (lf 15906480269) (lf 15906480269)) (node (lf 1103514964915290292) (lf 8707745985290935238668) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3825410071) (lf 14362894422) (lf 3825410071) (lf 3825410071)) (node (lf 100617327796375) (lf 123157382692916) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 1130511270421233712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3219847) (lf 8781541973183208931348) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 129755660517446) (lf 4630618117)) (node (lf 57727112241189) (lf 85772107743256) (lf 57727112241189) (lf 57727112241189)) (node (lf 516143) (lf 1130537656016338952) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 8559919828922833928200) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3416479) (lf 7231952430489609371686) (lf 9597722763)) (node (lf 34637770711055) (lf 9371864809538799108124) (lf 34637770711055) (lf 34637770711055)) (node (lf 963880284776317062) (lf 792718756500865044) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307833233612) (lf 8560117987306438590472) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 117108257235091) (lf 878297596391964716) (lf 9003056051943247773766) (lf 117108257235091)) (node (lf 29140480991253) (lf 8265006130714777223212) (lf 29140480991253) (lf 29140480991253)) (node (lf 1835212) (lf 16509788278) (lf 1835212) (lf 1835212)) (node (lf 140204310421719) (lf 127552879132686) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1286299) (lf 963853888912556048) (lf 1286299) (lf 1286299)) (node (lf 35737953558569) (lf 9371909859828724056118) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549285556453179416) (lf 891813891691561016) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3195149) (lf 6125057705276382412822) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543577607) (lf 3457359) (lf 135256305746036) (lf 1543577607)) (node (lf 57728185999369) (lf 8264952076524132401176) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187618913452080) (lf 828747552983023628) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443613413) (lf 6493929528659879837704) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093893) (lf 1335312) (lf 9076843010646034153510) (lf 112710479093893)) (node (lf 105015105872015) (lf 900815587817930792) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595147973) (lf 1130538756333289492) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144045712696983726) (lf 9076842994153359736840) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822230220957885309074) (lf 1144021519413788718) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025317) (lf 8264961095818015064110) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433477) (lf 1062939682415673380) (lf 7852433477) (lf 7852433477)) (node (lf 140753999134952) (lf 1153018271159943182) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 157234323701774) (lf 105557411561488) (lf 157234323701774) (lf 157234323701774)) (node (lf 12953526453) (lf 9371900862525073948744) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 1062957274601717828) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 8707745990788493377558) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 9002803831672416895012) (lf 11208417415)) (node (lf 26941055082509) (lf 9371900836136794882072) (lf 26941055082509) (lf 26941055082509)) (node (lf 1614019) (lf 698140415144149006) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 17180983304) (lf 7986798631) (lf 7986798631))) (node (node (lf 95667109314694) (lf 1144021517937393688) (lf 8781541988576371720240) (lf 95667109314694)) (node (lf 3288719401) (lf 12214255656) (lf 3288719401) (lf 3288719401)) (node (lf 15772246155) (lf 1044920335768289302) (lf 15772246155) (lf 15772246155)) (node (lf 16443662515) (lf 101164465455116) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879239) (lf 954873085252239432) (lf 118207768879239) (lf 118207768879239)) (node (lf 30239992635415) (lf 8264961099116549947444) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1130512369261789222) (lf 1761367) (lf 1761367)) (node (lf 141304358953151) (lf 17181081620) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 29139809902597) (lf 819750793317302288) (lf 29139809902597) (lf 29139809902597)) (node (lf 1564851) (lf 85221547401228) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 1098987171132375110) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 96768163708966) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 129753513033766) (lf 155655)) (node (lf 88255274414894044026257412) (lf 1144009971319816208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1466523) (lf 698136016694919176) (lf 1466523) (lf 1466523)) (node (lf 139653010940118) (lf 140750777180230) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 13745036271623) (lf 3195235) (lf 8707691955289546227748) (lf 13745036271623)) (node (lf 90673421238059478307651620) (lf 774704900767809564) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 46734412161093) (lf 1130493675953225742) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 7305649318299359805448) (lf 15638257831) (lf 15638257831))) (node (node (lf 95667109314694) (lf 878297595318222876) (lf 9076870037741356564528) (lf 95667109314694)) (node (lf 26941055115281) (lf 1144019866924613672) (lf 26941055115281) (lf 26941055115281)) (node (lf 51132458639373) (lf 1098963531296833558) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007157) (lf 17181016076) (lf 2007157) (lf 2007157))) (node (node (lf 963853893275631750) (lf 954875276826345539) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855638) (lf 8265006135112823734324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667543) (lf 1071947981182058534) (lf 7986667543) (lf 7986667543)) (node (lf 9445881521099733975230) (lf 7305658332095684329492) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597579) (lf 3359035) (lf 129754720993336) (lf 1597579)) (node (lf 100617059360903) (lf 1144024264971190288) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058221) (lf 882790748243132424) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 1108016360619688046) (lf 1876163) (lf 1876163))) (node (node (lf 110511187370119) (lf 3277173) (lf 1153051257985663012) (lf 110511187370119)) (node (lf 6936768500368374268044) (lf 7084369465202851627036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8412670170696942895236) (lf 1098963530759962638) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 1153012773199069192) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161436819) (lf 107215269134376) (lf 1153055657374416952) (lf 14161436819)) (node (lf 1466419) (lf 8264925065921484406828) (lf 1466419) (lf 1466419)) (node (lf 7449698375) (lf 13288824902) (lf 7449698375) (lf 7449698375)) (node (lf 13798700558169410289718) (lf 81373390077966) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10330428896601853558792) (lf 17046986878) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968320663) (lf 8265006136212335362102) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167561) (lf 1062946279485440048) (lf 5839167561) (lf 5839167561)) (node (lf 3350935) (lf 90170020102166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 129757942218856) (lf 10000343173)) (node (lf 57728185999399) (lf 954846689523728408) (lf 57728185999399) (lf 57728185999399)) (node (lf 17114341567) (lf 698136016963354636) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 6493893499862860808200) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3473791) (lf 9002839861568947552294) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 783720896249823272) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 4899528773) (lf 1130511268542185492) (lf 4899528773) (lf 4899528773)) (node (lf 130307430383788) (lf 8707745983091911983112) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 99516339658901) (lf 918841537910636588) (lf 1153055658313941062) (lf 99516339658901)) (node (lf 64324987297813) (lf 7822338316140471222316) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704933395) (lf 1130494776941264932) (lf 5704933395) (lf 5704933395)) (node (lf 9372058511608756486326) (lf 17181032462) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1279072873654419468) (lf 783712100156669968) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 31339638497305) (lf 9371864829330008408128) (lf 31339638497305) (lf 31339638497305)) (node (lf 1558312547454173258) (lf 1071957876786708536) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3490065) (lf 6789149499130388987926) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764852231) (lf 3277145) (lf 7231871364596804927524) (lf 4764852231)) (node (lf 11611234443) (lf 8264961083723387158552) (lf 11611234443) (lf 11611234443)) (node (lf 141300197695665) (lf 1044920335097200652) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369543845) (lf 1153003977105915912) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891447050372) (lf 734172511369134104) (lf 8707691961886615994416) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 819754091852234792) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15638012101) (lf 738675561106538518) (lf 15638012101) (lf 15638012101)) (node (lf 7449976881) (lf 9076870015751124008968) (lf 7449976881) (lf 7449976881))) (node (node (lf 3691192343) (lf 900819985864613942) (lf 3691192343) (lf 3691192343)) (node (lf 9002857885867424759972) (lf 109962840309806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 1130537657895387172) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040507) (lf 82473304375316) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 327696) (lf 303139) (lf 303139)) (node (lf 499755) (lf 9371900864724097204300) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 1130537660042870852) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 91270471270436) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 101166881374256) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 864791188308672528) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 2056347) (lf 698140414741495816) (lf 2056347) (lf 2056347)) (node (lf 17248821469) (lf 1071984265065775208) (lf 17248821469) (lf 17248821469))) (node (node (lf 22541129293829) (lf 3309929) (lf 7305793448880598712356) (lf 22541129293829)) (node (lf 97318390292645) (lf 954848888546983964) (lf 97318390292645) (lf 97318390292645)) (node (lf 97926681079912863791333380) (lf 1130500273023090702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 9002749773083725561864) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175837705) (lf 963856087935901724) (lf 7305793459875714990136) (lf 26939175837705)) (node (lf 3288702993) (lf 13422362664) (lf 3288702993) (lf 3288702993)) (node (lf 13758980293) (lf 140747891458070) (lf 13758980293) (lf 13758980293)) (node (lf 13724904574675183108148) (lf 8560036924712169029644) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 963870385950048390) (lf 963886874261880867) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669491) (lf 109963242962996) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 1107976778201088038) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249067201) (lf 1153018271562596372) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1089541) (lf 3522875) (lf 108864805060676) (lf 1089541)) (node (lf 1035927981531652258) (lf 1144030862041055248) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4362592311) (lf 1044920334828765192) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 1108019659154571380) (lf 1892547) (lf 1892547))) (node (node (lf 109960357789828) (lf 3252619) (lf 7305703377987562766374) (lf 109960357789828)) (node (lf 8707709974640019669132) (lf 7822284264148849655836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6912925767) (lf 698140415546802196) (lf 6912925767) (lf 6912925767)) (node (lf 9224444023324234301610) (lf 8560081958509419560968) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190542357) (lf 116559171977256) (lf 9002902928456405270596) (lf 46731190542357)) (node (lf 16308936883) (lf 7379508371979579588652) (lf 16308936883) (lf 16308936883)) (node (lf 183625824419910) (lf 15838961772) (lf 183625824419910) (lf 183625824419910)) (node (lf 16577880247) (lf 8781325797102559870990) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094446217) (lf 83565568262160) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 109963377180726) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839069209) (lf 1130537658700693552) (lf 5839069209) (lf 5839069209)) (node (lf 3178761) (lf 107762206408726) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 130857722298476) (lf 11074117765)) (node (lf 57727649128485) (lf 7895981166252251250712) (lf 57727649128485) (lf 57727649128485)) (node (lf 1144019871287656622) (lf 10403020812) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7852564549) (lf 7305577260705321746440) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 10939072528) (lf 1153029267886997542) (lf 42334217805837)) (node (lf 105015240155303) (lf 918828887084204072) (lf 105015240155303) (lf 105015240155303)) (node (lf 4899528713) (lf 1130531059751780372) (lf 4899528713) (lf 4899528713)) (node (lf 8523735087) (lf 1153029265873731592) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136316053) (lf 864786796906020910) (lf 1153055660595642472) (lf 117110136316053)) (node (lf 101716973740197) (lf 117659287601196) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 1130504672546062372) (lf 16309215443) (lf 16309215443)) (node (lf 17249001705) (lf 8560036925811680657422) (lf 17249001705) (lf 17249001705))) (node (node (lf 103914386137229) (lf 954848888546885648) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288719541) (lf 123158187999296) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 1130538758749208632) (lf 2056413) (lf 2056413)) (node (lf 3178773) (lf 7231916392896497319958) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9002758795676143108132) (lf 9597689991)) (node (lf 15771984011) (lf 7822320290746845429784) (lf 15771984011) (lf 15771984011)) (node (lf 1153027620231151792) (lf 1071941932861472780) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986815079) (lf 101164197019656) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 878297595049787416) (lf 8707746005082144538672) (lf 1171471)) (node (lf 1450033) (lf 954862082686615592) (lf 1450033) (lf 1450033)) (node (lf 1044945627757707400) (lf 792718756635082774) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 202317522370608) (lf 78074720927756) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 5838659603) (lf 12214362166) (lf 5838659603) (lf 5838659603)) (node (lf 9002857885867424645268) (lf 117659421818926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 792724804284579878) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056427) (lf 96766955749396) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 819749693805658128) (lf 1351843) (lf 1351843)) (node (lf 1007659) (lf 117661971955796) (lf 1007659) (lf 1007659)) (node (lf 6241820749) (lf 140754334285892) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 108862657576996) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 129754184122416) (lf 1335429)) (node (lf 8412526040113556504708) (lf 12214255632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575917) (lf 738675560167014408) (lf 4362575917) (lf 4362575917)) (node (lf 827427) (lf 1130538761970434152) (lf 827427) (lf 827427))) (node (node (lf 40134926016521) (lf 3375473) (lf 8707755005684329529380) (lf 40134926016521)) (node (lf 97318390243469) (lf 7822194192156302082076) (lf 97318390243469) (lf 97318390243469)) (node (lf 125907840344261) (lf 891797947900542990) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 6789149491433807593480) (lf 1908841) (lf 1908841))) (node (node (lf 1225005488064806920) (lf 1144021518205829148) (lf 8560181064089500958776) (lf 1225005488064806920)) (node (lf 4362477585) (lf 14227767336) (lf 4362477585) (lf 4362477585)) (node (lf 14832738501) (lf 16845684774) (lf 14832738501) (lf 14832738501)) (node (lf 16443547861) (lf 9002803818478277361676) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677910037) (lf 14228676692) (lf 1677910037) (lf 1677910037)) (node (lf 101717107859607) (lf 116560312827956) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 828759098861748272) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 1153022669609173012) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 135253084520516) (lf 4630585349)) (node (lf 26940786663461) (lf 702645107438092312) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228309039) (lf 1071941932593037320) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 76974940848136) (lf 1925283) (lf 1925283))) (node (node (lf 1138699) (lf 3449251) (lf 9002803832771928522790) (lf 1138699)) (node (lf 61026184060967) (lf 7527172387765978988572) (lf 61026184060967) (lf 61026184060967)) (node (lf 127007083520135) (lf 1130493676355878932) (lf 127007083520135) (lf 127007083520135)) (node (lf 13429720636300764741676) (lf 1153018270757289992) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 83418980840614172431630340) (lf 1597480) (lf 9003074065242245660740) (lf 83418980840614172431630340)) (node (lf 8929043885775664726162) (lf 9371756731943835041836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101173961) (lf 16375832692) (lf 15101173961) (lf 15101173961)) (node (lf 16577781975) (lf 101164599672846) (lf 16577781975) (lf 16577781975))) (node (node (lf 828746454143238280) (lf 864774695634010128) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558581) (lf 116560447045686) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510157849) (lf 140754334122032) (lf 6510157849) (lf 6510157849)) (node (lf 3326217) (lf 134150485868566) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3539277) (lf 134156391448686) (lf 13221798021)) (node (lf 31339370061833) (lf 95667712540696) (lf 31339370061833) (lf 31339370061833)) (node (lf 1441187619047702584) (lf 747682759690207244) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 82472499068936) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093899) (lf 112155286855696) (lf 1153030367398641702) (lf 112710479093899)) (node (lf 131404458762415) (lf 1144008871808172072) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729259970569) (lf 1098963531162615828) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773485231) (lf 1153030365385375752) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283269) (lf 11678277678) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916265447589) (lf 98967723868206) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 1130512369127571492) (lf 1744981) (lf 1744981)) (node (lf 17248985273) (lf 8560081961807954444302) (lf 17248985273) (lf 17248985273))) (node (node (lf 990895282651873420) (lf 95660598951952) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526455) (lf 9371864833728054919240) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 1130512371275055172) (lf 2056415) (lf 2056415)) (node (lf 3277079) (lf 7305739397988488773654) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 7305703376888051138596) (lf 10134610055)) (node (lf 59926403964965) (lf 112160387203096) (lf 59926403964965) (lf 59926403964965)) (node (lf 581699) (lf 1107970729880502284) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 129751499767816) (lf 7449927751) (lf 7449927751))) (node (node (lf 3154239499) (lf 10939990040) (lf 1153029268558086192) (lf 3154239499)) (node (lf 3288719405) (lf 864791188308672552) (lf 3288719405) (lf 3288719405)) (node (lf 614411) (lf 1130511268676403222) (lf 614411) (lf 614411)) (node (lf 111830139851395719213236274) (lf 90169349013516) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 100615582834835) (lf 12885450816) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772698647) (lf 139649654702126) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 882796796832153638) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884832075838) (lf 127553281785876) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1351717) (lf 11543085072) (lf 1351717) (lf 1351717)) (node (lf 1548459) (lf 123159664394326) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 1130533262130511942) (lf 15101305037) (lf 15101305037)) (node (lf 3260709) (lf 134151425392676) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 17181311024) (lf 1335431)) (node (lf 88859811120685952419553314) (lf 1144019866924613648) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4094009373) (lf 792718755695558664) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 1130534364192292972) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605864921497911300) (lf 3539315) (lf 9003056033251550101540) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 95667980976156) (lf 130304007577741) (lf 130304007577741)) (node (lf 117111747289221) (lf 1062934733740933134) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241481) (lf 8707610875103090622472) (lf 15638241481) (lf 15638241481))) (node (node (lf 10134659219) (lf 107214061027368) (lf 1153049060304551992) (lf 10134659219)) (node (lf 11879694508) (lf 15033172008) (lf 11879694508) (lf 11879694508)) (node (lf 130306960629957) (lf 12349300792) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023543) (lf 8707754992490189996044) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 1144031961552699427) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968418983) (lf 139650057355316) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108003719927611542) (lf 891809493645049904) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260675) (lf 8707908119275567382548) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 130855172161606) (lf 2483200005)) (node (lf 31339370061863) (lf 810731499300388888) (lf 31339370061863) (lf 31339370061863)) (node (lf 8523341871) (lf 1107970729612066824) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 8707493781512778776584) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3359103) (lf 7305739406784581795878) (lf 13624254603)) (node (lf 61026049777679) (lf 116558702215196) (lf 61026049777679) (lf 61026049777679)) (node (lf 1035937878814244998) (lf 1130500273425743892) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307833233580) (lf 8707691939896383438856) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516339626131) (lf 810742501865848876) (lf 9076843028238220197958) (lf 99516339626131)) (node (lf 33538930286629) (lf 105564659515436) (lf 33538930286629) (lf 33538930286629)) (node (lf 1835208) (lf 16846340214) (lf 1835208) (lf 1835208)) (node (lf 140204310421687) (lf 129751902421006) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269907) (lf 10200743952) (lf 1269907) (lf 1269907)) (node (lf 35737953558553) (lf 123157516910646) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549291054145536024) (lf 1130512370469748792) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3244301) (lf 6789140491931134230550) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 17181868148) (lf 2617319431)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (node (lf 106115691389105) (lf 1130504670935449612) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676933) (lf 6789077433839769534472) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835717) (lf 548880) (lf 1153049059096592422) (lf 112711552835717)) (node (lf 131404458746023) (lf 918829986595848232) (lf 131404458746023) (lf 131404458746023)) (node (lf 110514274869385) (lf 140747891441684) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407344877742) (lf 1153049057083326472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230218758660702340) (lf 900818886352986164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 100067235512366) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704818709) (lf 1130533259848810532) (lf 5704818709) (lf 5704818709)) (node (lf 140753999134904) (lf 8781478919489890746382) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 19193315342) (lf 109955994943504) (lf 19193315342) (lf 19193315342)) (node (lf 12416622745) (lf 117661166649416) (lf 12416622745) (lf 12416622745)) (node (lf 1728667) (lf 1130533261996294212) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 1153029266813255702) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 1153018272636338212) (lf 13355901063)) (node (lf 59926672416805) (lf 8265105198911463276568) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630403) (lf 1130485979371716622) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 6125057697579801018376) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597698182) (lf 89620666974236) (lf 9002902917461288992816) (lf 9597698182)) (node (lf 35737416622097) (lf 900825483422728232) (lf 35737416622097) (lf 35737416622097)) (node (lf 1053954476615417994) (lf 1130531059885998102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577880275) (lf 108861046964236) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782161559) (lf 13423108168) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 100067638165556) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151175) (lf 1044926383417786406) (lf 5839151175) (lf 5839151175)) (node (lf 141304358887615) (lf 7231862348601457147924) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88253503491431971867082756) (lf 864786790262095888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564843) (lf 96767426125872) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1130537660177088582) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 101166210285606) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p37069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e76011801d01fd1e6e007879d0f3547c635584fe8a2302fc28880e6898701fc26147778c161ddc8efd17310f1470618c91c08fb722dc3ed400b8016000491344c388fe165c34784c2a3b311343c551d78cb212827d4c65b0d41022e91187b28013017c030805b021e002479d90132006016404541058c8e080a004c10f00ba017c02d805900123cac7d48fab01170b44082408783e247c2004c009021e0224043808b00be016c02c91d923be475c804868b2422487426d9000a3af0164349925523ea04141d38f3d1e823d14337921d0dbe136c3538f3923ae3cfa8efd1df1e660b6480451df85a60b447a051d99e6a3ff480c87d185c2041209ac1f10d2608c2004c089010e022c02f805b00b204d400491d90fa249540828f3ca3b348ac80247d183e21a4c1688f3d09c21f449274009826a0224045805f00b601648ec8009020a3cca004c0590d26041400451d9826a043c04480870116017c02d91df242247628f8c3970465477e168869300b20026004921c8fa348b4119400983e2136c79c800923e21f4479885091e4e3cfc02982990cc2084a09ac47f021e0224043808b00be018402c8ffd0d2648ac261921d202a15f426d866d202200248ef81351fd2155c2ae8f6f2036047c029836302be490c0bf91fea4b70f643b1525988961e1292bc5650ad6179292ac1f10d0e08c28efc00b0002477a929c3330821494638d8760a49f11fc27086850981493619583aaa49701540af5249a4622082433c8b911111e863d088670b79491e1398320a43f06f490f5245823e062a916c17f14891e2e3b5878aa4272254411422d83e208b2908c0592456401423f921320121a2c2618597245a19bc80551d9a422136c8ec86e5200d484e02c922b200a19b423f922d09861884315868f2016484c28085090012401c7f382990d8148b602c922b200a19142be8597245a402a921c69308fe043c04480870116016c02c8f3505c248ac2619019202a15f42cb86450cda4074916d2130a0248b434d52418c1214f291fc47d03de015c016523d8a92179291dc4dd2451476628c853a915348e434d4007800e00048ec47a38f4622a2652cca51942179291cd231111548de3338057094948d643b8846826b157c00380010269476609b91d90b7948ce432923191761fca917c57d0b7928fe1db8a3ea45b22343d0853d10ce18242df522b89c248a6342921c94df157c53747fb82421042004c66d0c8a002400091f10d36033444882030f4f1e9c3fd40c5838203123e8c55f0fa10b2e16782cb08211f4600580010c8a19b43e851df8c8a1f4634d91d3092104d62de91df10ca22ec06587d10269489e2de91db0921475e28491d6a44b2234911c89510cd488606080fea43f17941fd81d8a20f19b43379106897b11fc25e521d88fe12fa90dc68b0d260b92902c1f12409483e23f920e8f5b1fbc30587ad1105481611986870d2613ba3f2d2050fc9486636482e8a42f14c490ac7a90fd5463e43c860a90bb463c42e52138cde475a908cf3920220b44800520f8d2612fa906c6910465482e0f88234a413047c0c251638bf2458a903c42b03a948164608878a407054c0a0802ca40304f40a6802ca3ff404c8fa8ffc83ab17f40ea51fd8bf615ca8fdc68f23f311fc26151f788fe1a4c26151e7837a479a8fac1f10d2608d28f9c78d0f1e2f3a457c8430f7f22bc3df51f18cda475a8f2c1bd23c921664608858a3df21143e9c8950fa5224e4578892a3b347643e851ed917621028f5c693046547a63e3887a8f531ea442e480b917a202a8f3c5ff23cb10940eb51e3908e21dc3fc51e1884646da8efc00b000212348eec5bd23b721048ecc8bb10c945962ff91648f0b1dac3c251d780160004322848f23ab1a6c8e9c8411176222a8e8c1c101fd22fe35386be8ddf22fc37751cf8d121b6a8e6c26505c9472e31686330db5472631086230db5471e3668773238b1bc445fc8bf1182225a8e1c157093e15ea44dc7a911351dce3b386cd0ee547062118468a37f0f6c8b751bd880a0bb28ddc1f303ea10428dcc5c30f9214cc3d68860a36b1d9c21a86cd236a115a8dbc265055945ae3b3916aa36b459c3bb516b8d9a45aa8d9c3f705d946c627d85e4a35f01bc057801301fd46b603b80fea3571ea43e281148fbf20d43e3c8bd0fbd1eae41c81150f561f1a8d4c4171689206645e8818a34f120424185e4a34b037c10482aea3470c5c22c51a1865646728cfc4191571467613284270821466e214814708b946660eb81d30852057a8cbc14f0375465633184a6a3271fc48c8c8b90ff91b8e8b3845a8dc31b8431586e2a2ef03cc8bb41038206006c082483b8f5a20ea40bc7ad102d22163b387768f331e64442861ea317462c3bb518f913a231a8c6c17b0371462e4638813913a204a8c4c14f0369203e460880ea30f047c01651858a9215d28c1c25d0de5460603780fea2ef1d9c8bb517f862e10cc22c917d83c645ee419917991821f928bbc6cd08821ddc0f1917591921fb644087eca2e7230445f517187ea0eaa8b7c42108d145b621382a8a2d710d43bb916988b2459e45f88c1106545960de80e122c710ac0eb51618192072c08a915f8fbe22f43e141d5837a05240ea445d837a075222dc45d07ca116a8aec5ed083207228adc43303c145661df842f08b5455e357840b0bc9) (ReplayFast.packedGroup 6 0x8ce11993a587161042247c03d019a123a9d1c60523b14e8622883cca3a7010492f91d326014e7e123929f273b4a0c34d539b81564e660098100a41b07c41d3920c8fb31e6c42641758fb205d29cbc1f1046608c41c582ca8d8f17fc363532d83e24cb2980c4750c8a4c02448c05f0d3622449c553958fbe114a9c4c4772711049693185e5024a15529c9c08123ed4b1e09185e48adb15b496353918cba1af2248c47509214e3e0f482228a4307a43398520a71b042404f423580fa07c41d38234a3d707c48f5538b8066068405053898b0a12c2983c1e9260d47ae1cb91eaa70f19cc98d538580f647e29c1c10f013d4e0632192d0a65b1a4499652a38d4e4a8a9bfc6a90bc94df635386bc912322443db537ba50a02829bcc11b032e05d29bbc1af26b54cee2ca933aa6eb11fc03f859709814dce2fd8574a6e31a1425fc47f00ea12fa9b7c6810d414db632785630e1d4976122837924ba4a7a9b5c023020d209e460882707e1208e41188950f654da608d81970abe010409b5367834215842de531b83d2090498d536581c2056a9a7c585269d4d8e32a80a4a6c318cc36f534f88ee091433f934f26bf0ddc98f484188ea068c420535d88ea21029adc04701594d6623f868509ca12fa9abc1f123d5221e3938887100d4d5639d83ae916706a4058457b808e02aa2bbc5770b9615ea420c55f008216f44328869117621dc42088b30922185439353538236157c0ba85bd0fb31f64418886aa6a31cec2cf44a788fa129a9a7d30d09614d362fe81d2a697188c36f53498bb617542cc5347880a0b8a3eac0410abe046c2488175107e22e43ea46178c2e184c290c37704450d6623e80510a410d461ac835108214a7e0f4929ea68b21042af88bb10ca17029a1c35f02b94d0608d8174a67f0b4492a533d8c5e18c401652fd88ee0e0497e931f261b4c3442845218a46129228ac5210a2a179299dc58f0bc94ce60bf81b8a66f1a9c99ac6db26671cac31e43a580c24c5a1cfc39f074a1042998c4dd0d41221e41888b48c3f22ec443861e908f07c411947a38f46211a455c8b911554cbe942809ca53f19f494f40a58d4e1b02051c0a300020292996c39904654cae23a803709214ca635386dea48b06ac922477b8ef61b82993c7c70fcd4c961368410a50b4a144204729839e0582392c7290c321c92991c03724f14c860f4867d0702088a98fc1e90cfe088a98ec687010d4c6e15a8220a6330acc083531788ee19ec2c184b0a62b0b4c92a531385b2040a988c88f0d354bde92e92f6853719cc1bb92f725064c2a148c29b05221042987c35f02bd4c3643b8804a617190434d5309a4da2222983c2b7044149e623a864f0aba12422d0c47f09be49e22cfc59f0ba61682907c081241d4c162a4859ca6071be4331863ca603157c248519588fa465297fc38125ed4bf633d858d09614bee968806125f3223c3dac0a1076321dc3da43af875e0ff41d8526183ce498297bc1e925d94bd615986e0a5e700540088184a5e300440c352ef83d20914110928b01414bb63398069044512ee23f84baa5d7200c3ebc8950fad0dbe03d84be86d70dbc1fa836aa5d345d40f051eb810247aa973c1490bfa15d2972cb8925c7105420b8b34a5c30114055801b01cd06360d281a11ee106260c6801d0311496639a9258a5bf4b7c9708ff104a24092970c25504ba3faa96fce751cde094c73452dda0be3fec1a38f7ca5b707bc027820ea5b30f1c1dc83c314c14b5e96b8f71033a3d9a96bc1a3032e3eb296ac11f02b11b1e01180d723311b0e36386230d854b4e0e9811f2331203641e880ca5a319c434d52cf8e9215d2966c261058d4b2e3338216a5930a0c59852c78ace17921cac0bd01c50e3e1ca838f08214b1622483a8a587047c0c3518b858e1d9c8c5489190622242101c1e700760a0c10152c1823e057a95fc0bd01f94af605e80e6a2131b3488452bba37610443808336a563050495842358d2208d2239c44508e54ae623e85f50bee12a295bc8cb105f0fc441e882ea56b0e1c462c8c5103b22dc40e52b388fa198c25485fd0ade1172958c5fd08b9075e0de81d6a55f02f407252ad838206f407252ab8a961c12954c8a310994a9e384888b114722ec45152a5817a03fa951c77b0db54a860f9826700594a7e1bc8222a53b1114234529b803e18f294cc2d70efe1b7294bc47700da12c294ac7f7114f2254453529386561042948c3f908160a9a947c05502b54a360f8868d0c794a2e8c887aea5131a340398230a50f027c3f9c7f3250b22ec3d85283a3222222940c09f24ff212c45c87aea4fb0994171527b9b960d0466c52798096129a93bc63d0eda1bfc2f2527583ce478c103527388621152938c475091d49be3f8926d9172212a935d26b24da401411b8ff0a4db093c1218fe6a4d73fa480a823d1ff949a61bc8af8a4cf079c10149bd80e202b24dac9bd02e626d2931c76d24c549963df87f4a4c71bec2f252618682191c01f8204a4bf1914269869aa4bb0f2c3fe88b9103d03b608f815a81d303a400980eca49f1dac30287450f0d490e21c816703c148b621e80fb03c5489e3058459242321fc440883882c7180c0b1447384ca0c6417441638ed61e44223878882bb057400a816288e307bc024866506ba085205ac47307e611c2059c0b5002202ca8ffc0550945)) (q (ReplayFast.packedGroup 6 0xcac1d65249a4920f2aa24c55f2891523633c8220a9171314a245489875e0ddc57c5487857e027ca42d28b0441520e270836ea9031a14350547f80fa511aa3ed47b272e188410a8213069e0a3c1658411072208b2a3dc29506ae083aa3cc4dd0949117e147841085ab0b5422f8322a8ef49fc04e42a186ae0a82a3ac073016151ce03780bd284551c601d827d24cd51be0208341040951b60348377271d51ae3328214a8a7010c2649453040951a6a18888aa8cf0cac22483aca8cb17242ce54638c424872a30c427236d517e0bc8128a8bb01c4a2dc1ad016151660248073288d515e32d8212a8ab0f7c3b0528384864f7c941925ea8a748c444592d0a8a3010c329944f06821e9e42487a70409513e2af8490a89b1c6c2bb544b8682498492483cc85430a8410754498ca6499c8f18490a88f1a1c32d9445908e08c410a91a10425510e3338214a883012c27480aea87f199c109543d852e084aa1dc19728734e242c287a18f42213a3ecc11b017200e43ec543780e206b405547d988ee1f649c454358092083a454d2610c8e22a2007c04108ea046c0079368a86701cc0555431a4620812a17c07509ca02ba9acc07526b150b6280853aa857012c27580ae95f70ed41d7837715f550a60a384290bfe11729d4c043092208142ab93a8a84f19cc1248220a84b017c124938aa7d74644a11931f00464faa246c0410919508e33f806d23224c64110520b85c21a34905538980d64e22a10c6f524f21c9c4158844a83f0f54234541d8b0a3efaa0dc5010d795066221846aa82f0cac1b2426d84da18f2a0ac5870e4d504e2b784a8a82318ac35e540f8e3615c2a06c681265122be32580b9007a0a0406888af24e1502e2e98572a81301d4055448d8abe1232a03c33907c550161598273063d500e2258410a7ab4c5c2c193d4a803472c3a3452180d214829ffc35f0ae14d169a2883ca7fb1a2c8fc53fb8702161c97553f98bea15ca9fbc5f50bc94fd60b7879aa7e7191434d53f191124b429f7c64504454fb68f6888b24bd4fae1b8818aa7d3050c09453e78c861a6a9f2c64f09214f8e0b4816717594f860b584b0a7bf0ad411053dd87e60eca9edc04b27b3196425253d7884a11729eac84f244616fa9e4d3c91fdd4f4e03980aea5f74bec8429065048641ca9e8c5ff03a54f3e03992eea79b129425186630ae94f2e186916aa79316147d353c78ade46529e2c07509794f0e03a925ca7831a1c35053bf89f603129dacd551aae17929d7d1ed09194e7e32a86a0a70f01c40c3538180ca0ad43398220a6bf1d9437c8762a6a7197c252534f8d021a843c691c8a6371e4c05a53038bf2074a97ec5d30ae94bee97d9079047e41aa97dc24704b2418a977c2d30d1a08c2007c7d3001d4b4e34984c0a4bb1a1426047d5832e1f52092d1a70249470e0cb9352a333017c977516189a24bea8abc1bd25a523060de9198917b107c8b0448f88ea123a45dc673273d22e602f925c916f01b49a7429b848e0a6a458c76f22ad227e23e93b4913b01e40574895808a02aa440c4cd270121fe02d938690ef017c98d461780d2185a43ac47d260521c603692fc90df01b49af410583ce0412436c5fb238508060f38200840f079c10341ff83ce07fa102c1e70409122e23a848a891b11d4246449388ea124a112c1e9044908760f4821c896311dc258422183d2088210fc1e9043d1de63b387788eeb1d9c3ba483d89a64eba08ec83d02391fbe41e87ee8f9320f43e4485f910221fa418c88110bd1e9641887a48f6f20c43db486990ee21a2428c87710a102ee44e80ba90ab227442a47c5913a1f1240dc8b710351f2e45e87ca8f7322f43dc479f917a1e7a3e6c8c10f9920ae44a88b08f7b22ec3de479791721e5a37bc89f0ded171e43a85c6905321c42e347cd90da171a3e5c86f0b8d0fc641583f08f7320a41f8411d8f9a04723cfc7cb023902ee3dc80ba801f1e7c00747978f2e003a3d2c7a5001d4ef631986bea69b06f49a653bb8d1612ea98fc06d263d0e9626783a486df11fc1b752cb83de4b2a955c76d2555080e3268202a3e312048f8526184a649828ffc47d23fd470622291c0a3af11f48eb408780fa021a9dcc6871f51458e0de9162825306fc09447058eda1c12138c1f304e11e0e3b587828f0f1dac3c347898ed61e22118c1f1046108be0f8822e89ff120427f41d1837a07420e9c1bd03a507660de81d8842f07bc10b421583de0852108c1ef0421084e0f78212894711f425144a988fa12a2357c76f0d5d130623f84c0866f07d419b455589061552107c1ef041d129623e84a4894311f4250520d80fa48329bac68f26e94c7603e931ca67f01e499f524f8896493a8fac08123e948de23e9236a76f155c2e053b58a3612929d9c40507fe0eaa9bcc02d0c5e08c2987c5490b31474e26991d2844719cc0f4939d04450ac608f930e85570aac1fb82b0a5db137c90e4873a4f2476c2e0482d8b8e0fc44168872a5d701a40f4937925d64bb2980c4d326014ec6347921ca75f010498053ad8046038a944c07510cf1a2c90e47fd8ce21ff443392d086b3197c1ac51a188924682416c881105908ce03981f125121a3416d82df04654eae34686daa7530ce40af53a780e64cb2403c831100d148612385209097172c2cc47fd83d211dc3fe884b044612c41b8857d0315) (q (ReplayFast.packedGroup 6 0x327c3f84e0b8c4e084a64fd19127be088498c8c9e986706fc0e081f1005a189cb068c6b1866084c6ae4c338c4e1a3413e96111c16584c12686a109da30cab09c27d12355846127891aac1b17442f1847d0a4a583413f894cac1b189c23e960d0502251c28482131aa1583e3758dd8ac1b084c629493d837e070449e893b0059582e13f8c52ac13070413a80ff188d581e0b481de8f43160c3d09316a99b1a4c04094ccac0b0d7410855f9819e072aa92c5eb019e072ca9295f8ac07197c32e8570ac031dbc35585e4abff07cc0f882e2abfb17b4aa2544d82ae5132afdc5490ae5085e1b18216abf317ac28655f7860e024c08c518b84c203d48c555f58bda57c28c5c2f5087e462aaf9c5ed2be247a68f4860a851b176c2ea859c85130a341f38288abe3107c06481caabdf438c26a8ea8abdb17e430855eb828e0daaaf4ce8b213a092483646338cba1afc319871c842f199410b55e7889a0bae39986050f0d0b9e17583ff05cd57960a4934cab5b10a4ad655b38e8a56caaf1c1490ae557862f794a2abbf05f40dc55dd861a1ad4ac955db8c061e34aecc44d0f11575e2fc919aa2cf11548b38774abab111c3c895b8aba7111cae155d18d2208ba094c5510251573e21e82612b9b03c48c5c6cf2315572e222831eab9356542fb853aab8f011c05755c5888a1094ae1c3e10f2611b2ae0c3e12b2d56fe177931aab47110439095a2ab7b17e4addc7912b5d56e621083db08d956de03c822cab6b1b3cad855b382fe0eb2ad8c441110956be3018610ab5b051c0e848178cc2084a163c2c7102e14caad5c0fb1eb556a609186ff8dfe1552ad3c39700fa4822ad2c70129f5568e0b9877922ea079290cc0ef24310a1e4138809050d5686ace82c6aa4f10f407d86d109e6549aacfc3dd08d956763f68814ab3717d4a975599887655a2acbc42508d95656301878d0c211436279850cab2710d4abe55918c061e2aac7c2272589563621a8774a4e70f0c939541f8886507a98dc3e12635562e8b99586ab131ccc2558598ab0f1104ab4558587865602ac1c65f094d56061898454aaff1ec404e557d8d9a1bbaabdc721070e23143ba5579829e15d2abbc5f922c6117402680d5027200b2abac81d0fd155ce33184a4aae31a34117556f8bf21172ab6c54d025155ae11d90b0aad31b344425567854e55963308214aac7111c3c7842307c211b2ab0c14706d1557e44d86f0aa6f108c18c9536aabb15242cd438584360e12aadc4f30a6555660a78368aa3f1894a8f555787c202d2aaac0fb03c9554e3c7846eaaa301fc90446ef8dde2212aa7d2150a6550063449400aa9b110c1eb8468aa97110c1eb846caa931a3c25d458b81f61d9c36a853310b621843d487cb0fde231c0f2858b0ef1217642e852eaa8f13ccaa1553baa7614baa93d5270a65551609681c8aa87221442e8532aa831014154553f8a9215c2a9ec3ff055154ee42e8778aa73055422e5537888a11baa9ac5f927ad54ce3908774aa631e4ca95552f8c021842a96d5250a15073620d85ef019e04cc0e6552b8bea1842a94d1c926dd549e90a81e4902f205c430552590aa1f8aa91c68f097d54863328210aa3f18cc35e516f88860f3c8b7551d87ae02d2a8dc053041d54660b2871f075938fe71f8f0b04a23c6aa8bc65b042147962fc91e4aa2b17e40eb551380fe12f2a88c44307aa11b2a87c7c50fd5543622493a505d9542e02f84cf0cfe028493f84b0aa13194ca3855078abe17049118041108a513aa82c1a92585540e1258170a787068c2af804123ba1242998c65b226f012410943f189ca4f0a1bfc65926610df6a4a8343249109ee32b8659226d09d602d810d013505c6021949523c649e205dc1e708ee1ec43d79231232249b4933931f096209ec13a837f06fa05c41f8879b09ee02ea8c3c077230d5406091802ca9ff19fc11054fda8e2043c94354fb82420cda905c079241553e6159936b80ee4dac0c754f7806a043c94394c6a9eb0b8408354f3834a53c60508009014553be8c8822129db0acc08154eb8c061e1aa74c07b10cd539e3408fa8a6f700dc0d2937b24f14e2e019938b250a4c029f2c56327c953962be818e90531ea441447d180f21f42a71c3b129c3223ca6fc6730d354bd697a8220a9bb19cc92f49b181f626c2a6dc0b9043a53660b6879a8577191c01a867300b61ec43d7923123220414102887f284e4e3c194841b05760af4413880905154d863169360a9af00cc26a944ea9ab013c10954d388c210420ffc34103fd52de33394b6a9a3093432883470136533e3f98204a943014ca5053a98ca64ea2394c04d0e51533633380572889532e029866506c60852a64c0510945531e3239470a98b199c02b84a8a98702fc8f854c1806e0282a5fc66d0d3552f6168831ea71b00c402d938ca977047c1ad815ea9730d7410a54b780ae129aa5ac2d1257d52ce2338324a6230ec498854b1834a028aa57c4db113d52b632294a4a957194c93892670a0209cc95e54a98cb2139c44f54a780ae511a9e3c055278d227e028889ea94b124493885ef0a8a528e2868855105151e632c9478a60f19e498354a18cb6527e1ad8214a93b020491d549b8cf221daa4ac3432929526603f9228a92f194c93854838d0a520aa43c67900620424a4354958ca20812a49c4e70d41524627c86aea91f) (ReplayFast.packedGroup 6 0xec48f6888f0df2497a6c5ce2f04b600dc6fe86451b1647b444586e924be4cf4968866b0ce637346878c631bf238046bd938d0732482c64b4d0f8382343c6c78e2718ee53d49c68ca89a1f130c68792a318de582c6814d0f9a1e582c63c4dcd9b8e37349518dd09b17096c01b8645107a124493c85571a3e586c08794f1013e0644a79805f037a362c9a18cb8a9e753ccb0dc1bd189231cc1af815d032206ac050805d189953ce0de810f29e2027c0c8819b00c253ccad3815d06be341aa79ccc923d632ba719c1bf037a014c0ad4e2f9bfa300c611803d1c5e093c1218c17183638cc41e92791816532c61d4e33a65a30fc33785d90bbe20fc93686e9186e1a340438c0f0b3a4e248fc8c2a9c5f38bc3378673187e4cb460d4e2f807a19140df81bd0d36474c4458c0b23da48c424892792a12155c61d8c1706be014c0b04dfd8c8a06fc0de82591bfa1a6c8e9888b111e47b491883b11c5e300c605803d2a12124493c8c170aae30ec0298e2b86c605826fec2590cd619b43378e330f6237f47178e2a9c6747b437c4e2f806e0694a7896089bfb30dc637803729e51be633986710cde19b433586451bfa1be461b8e2b987e4a8c62146f9806e4c8c93885010df2388c71792a31c651be632e86f926fa389a37cc65d0df21d247158d932c331a9c9464dfd88fe30ac7008e0726461d246fe5617847a3522b08c47d08fe13ba9ffc1bf037a17442ef815b27fe0562b07c65f2631582e0cd94f0a6f319143238d9b00ae352299ec66f0d354c6628c84a49bbb01841288ddc9bdb09146eec1a5014135760df81c1267931ae3958ddd0e092d1e646852d1b552d062968c8c8d8b18ac36249f586f22b9a4a2cc6b0405234e4698d18920b27cc54a80cb1681234e69788d307f2102c15685e30ba2177c48289451aba37b402580470a4a15cc98c89f509da583a4fac2810a122d1c4fa855f0216474463d53198bbe174402580470ae6178c2928d5d05024de42848b470abe4c644338cc8a6f3012c69153418172042c06853198bc6174424284c70a4a2d026f6c9451825360e69384c91a553576601804b0092011c6ae86eb18ce360c3aa8c789b0731246298c6107f2174420385df18e60db42bc9318928b313c4a28d698dd634aa635c7f9076253c24a2c945049a1934a3887f907622414469802f038248ac63594fd271a018402f8cdf992e53d46bd4c6b98d6133c1fc828108160ab46fe81f707f2174420385df09aa375402a836d199215d41a38561166131ae126864d28e21fe41d887f50f7e043c140802f18d6034400280b929fa026c2628759099e06946de94e9192131ae1fc840b055a35a402a84e7050214048eb87550eb21c6c59a8dd10682337a527c75b1ad925165278281010a0fe420582ad128a382c56a49458502234c1fc840b055a178c0df85d10bbe070491f80530cb6545c2928c6b128a58142bc8ad5048235dc65c8d8b0a12158c5a34945850235cc6dc8241128931ae14083f9080e0ed412b8d82949f0a0448288d307f2102c15685e3037e174420381c1149e0ed412b8c6b247e014ca8b85251b070da45678d698eaa14246f64c6b8d02211c3e88c85017231aa6b2c1c129e931ae12b810f050200bc1b88c6b0f621ecc3de921301a214246a88055196a360c1e583451ada1d546b24a4f920a1a04087828107f2102c15681bf03821f444238a4f247e545c9dc83d3098a32446dc88af8a1222ba527c681108e0fe420582ad0bb2177c6a6931d265a339c6b4859d0b0e066c1ec8a4ea633158c1a38b309c3b387402b804b182d387661380491aa1369e1cb92f29b0706fc0c8819f032635346738397030931ae087802f0bc617642e885df034a09d404d8c8500c2520c9da4c3380ba064c9a049458a122b3a49ec107194924163738d3291a70fe420582ad2c1a30cc1fc840b055a06fc20081c11b4e58446ae8945127a0b940f8802d11a624143738c6e920b1424b0548d39aba06f44828c6b0196234a49ecd5d037e070449e93191c3a0adc6c181f126f14c6649e81c1020e06fc0e0961503e200b423e9318ac1711f43738de09abb3574b058c6aac23369c61983f908160ab42f181bf080217440e0852508fa00b40f882e52c26585449e8d5d2c2231aa6aec27d05023572b0ad61505720ad46c356158bc617642e885df19120adc65256138382041a6d3cc3307f2102c15685e3037e10042e881c11b4e31646d58d492c2a0a0c292847d005a07c41728d6f127a0afc0838c8c98670fe420582ad0bc606fc2e881c11866369c62c96131a920a0cb0a852508fa00b40f88d6f0c6218a448c823d2926368ab0acd49050606fc0e089450a12366c23e802d03e218a46b784a509d2307c11d8918ac270fe420582ad2c19584662b8c4718a60ad413f893cac1b06fc0e09610986730cc1fc840b055a06fc0e0960d04fe0a046299611842607bc313802cac1b0fe420582ad037e07044a5894d0059251e2198456928b06fc0e08945128e00b298cc94701f632542848c469c17382c11b824d1835382e6a28241182d37d66fa824f048635126facd59046e35fa64fc7330b3130ce1fc840b055a30cc0df81c118d6360c64f802d03de357413e8237123137763aa8786993f0fe420582ad1866360c63581c108fa11fc6ee8df5007a19fc0368e0b1aba09f4329823724ce)))) (q (q (ReplayFast.packedGroup 6 0x9046c3564ba2f6115ab1bcda309a2367a09ac0810269584e6b082551c1d57fe68c8d2b0486345298cd3191ade096c6bf5319848209246d14bb184362ec2980c2571ae52b6600f80210d022b628f1c68b26512dae353868d0802101c32a8b6b251a1cbc1d648b7899e22da469c19b0b0a542a467c0051a32313c085810f190201bc609400591a6001448088ce9657010c32991e32a11246e6b0852d1909240632f804b09d24c62467cb2b1a32102c1fc890103de07c41538df51232233c13e91d103e2315c20095ff188e0ad448e48cf837a23fc0f78c530192233a480c0051202011c01796131a32246c6278d2319621b043fc92352601246e0248d109203584c0028d19037e0704016890104b2093c12180ab0c4e35746888d151a3e08541e888469203189c4808215123623426c1cd831a45246e0028d19080202ac18b9636920306f4480840b07f20a9c48d8c4f01922342b09cd2b1657001468c88d308160fe42ec84010caa13b435086810d0e1a0c6ae82e50f160124b0982a72c2a2cac5728ac70d9a31bc13e8d609657102c20082e506122cac3668d61046e361a8f1d1e324e1592632a86bcac8f1ba4637560d80925832b22cc6704fa3562b1cd63918c1590e343939eac8334441258d1eac7f011c0da563d8bc617642e885df18c609f49da4a21837e070423e804b0059273651089cd019e27cab1dc9c313c2033c4ea562b88161004b15563984fa3542b1bd1bf124d246e0df81c11232246c01656358db61d6c3c3562f86862b22b16c655117d24f62f1840b0bb210042e885df03820b9449e56259bc238bc6e393e52c0a388a717cd611b8e52846694e0ba63a340a69bc2a70d7d2dae0f88ad895c31d4c2ce4ad98caa101c2ef86a70c7a1d643a987048df3027c945930686ff1a141bf4005800a1be46954a8984ae370237cc6f91a32234c20583f90caa382c1538a8918062b64b178c2b186e19dc0e081bf247e309c01e840b080214b4603961305ca211c1b88ae12c1230fa570c6a1098a160ca108c3b0eb2532c611884118152b6661b81c1037e48fc20584010d0e1a143418d5d18360b9402982b7181630fc6158c270bb217442ef85990ae6157c2c18b6a9513346469b8e2f08161be420082e9038206fc1fc8e0b054e48fc90285e30bb217442ef8a890cd61a1c34286832c2a58cc3c582412c4a2b943668ca4951358b468c8d371c5e102c37c840105d207040df83f91c160a9c91f920503de234c32a81bd0ba2177cb1782312c2a58d4016820900a615ccb19824100be2a2456c809f15c21ebc099919119a6526c63d5635ac2a247c12096339b0e35ecb18c52d19114846908860aac5f1384350562d838206fc1fc840b1c160a9c91f88d30caa1314a408dfc9a6f0fe42058e0b054e1be42008d37098a4ee4b15c2e52c254816018803718c134dea4181c1037e0fe42058e0b054e48fc37c8d191a46349c627803700c2043c902962b109a214c8f687b7013e095c68f8759264634dab15cd332906349c33b81bf1b1615f40c3858519c54816a418d2700c207040df923f1a4600dc2058401032202743d891ed020e0b949dc920507b24c8c0dd94cb1a6d58a66308c6318ee312403096238abe1e82705c6f911a6588c70591d11a3238bc205840105d258a492a9614ac5327ac18489d6ac4f093412b8d4cac4b016c43b8805076248ac6fe809eac4714643614e0b9a321be4469865518061afc31581c1037e18dc31a802d1c161d546215265a4ca0342705c40b0802382c8e8947185d208c2705cc271876193c61b840b0802306c17282b72c26301c08580652c46306c60b8e0b28e2464c98356239876309c2e885df00a6302c2bc8563140558861fc84072a2e58340298368ac370f4c1b446f991a61a9c37c961d2c35587e01a803118a5587632a86beac370014695421780a6085ab05c0190c791be600286f91a554a06030928107494cd62be8d8a9c671a0436d46f98d02304c46986a70bb2100471986f90bbe1a041fc840b054e234c33081ef0d4e101c3aa87050c7a1b6c68c81c10f1e03fc71788d106262352719c68111a61a9c1fc840b054e19840e081bf247e174420385df0ea61d2c2b89335042a0da471986db03721ccc39a818ea66b1a040f78019266958263a78c42926315744984dfd89aa133c6ea400591a6102c0df83f9038200146fe9609247e0a9c3fa5609898a219c26c8c2b0992309a6fec00509b237f2a79c6e91bc1531e3748df8a6870ec444793f2a41731843fac65f0fe938be086810f188d37f661b8dd18dd23462687c68925451be63c386da8d83093ca6340059a3206fc0e086f9000a300c613923f182e093ca6386e9246230dc44581c1037e48fc60b824f0c8e4b443608c2a800b348c68c825b11a6102c0df83f9037a070491f82a7000a314c32380351a1e222c447923107620814b0483390322066c0d08c4d1892373602a92d49a1f07040df923f18a6191c37492d118de318c360c4db10cd001632f825b1a1e1b040024d0f838206fc91f865f0dd235843fac51901491b0632394c724724cf2002c10f0062096c13e94c729ee1ba43fa87f9000a018402f87bf0762034428086c11a1e1a9c6fc46f99a321be44694d8f9b9a1a343448d8e9b9b389c3488d869a1f343c345868f1c4d362e03084b08df338bc12d8d8b0f62) (ReplayFast.packedGroup 6 0xeac61f818f06f219f42be884083b7018c0358c0b008211d460d81e90caa30ec3279279107e2114453816d0ea630fc33e86f526da1e641a386a32386305a0b6c06b07f2101c6a683690532545a031c06b098a131ca408c2a801f34bc03581bf091a31740fb8661102e0a640299605002200bc1088339001e018c70e8c2f181630ec32284d3289e157c42287d32446229c9b4936d181e1bd461f839b030a063c0c8922e80c734ac1248d14801f34bc62e86610532084419c848d2c0a205c02b80530aee00bc008804f03ee0bbc03585d90802177c68f8107265a4bbc3c5859d00c6076c0078c9b18f6329c64a84d902da4c8a0edccfd19ea32bc68587cf1a0d003e00785871c2a37a466d864529ae05b68f79368801f06f400781eb03da2524487899f083e076c3b38286801f05b466d800f18ed05b602d898f199a335c6628c4909b219bc991942108ea02e4424816d0f49263e0078c6718e631843e7c4d92646022e37a9672801f066c02d81090172003c6ec8de509b24d9c045809c80c717642ef859d005e38746058c03181e301c61f847526d2157c08d80b900c6161c3e7898f0f2d31760358c1300d64d7462e8cb1010237c403c961299631234035935d1a3e583462e8d59006a066c02e85d90bbe4cb470a859d196236e43d7809d098a133c9698df09b7349b41d291f71be132c6035935d18ba06f465896750212319c691c29f0a3a03a268fc1bf0bb2177c03e920d072e47ac2cc818e98bb0954688448d80d6123462e8d1f2c8131766118d23185d12360358d73102e0a64029804f005e015ca5e8c132cf6016c62e8dc118ce376466684d5034a042404e87b710921234660c5010d85317602d84d904ba330462e8db9034220f4084932e9ae735cc6178c1b048e308ab3dcc9b04ba3242b3cc2990d8535366a68c17183608e46114a21837a070451056179b0e08ec6b04d6d9ada08ec6c9535dac2e4d7461756738f464db2b09d6732c2614b4b3acc9b04aa3212b39c68d05a64ca2b06ccfd04aa339aaffc2d32bfd470e14c86be9ae7470cb064d4d9a9a09441228d449a9b35cc11d8d4cac83370412a8d4c9a3f097468f5617ac2e35fc11d8d58ac2f092412a8d44ac1b37041248d72abff14b461b535d983608f460b51c384ba09146bf4d2384a6097460b4d1f985e09446ac4cb982fe06d2658c1c105a203f2570c91b276929e60d480aa94430a7c071496b8cc20a94109406b95c232e40358071037e25ac0f8920d0d0e4f3c5108d3b108e4e7c6998d230cea0dc426284e52ce6349c0c395050b0606449ae8cb080d732e45708a7900d6347c4b5c96b1a29347eb3b8047037e0fe40de84010ba2101c2ef81f100e61a1c5108847075a1d2c1b3857102c129e60358cb919c625ac68a81f100e61a1c510939f09ca06d453c4ae192d63454039806b1a320014b06964092d701ac68f823f04722b824b4c1bf038225a44b5802c997301ac68f8d2b04a60964570cd112cee3462035c5d90bbe32e40c881af035a585c57081f1265a28842ce95ff23864b4c6c18ce31a4e32c46918d3b00d6588a8e1c1f1144206b40d781bf038213140548d5d005a211c23f837119c6349c658806b1a4616148e152ad8a3a4ab2affc6871beb0f644234ae1997206b42ec85df1bea57fc57083f0acdf1d342ce4df5ac2e4744b0b8cb9035a102c2ec84012bfe59e40548d5d2cde37d43a9875b07c21e1c19186db05d937d6b378d5d0bb2177c2cd840b0802101c17186df0ea60ecc6fa875b2cea364ab3cc655081610040578045000a4dbc17683e10645585e65c81ad00de01cc03a96792bff57fcb0b96771a2159e62ec85df0b36102c200840715b21d4c17683b31bea58ccb3ad675192e38046fc82bf0702161c5ad5675880217643c58d330a5a32a42c2838116b61b545de4df598fa59e467c4cb9997259d46fa806f00e601d40388ceb19de31f467c82432cf537d6b3a8cb9037e001402280b11aba58346fa8ce3030e06141cd96729beb37d40438ce719de093c67e560d854a5832b3dccfd15b259e62968d02aceb59dc65c81bf19c601c40c3818507360e5c68896752c2d59de0248816aceb17642ef967329021662b39c5d90bbe13942cc56718ae61c72a40c655290132e665c80b3008e012c2718a798bb2177c0b2859b0ba215cc53c8d26acdf06fc0e086350c6e00b2b0bcd15047a34aa6facdf51b46585c6b7566d8d121b7ab35c62b0d7d29e66588a791a4532e648081650bb217442ef80b30156131427684e300b201bc039859b27fe15cc65c966b0cc2205c10982a52cda37646668a791be159b60f486730486323462c8d9f0fb232f2b35c5df0ba215cc2ec81650b3659acb368a791be208f46aa566d9aa208f46ec566b999a08f465a48178532205a65cc5df0ba215cc2ec81650b3635ec6bb8cb914f316142af819714f159a625584eea9731994a5c56638566598ab33c061006e027c3d887af0a5247b493694a51b1538ae2b78e2aaccb06848b05663a322088213ac241056a06641bb8275251608728c9d19324cd598620583f9037a070407280e9009e0aa2b2fc2ed063d597602280aeacb706fc0e081f1010200b2b2cc65300864a1e9439266820f0b4408356578476027ab2ac35b0ae9041e0e08079020d594e6fc96519a06234c6c3564f9b6a09046c9564d9b56)) (q (ReplayFast.packedGroup 6 0x248c3cb4a21919e001402c800f013e1ebc9368671096211dc3d881e71442323462c8cef01724fd2510c647001e19c469794f717fa311cb33920a933f37c46cf963d020a35523fad2912c6e133c6f884d71baa1fd4a634841a52205b40078841131e267c267963d192e03ec563499f801e233c0b688410bc617642e885df13ae2b84467800500b2587c04f87b12462263c36882f7020a383a4c7cb471b3d21060b6961f2522001402c88cf001e34bc35387f5108258dc6d18d9b013e19143d891ed24e21b7c280862101492106467800f13ae4a4446782f713a905b600280811082100403d840b05c60164008800f1a5e478c4cf816d1afe35146b78c57131e35da4cfc4db2c1d05b6002805902da36ac7078d6118de37844c7c4d729ed05b6b0f9291000a0164467896b100a0ec404f816d057e2b1c4c7963909ae59124c7cda309ae366a4b5c679260e088415f8c8c90831004002807b081602041718059001e34bc8f1890f108236ac6cd8d6f191a368c62c84d7290d2106007884112d632843748c9a92d7022c3d7919112d221fca4d8e0e92d335fc4a4c6e91b0d243e26d806a908334bc262806b09b2076e26a8dd882db326c26b8c9481174e34627406b8a3248da007cd2f001e022c035931903b6041c0028081011601ac0ed8661020e0014008821304e605b410a835b263201e403e8059119e210412d8ccd18ce33f464d8033032602e46f886610a5a383c35386bd0a0214640688dfd0f7a55fa420c08b00d64c640ed8107000a01e43308011042609cc0b6821506b601f402c88cf2c6e367c6468cbd18b233bc05c852d0066064c6d5809d0d4e1e963d887bd0ceb506c06841db83b6368c12a8d4883b7096c1268d5880d701ac609416d82da097412d8d9682db2a246d1408b8caa022c0f78107000a00840ed8683266e01ac609867502da36ac12b8dc682db01ac0458107182619d4002816d0102210403c852d0f4921066cf82571b791e966488257191919d63a981db83b601ac04581071826001403e807f00ee05b456c964d0cea14b46cf82411af519d66468241191112361e983df0311076e0ed806b18261a1c0b6875b2c9d076e0458107000a004432a821500d6304c0ed875b15b20f4cb27840b080201e4174822e83b719540458107000a004410a802100d6304c0f7840b0802101c2ef83ad02da01e411782e90d4e18f438a870482db05b49808d6e82db09041228d96820f013c4b5408b80d6022c60f8c1700d6092c2468c228117022c6a48a4f2c4d022e128824d1b2e018e3ad8db4801f34bc0078063020e022c0358d4d0eb635b2045c16d01161b240838299102e0044205840123a2597a0b6c10700d61d4c6a6874b102e014c0b6408b820e01ac2ec840101161a9c34081db2c6a35320edc6a70caa470a045c10700c619546c396171c4e08ec122881705320a1c6e38e2f005e08446f0960506721354711808b2c49041eb2181db09c2041a0edc90f03b6018c38f87530e961e9440b829900225882083c1db121e37e4b2189690bc6041c2e885d90bbe329426280630cea587c6b0884104a2066c7058dc6921f1a1c97782d3004201f45b5822e9083016c6378e27021251dc98b46758caa1a1cb2184c5020e178c2ec85d10bbe205c14c8053050e00441089315108e0f4c6528df91c4e334c6f08dc700b60694b1141db83b619543439643098a041c03181bf0bb2100420385df121e205c14c8053009e0a1c008802f0422211cb3c83d30a025884270874b0b320eb40c381912c5225246488ca9192e325463d86750b0621024a4c05b021214b404e8cc91baa1ec42af93ae921f590c08385e30bb217442ef890f190a13844a4490fac8613840318251020e243c3ad8e0700c6041c128890f0eb614b46564969837a348a0edc687020e018c1b89357108e08bc00882d3102e076c3d28969195214b4700496980c61a1c1b8822f05a6211c008881703b61e942ec85df26ae041c2f185d10ea6243c1288c85129314b49da490f992214b46de47a59ac2389c12887531b8d076e08385e30bb20dc49ab8687045e0b4c4238011102e01f402c9643098a018c2e885df03b632946b08d031bf2066c1d2803510a61edc04e8109144231ba0edc68706e2211c03e935703b60dec3d2852d19221d6c65647a59b7a1d6c70341db98fa14b467c406380d61234031964300d6041c2ec85df03b6303c03e920d0f4a13842cc47a5980e1a1c8fc9315186e14b461541db80c61a1c0358107180e076c9ab822f2bfe30aa0edc06b02ca100420396090759018e03584010ba2101c2ef8c1b03b6303c0318c0b032e1e946118d4d075206dc11c8377102e0a1c70e85730abe298a3d2cc0f1816065c60d85d90802101c2ef87530b3a0ecc61f83810b0e06cc532406380d6076c6078c1b0bb2100420385df0f9e35343a9859d076630fc33e83810b0e018c4b48ad9186e1e2c3668bbc80c701ac3a98c3f005e01546138063121d076e0358c1b03b61e946a687cf80a6205a3d2c06b037e1d4ca5081ab187e305c33e87a506e21f3c61393ff00c6010c00881870afa243e3ac942118751f3e0df81bd00aa0f4c0ac47a58bb2177c904818900fe16620edc06b03b60a1c6a6848d8eb6310a143c057102d076e0358c0b184e018c0ed87591a9a205c008874b1846306c0df8401080e) (q (ReplayFast.packedGroup 6 0x1e6c10a811b045e0ce4717837103320f2a438c061013e1ebc93684b110e2161468148718a5a161463e484180c2233c04f87af24da4644002807900ee21042588871260e16146754871800a01e403b9650908319dc33f8d868feb12acb19961529fd1ef600f80210caa1a9c340863d0db6176420084070bbe31aa3d2c4e72c1d018e008800500a21e946cd84d50022001402687a5197a013c6a480511b36022c007806328a2365a3d2c0110116102c20087a50d0e1ef43fa94708f6b05b40cf87b50ff11fd600892a500091ef60458011000a1fd469747a590821e9400880051a5e022c32a87bd002235ec6c3962b2c6121063d28011000a0144045800f1a5e086402f8dfd10e258acb0a88410f5e464498382210cfe37e2420c011000a0134017809f014206844204871802200143fac6550f7b1a9c35e80df0d7d1e9604586f9802248aa0edc1a114dd05b6329946e81d703ac4d9812f139103ae09981311359022e07584d901d6022c69784c506b2076a075cd2b011634bc07586f9006e00d44a4816c8df303ac0458d2f0df21e943de893d0f4a34bc28e847f001e596c6b28051009a013c64a8d9b198a354402d810d013e06843d894d124621fd46f247bd811603ac37c847f0f7a596c02894f31b351ef604580eb0df21e940078d2f1292366c6bb87bd00be366c64a810d10e2027a4a4c65f295d21c66cd961510e11e963d28d2e8df3022c69786f90f4b004495646f98f4a03ac69786f9127b102c20091e323a20b8a37cc7a50116003c37c8d6f00be19d4026938b19791be63de96150df2016c438887f821a027a438c7af2322509c4b447bd81de1be637486f88f4b03ac04587bd1a3221c4040810d0f4921c623f965b009e01340408d651082003c69781bd0a3a03a4139887100b64e2a438d4491909210665e810d18f51ef604580eb08fe596c027804d0102003c69787bd197a32d4374851d19a6359463d805b2cb209cc36147bd801e1ef43d891ed10791fd6082865d04e602923dec1a101451e966e886f98bc617642e885df23a232920b6c1071aa103ae04580eb02da1be401786748df319d469787a50a3a1be23d2c04f009a004400782730f4a48c40828d108f4b1e940df87b1109a027c050810d0322349c33884b10afa47440c38c7b032631f23d2c1c100c2017c02d8cde8df306f4074416d9b3e018469781bd03821e9469792ad0ce22ffc063800f037a014402793791b3635240b680e904e604143f887f924da48d4258927109e652b20b6c51d1a5d03ae0458d2f01d605b46cf8dab00c24ab4017867117fe031c0078d2f037a01440278d9b1a9214740748273020a1fc43fc926d246a12c429394ac82db34bc2f185d90ba2177c08686e9194a4ab400891d081d7022c0b687bd298e031c0078d2f037a07040308671013e1ec43d791ed246249b425886e9180221043fa8de10df2148c082827301d51fd632287f524e1210660080c700a2013c6f08d610c8a525c3fac4f329491ef6697802f006e00d437486f9837a07046f086f91ac105b60b687bd131d1e9601787a48f7b01e48e8416d88161004172816d1b3e36ac296810319191e9601b80351b36352437cc52305770a94075416d82da017c04580c7001e1ba46008675002200bc027809f1ac20aec49e4675a55a34ba0b6c9491add022e002808b00f219d40b689691add05b60078005011601e433a8d2f02da1e9437c87bd0062591c62c47bd800a0164467800f013e1ebc8c894270da20014007807900ee594a37cc00500b2233c6d18c671afe383c01886f88ceb05b469786750f4b1fd426787a51be119d60458d2f0d4e001403b807902da0164467800f0f7a19d46318d7b19f200c404f87af2322509c97f82b32cda380233ac00f119e001402c816d011601e403b8d2f0d4e1ef442086750d124a8c63c48419a5e1a9c0078031013e1ebc8c8926d14c633aca1382b32cda4a0468547bd9be2319c6bf8cfd006219fc438809f1c2a1ebcb31966c8ceb319c6268c5718ee1344438408b82da21040458df1192e367c0078c631a5e1e949c687b10f7a00c405c8661000a00444678675298d1e9626284d700d63752045c84102da001402c88cf001e1e94268887f00fa022c018809f0f621ebc3de926d14ca01f45318c7c94cb001403e8d2f0cc2004446780b90a5a298c68186758d4e084c139867494c719c49c44a4f8d4e288628c86bc811719c4268800f188e313404587af133f49b49c4487f8ce2134400280591a5e102c20082e3133e00c462c8c4718ae21fc296880518de214435384b12cda160c63b499f8802102c171800509a20164467800f1a5e178c2ec85d10bbe027c3d79191133e32346449307194a1a9c940966d1951267e268800500b2233c007809f0f5e4644200840b05c634bc296899f1b561a9cb3692811b61267e00784d11a5e4e04b1986a70dbe4a046c749238c8a49c243bc67f10ed1e9664d8c67000a233c4208d2f0022133c2968e0f00b219843d2827304251e9669786a7017200c400787a5013d21060b6800500b2233c0078d2f08161004b0f87f5013e1ec43d7923124da267c23b884105c6089c174807d1246368c6ac8c67193633f40f394fd01721e6c309816f0961248e23b88cf000a0164007961f013e1ebc93692910ce212c45108c8518a6339c05c816f02e6) (ReplayFast.packedGroup 6 0x4de658f821b16e54db62e5859a9acb35944655369a6ae167a9b3c17d096a167a9b2c30b1c0d4d2e9748772a68b45e48b987732a32078299bc5cb0bb6149290cd5b12432078a991cd1d26454cce419932fa2f23742991cd1923414c562f3919aa61b1dbc1348410a603109c105871906cd4b9e03780ae9bd303846f452d384161c641b551aba3561faa965d17b03c14ab60dd81b500e202ba951c54925cd4a6e0df832d23390e2616083ed07114a4634f87190ec14a0e19581bd0852051c65083650cca1cfc10991d9009e47ba940c0f1087a078a917cf372b6e3ffa905d2bf00224af2902c07d046147de09f8151005947be2e481d8a38745ec0ee4f578fbe11627a7c02701fd39268bc922c9c8f18849a54e45809a4d92717c6bb1a0d389e82d904d0dca4152711c40507ee102c1364e1d81fe0bb253fc17314fd385620283f706cd2ee6533816917710cbe19787049c1f0d9c1b480530425382e39993a29c0f1164700c8331bfb45e46a84df9aabe20da6f8c6bb04161a7c38c8d069bdb48b421e95a09bd317fc0ec4de5829e340a6e0c31106162b4a3a1c2e51b820ba239fc44d0ed61d0c39f826c9bc33ccc798823d1e7936f622e8dbd03ad09b68dd826d082137760798c029bb30bfc1858b269bab013ca2b4b5d88622d726e8c4331aa1371e03d84ee9b8301e44234dbd809a039a6dcc1d708ba013495e4b5d885e2d726dac8410c7a009c0804db1865e10426d5c0f103c5368e20891bb04d218f26cfc10301e63cd26cdd64b2485365e8bd84529b1f109c1a7845e9b0f01442544d83862a2c0a6bfc073045935ee0aa81d89aef47646b7c6d90c7935b613494909acb20ec22b4d6181e645fa6acc0f102ce07726aac6d72921354607981e29a9b20ec22c4d4984d21aba6a2c04f2879318e2148c629a5705cc0f04d23884e055407081d89a3f053c2bb4d0b82aa340a683c4970cd1340e24a857699fb0f2422d4cf98c7a33ac11483aa99eb10cc22c4cef85560abc132832299d71cbc39c863c99cf10a422e4cdf819a57da66dc24d29f9335e01f94d099a719cc94147778ece1dda570c4c915c104de01f8136999b13b49e049518cfe25420edc4d503b509d602f82749993107ca924cc580be37b265ec4cf1bb9251601d8944996b093ca7b4cb189a64e2a657c65328a532a6269934492ab134c4aa46c780261b1a61dc71b1875305e2fe8c16994f112cad94ca58a92578a457c10b115d3286214956099371074aa24c97806253c264ac24729b9324626c942483ff00fc0ff4c8d8cb2524a644c041289d1da603293de8def1da437b4c3f883e30fa642c43b2a6531f603c94b494cb01d45324c7b8086525a63bc06d29fd09ee32a827a98e713549914c6f80824f92635c1ab2b4d319e038950498c717f4a9c42a1809e0a82630c2432701317621281d4931f198c4c74c5980ae50fa62bc4eb27b5314e04092d2989b015c9654c49ab0e477c3054c478bd6182a61fc5f32bf1054e0a981d898770cac0aa961a986f180c22587869857105c1858452984f17c4af84c23a2f245cc0f0837b0ee92d062f98b40982f055438d8574981f10acabb4c0b8e6a0eb2603c3bd08b5300e0f1950f022d30060b481e0917b0c3c45e4bff8ece182c3bb88790d9245e423980ef03c52ff68ef8774977b13cc2f785c696d717242e98b598e3655e25a3c4272a820d9a5a0c0cb0395147e39893328a27144c28f85e495c300dc32291610ce219149688037111622248f6926d092216a46c54ad9a42e077a544c0350c8e458209bc561068e04da537c05f284d2996271965c94c71984151821293cb47b491893a8931f0154a09496b89d64dc24b4c0430ca612424aac24727dd254e038811f0352062a4a8d389261a51b248dc91b12a2096c1248f4c92a33d5c1208f4e9237391472382431c91233e03d91d08feb1a2c36d47bd989e042464046758022487230dc6090f29022e139810480c70ddc111400f80c6304c48d8d2f001e4ab4002400f8116246c0078d2f0bb2177c03a8073014e01bc038859b0fea100420582e313ae26bc4f281690f7a33ba045c00f0cea0014467808b00ea34bc30d89de8f7b33ac15a8c7c8c3724046c1408b8cea00140078d2f0f7a186c03a808a8c370014037840100e6102c17196150c3519d648d86748f4f194c02187a69293059c671493d81f6280248dc011008a00123d3d3e5068e1e9a30dc8cf13ad0aee021865324cd022e6cf8dab00de2d02031cd2f00c60aec30d808b0f4a37f23fad2ad119d186e15d84c51a5e520404542bb9a32018c697808b001e102c0df840103820aec30d847f2cb61384a4182e323c658544a9802d00b201fc956840108160b8cb0a895112aa101c467809f0f621ebc8c8891b12d6315c6448ceb1b261fd43ad83a916b1246e2f185d90ba2177c6378d87194a536c681461b9a4e018c0458d2f0c360aee01a8037037a07043d292051aa2147415d461b80c634bc956861a90e3147435e484180424a6a30dcd2f0116018c30d8005003e195434080210d4e18f420385df10821c1438a821525221afa420c01f0caa1a0401093368feb02e4a6c461b80c2003c467809f0f66484c3d791910f62001423b8d1900c634bc04586550bc6102c2ec84010ba2177c42082e90fea1a1c03e88710c26186c33b8c6f194a340ca7e80b91236))))) (q (q (q (ReplayFast.packedGroup 6 0x34ae21c8d2aac6f45ccb1ac71f2b1958ce3e381c89037015ca2147e18fc2206c1a4557582e60e1caba81e0ac63206c3f4562bac562df41e18ba6ac570ee41de8b86ac53111418c846aac4f005400e80aaac4b1c5c31e562389c6166ab10c025002e0392a7bd4f72049587e241847d0ae15586027804d06c91c4628d90208e1b558441946158e221854386561b886a55a26b7c6d71add585e008815aac2b0ba417280792549581600d801101cd308e61187dcabff11040f053a3808a4f4a8f9c44103c51f6e21493a2822f1f6c5e78433022d28ee70084528fb71f6c2288421088a28ec1e791f296eb57fc0248364947728ec5df961507b62dd4b0294b4ac2b1f6c222842108a247ce23691f32c2745dc5fd53a3828e4e8cad6560f87823eb26e0c075015d2cf632d865706d52c0e6e08b03167958362a49609892a47f2b02cb51060e2c7a581c307160508360a8820d06d535966b28884870755d41c155ff86ca376410955f98cc21afaaf8c7210ef1573619587190e2a33e2992c76f264956de2a485fb092a15c2ad9c0f3235655e2ac7d1732b6155e621c8d50aad717ec8c24db18eda36c291ec2e905c639a634688469b3f17ec91e4ae39cea39ac11e8e688fb71f6c51d831b14762b8c6cf4b75aaf22a0a3edc3dd0fb52d862a885e488b3105c22c47db94762d845ba878f0fb5535638d85fd2b1d4e8e6ec94d506c92dd65ba843d27452dd68bb8b74a68b11049a247db94761f6c5b0cb610642367a6ecc3650cca0da23e4c7c902312d866ec956b16c1569e1308decab4310f4ae6558f82aa46123edc0b514760c7a0d3c7e90fb6069aabfc8c90ef155e60498b1e9e933d641418f48aaef011c0ad556b85fe0bd459e5561a2e61dcaaafc43508b1551603b8184aa8301bc0555427888e509aa9ec4470f1e56e2a9cc795203d37b63688decaa6703cc08a552584a642c2a8ccb5101922b0aa87ce971cfe094c74e54fd8bba173c2b94b27a7fe39bc7ff824920492b8e57182f505f62b4a571cae3060e2c9aa6ec7df08ad457e8af8118a7b717c4a7e4d83862e360a83cc04527b5418e83190792ad63aba831d4dd0492095483155058872300aa7fc5f1083253f609781c8a9ef08f47ff54f382f6563aa78d53d08d5526e213834f29355376740823d1d29536e31786350db553660848efc8dbb1a3436e522f843648ba9a5c1652695535e06581c6a9a3095c12d82412181531e11f8e98865f153c3968715065d52f63438762a96b10e46ee52e988824ba4ad854ad86560ea2a52c1971ca9526e1498410a92f03d47a2549382d63ee2a43c0ab112a011c0e854779ffa3cd415f9018a8e351bc6128259186151be6108d9904ba3692a29c0710309513e6cc8d71048a3082691c5fd1a4551266568c43021231e2a1fd2f3287b01c405554278f1e11b2a12c441190a05cc974541b887a4e02a09d41304a209147f354139cd608e473453ffa7fe091c1228e74a7ff401412e8e6aa7eb0d54208539b80de4e6a9f7c2531fcd2dae1958735075528ee51d8bcf07ba2daa9f2c44708d92dae5b58a3b179e45bc51d8bcf16d6110c195831916e610f49c08bfb0f1e1cd492c83ad07563d4e03e92ee96d73d4c51d8bcf23822efc21c8b1f16e62dac07882fb27ca1e3c9d153e5a17656dc7ae4f53977e10e451d8bcf06322dcc9c08bfb088e47cc5b58f532ae257443c24f5396e603c40818f52a7bf01cc42353db803603929d7c4c50d354e8e5fd93818d9e36ac8ba95b0947728ec1e98bbf085e045e08b8a83163e0f2418b8e0108b528ee08b8a83163e0f2418b845b270211444d289a1147606f42a58bbf085e38029c0ca83163e0f2422893a2a6f3157488a532381263b12941c6b90c79381e0b383869af717f46bd4d77aba247d4116807d0b3d28ee18b8a3a8a970cac98091a10eda152a6acc42f077e115a51dca3b1586328620c916a96bb4a543874a3b94760ed4554d33308b528ee5fd8aa90ed6113451d832b23424c8c2ec873523b20b4c1d54a3b822e10cc7008a3a9553045c55483b507a6116c5ae883322f23282554c117155132865418b731ab22efa554c323201e2a0c1e48b1e9477116c22c841914760efc5544b6ba6f22efa5a5c7450f15203e081873f81e63d1a160c6e120b5045e08b82c116a20c2c20b84351c0d152e19591a108921dbc67c42c18582051c2148de90a790b6e38d814f06d50b065618419022e097e18b916a83bb1a243a34117822e0f7c9c08bfb089a097c19582db0e6a2b0c1d6841902f62c7c2198d5101e60c443f381dd23424744640425f977e10bc18b8ca11aa107765a880c9134a26841ef87c710162d2c5a08c272be22fac5f985e70e362dac2bb857506d6199c2a581f705120a14358825f1aaa147c6bb411787be045c1958bfb16e6112c39a82ff08620eac10c80f125021fac8bc881310660b041f38458822f1cfc5b980f1028e0f7c17f8bbf16ba203c08b8085036e05940ee8ca1a2f220cc6038b1e8e7f2d745b982ff1586106422c883322f24a045b942db865606f42149381089210448d0814707a20d94650866517f6269439f83ab05b64a0a41bcd5101e646aa407c7c10f8a45e4407883703ba116c22c837707ce0b027abcf5716814ea69938b40969704ac0a781c9038a17c40648b4aa7470c8c807538b87fe0aba9c0c76b17f5) (ReplayFast.packedGroup 6 0x29ec2d68beeadcf16cc2d28a80a9a353141b34ebda9a23af412182591d2d3af6a688e9d047e3af2b72c75706d95b8e3d681dea7d30cb49f451378cc244daa2fc32d28bd1b1631086c4adc317b42f58abaadbf17ac51454f7a9ee3faa6d1c4271b455b762f685e9157d5b6e5d48d2b17995b3632f84a09b0f197c6c34e37821a042c71b5661acc20012b5dc419082e2a6ab54c0752d430124057550f8fca07828bec43322f9500e02492e6a10b1dac1959402a0d701a40314e899d124214835823d04aa543a842ce8904ba091ca87506b9d0609248324e899d1241ac11c82512a1d41ae860823b1d793a26842906b048a3a22858d6a1215642c412e8e94ad435a8475782471d515a86124824521c95a4603b807929590bce11c8fe885e30bcc17856678bd62f12b15d17924852c9615c82b520110bc6592962b05e22b2a592cb2515b60c1c4ff42f3acce0bcab43c4332cfb182c3f281e2ace3090c63b42f185e20bd44ee4be58bd617a45f242f385e627ac18289d6accf0c2c17f8311158d288e2d98a22ac63105c4fb42f385e60be44ea562b85f60bc44f85625ac824c9c6955613803a00440b041e582e60792a8bc7132c4930fe61f87df08b14f967f5951720492c0e90081ba902307e4184907e87070ca40968811070608ecb6648118652107409692432c620d221c1c44102ce0e0c92142c38d9e0ca421d876705ee5aec13088c30fce20443bc81e107020b0a08ad62b022929fe20a8d60859b05ec11383ae822b2c0c08a9613084a111cacf9613088e0454212846f2c2604540de8425088e599c16693e507c20bac0c48a7f257703cc79541d1a5b6546c0e842cd8ed6040c98982cd0f3a4aec3c2566787ae4f92b15d6c302292ee60a481d894ff29fc5dc4e078872381a652c5fd19491ed601b87b4ac2302843f99266ac1717f40eb53e5ac26045421293e4abe35aac6da554580ee061aa6cd6a92a8929fe0b38a7ea7ff5a1c5ce4d838bfa15ca14ec0db028a074208ac1151b060a7480f52839df639b40848f34822b0a7408a9613088e59f26f0c013002203fa392c04901550a76af896130646113414e878505b21cfa28fd4b90cca582a14ed6130e561cd4af88323022a099408b829d052a1cfc226876b05b257642ec84110f3a0cda14ec7250ea61d34af88b1f0646045428f829d01e637826aac43314750a7608b95f10e4a584c39a83e30e621cac191844d022a1dac1698087274e4cb4aec81b3003a00442ea85d9066e05841658291053a5a8429e451fac261cc4395844d04ca045c16c95d90baa176429e93ff0a7e58447178d55053a1abc28f8841004a03fa6aac7310e561cd422682650ed646ec941851f053e35529ffc7310e561cd43b591af00de38bc95280ff25060094013829d0d5e147a392d613163e57c4191844d0566045c08a96670f0a0b4c16c86d70db258acb0987870b92174c17581170ee20dc41d583af03ea0cccb388725052e53649ff865b0c7a006410a54d99e6e53647374725a8261c92b38c07118ce1d8c3af942b0cae59c2392d02b1ffe3cdc7f5867d00ca08ec11e82251cde409440183f11056408c2c18724accf584c58f95f1022e1cd4b15d62b20594a0e8dd8411055e5a4435d9282abe3045418c880eaaeb0324b33551988720ee4194957496070c9458147018e020cda08ac117173a2c7c18a8ac316a2546420e81f9022a2d42462c44f08210e1621d87212be223141c256d9888203ccaa356d78cba1c72b62c5ff028a5b12aa3c6cd2a8d556638d9558aaf705ccabd56d582fa01bc0dc4de9885637a2917c0f1077248ba0a9c5fd0856036c0a956d382ce3eeab68c43b2be15b3e0788c029b5710fc6d55215a42a556a164c4490591572eae5846cad9b10ec0b381a7834e0782b65c1f91fd15a0e2219682ad9308a41d756c787ea075ab62c0dd03a55b0e8b2853cad8320ccb5fd1732c355af6396854f0b3149de34792769c0f1fa440e8e06ad77098420d87b89c0f0ca41dd8e06ad730eec1a556b78e761d7ab5ad1c926f95ace5f586b516a15ac620c8d60a7534ea46a856af876e365ab50c5fb2d421492b56c6610d79406680b90190dca4052b55c025003e03f2b54c023003a0402b53c73326095a969938c9aad4703c48bf478b8e6a1e2ab50c4950a7d0e1e1dd8386ad3f1e3caa5569d8e8a4c12b4dc04d02b15a663818551066d5a5e8bc965aad2b0ccc1d551cd889247326b2c4351ac9154e2a98704ad2718c431b86daad2318e40158336ad1f008c00a80e4a43345e48b99218ad1b0eec1a455a186065682b45c6cf2b453d5e20c8f56ad1310548b55687876e2efaa6ec3c529ba326ab42d2550ec55a0e1eb846aad0315a40ae567f86620eb2b3ec42308dd594eb298832acf71f8c3e295328f571eac22d5679899e19fc8cc4b039606407ab03c0f32c0d2d2e2258b4aaceb110441b56738d0a18f2b36c6d10a654eb602693ad0e51599e2198836acc71e3c3c3557b887655eab2dc4411aa1596611382e2a557013c1f4c65b04290a1619987132555045607981150f821f0c8bc880b1aa20fa41425653a2f247cab28c04904290b268bc9173268a101490c42c585920fa4162564f8e7605fc9aa81350b3d593638b87131add591e32b871cac8b1c5c3b25641883a17c409981c8ac7b10bc22b521988824862b1cc04702b1)) (q (ReplayFast.packedGroup 6 0x196432a865b0d3e18fc3a9874b03f643bc873973f098e08e475890fb21665cc41f841fb83f607e435a82831e2657bc1288eab1d66124c3d186149e273c5c8718f13047201149e990ac9e2f131c2498845114e185487f8a651e2d224e189832520fd21ce849855d21511ade189858f0cb21d2c3a786b72216157487b46b784e60c9230ed73b0aba3baa2a0ceab0aba3aca0fec58f0d3e2f0c34f8b0f0e9e1d2c3a9869f0cb6195432c9167078642343a7874b0ea618fc34f865b0caa19648b38541078607f432c869f0ea61d2c3a79127222a21cc0c88a2501664c8a2a0c3c30c12449c88a9123211a3b0c02181f90922210c4228893114e1c2430e86b70a021502840d08b0aba42028b3c63f171e46a49bc8b0f077a459c5d751a9a24e44548468ec3008618543d18490a2cf1c7c39a832b27ca2f8c98083c9086a46a48b353e586d60cac5398be302564c04af582db2d762ae45ed958d0be258cc461537985de0c341898b47159948be2fb952ea22717dcaca50d78ea61d2c32d97010d3e1894341874f0bee5654a9790d7295a1d1a765c5f70c213b0e9bc91269d735d248474e8d9d721574761458fa2263a3434b874f0e961d4c34f865b0caa1964b91922f1d9602cc4df80990b6e16bc2da974b146628c4516858f0bea15c2765ce8d0d2e1d3c3a587530d3e196c32a86592e4648bc9f28a310a7e444c74686970e9e1d2c3a9869f0cb6195432c9723245e5c94b9690d72a5e28b450585f90bee27445148133090e3e4485e90812b8e08ec76553e58b56169c51997251459444e74686970e9e1d2c3a9869f0cb6195432c9723245e444c51997252e5a28b450585a7077228c439d8a16a22716c42d585b7145a28c44df82db0e76282c1dc8a16a1af4834b1f81b89d1b4f9434b874f0d061d2c3a986250c461a7c32d86550cb25c8c91780971d1a4c6cb92972d21ae444c0dc81b52e4e571c18f84452b2d444e9ba974b03525724b9791131f221584a78572f898e44647c9855d29e1572684084c72105435e04b8e872e4e5cbc29d4ea1a1ae131c8674e8783724dd49068e8704725d0a746c74f0ea61a7c32d86592e461a5c3a58655245e025c9f295c9016647247628e8d2e661b345424e8d9d923a3426382391daa483c750574b9d72131c75d57439d36131c74c54f1868e2e5a9f2c69f0a7d48be91794f12e862d144088b8ea3bf182c8ef8772a45f2894b968b8f245e02cc5398093078e39ba917d72d171e28949f28b4508460c64aa58b67245e2eba9f2d72d171e289413981f9063e1114ae08ab901924f94ba28ef6a7cb5cb45c781f904e606e4906941327c93b2e76583431d713a1e74284c71d0d5d269ba81b8ae775cec767508f89aa133c8878251211d5c9e05997270a755d1e300955cab8f584cae35745ade25972ba1c4212e0211aaba0d7411d163afc11c8e9eae835d04128824520d95d06843823b21855cfe12b825120f55cd684d90d70472446ab93c4230bee570cb9a9726ae7b17ec2b8573ba126094488a5275a4ea124ab9cc07304615cde62997318e764d5a439c55d10e558feb1f93d2ac2f0074b0b572f8bee4c6c18f97252e5e54bc30884452e621754ae085252de24eb4b2e81baa9e3108ca78572788865c9ab9ac423088e058c23583190dbd5cceb9981a509aa4452b99cecf1d8a131c0ce8ed726ea399ab98d5952a961d1ab96c4212e0211b2b91c74b0e9e196434f8b0f2e462c4cb968538ae5f5c04adc572dae4a2c5c2439038aa7f17d4a9f57258bea5c92b95c6b515a95ca694a8614ae4f54bc3a357238e9e196434f874b161e5c8c58f85f72e4e2c5c2d3952f16355c9e2fb97258ae2174c30857238b5616c458d8b170bf654fa84dd09b098e424ab01c5f523092c0e009801101522c0a9bfd6030d7a1dbc9bf572199364c9c6005653aca6116a22cc30d08b111561868454ae3f1a1425d554f81f6553a95bc76704c24adcada4ded81f637b2afec41d0391495603c925496d70f4c5b554d78be6535aaf1c5fd2bc52a2612a8a889a171c6c6854cbd806a32f2363c1bd0d8d079621c81e4987710a461d4553883a57f219ac3350aa50fe6205800f0d620fe415640bb80da02ea3fec06d0ff92ffe2208bfea7d701dc9f554ab808652aa2c5c4410b151f6603387d895f7059457d47d588ea1f52a80c73b0b31513638d961f289a503ca808576ae3b2c1ca128af6ae372f0c2db8a6cae334f1c1b257178bda2452b8ac41f03955c4e0bf935085b70f7c16d545f8276517aa63d4c7217a090475c54c784ae531ab88ceab215a0914871570f8cc612a2b86c43318015c2e03e92c2ae1301fc26056f180360044071550faa1e182a941c6930c793bbe5b685a516dd38de9418e371c86043c7774d878a46361a511d6f114455c1e4f185b3135d5c16906859884df09bc3574bfd97fa182ab81c305062227e2b80c3fd07e60d9a011c023002a039a2bcc71b0af15bd6091815aa8e307bcb7a546fa8e251bab7fc5eb16254a76210929cadfb17b44e856fb8bda2ae26bdc4291af54fa62a693e8adf339b480a82491ff9288e51189b8a8e351c412b825b1b8542c68fb845c9d7b3af485856f78832072ab7ac1f305515bce2f48996ade316dc2d889baa8bf1544a2f56efa46e12848ff866306d55bb632b865b06cd5bae32c84a6add317a45e456e7adce) (q (ReplayFast.packedGroup 6 0x11c4b2a458d8b1a34b4450c2a500e601bc262840d07f6100c32d936f05da14fcae183228b1b0a94201806f0bae01c4039800d081a177417188a11a5a1a0c34085a307be0ae46d6852d191d0ae6201840907660ae4682852d18fd0ae615c8c8b1926229465542b995f635d46c88d890b1a0dec15c8b5a95f714b46e48e29114b08fc2c68afa9143100c20682a500de01cc17180210ede1db40f7863d0cb6082c6d291bf05e10a9626296a081a32d64a5b400d898a0034b5493f2801b59ccb31847f0ede178420785d70b9e07bc26c8ddb0cce206c94192771b02385c15282871c1a003432480d11c250a96b3182a518b1003626c96632ce6376c898868b1c22175c23f81ef0b9e1dbc2f0840f0cce49dc70b92831b0219ac62c8273098a52dc91b881b121e227c7068c690d4a03440068e1281a30ce4a65835d199e370c0d088b8801b00c40f485570a020ce42ee87070dea4dcc387835b001a370c04a88b8801b228445287990f7e0034068571ba7ca36729f9d67318521314898868b187231643339663186210341fd890f113e4fcc156567389a6598c26a8c31098a5aa2b31c1ef0cb657ba941c76f0eda11fc94156578ed61b6a70dce170e92386ab1fc76d0ed61a441d38746a977014ca5d5611899231ba995c64509ae4caa91fc6eb1bed459e3a88e1a854b44c46d2868b1c2248fc63482a522cd48fe20683fb018e243c1564c9d8a5a327403b811f247e062c05e819118d200c43689678abf331043a78c44abdf1dbc3b6847f2ce557ae3209160ab9301dc3fe4e2b80ae38aaae3d3f31871569e71493eb8dca414a62fc4d100be1dac444888f232249b41d8822109620acc2be86e11b9214b4649807727d64afc0c88c9718bd4bd6335876b27ca37143728dc9261622248c892f496d31b345b4557f8ed6536aa7cc6e527ca3712a78c6e51b9153062849270a7cb1dbc9f254ad8ede1dac3fa53f38ede1b9461a93e5853257e29c1c4d729814de69bc8c29099e375a9bcc4c709aa30b2991c4cd1b7d4a5e3748d34a24f449c6ce52958e6e166293ac4cd1a5146a626684d31bad459e3738e0ca28f06a490451399b7e01b46ba51318ede1db40f7847d0cce18f288dc47f0ede1db40f7911b0c7a19ac34593f3224f1ba46f151238dd2387a88dc6610cca446c33986eb1b09446e37593e71c41445633886731af9442e3748dfaa1ff19143218de6a1af52dc29b94c4a19f09fc93350af80e65a82854c6632c05426e0ad95b902c1424e35a8a28a11f191426492d0a1171574327870e8cf7160c33d8726863b119c18e507995c609541248fe6a0ef10fc91686d50fda55fa3bbc6cf0eed41d621992269fbf03ecad34ea181e65a1a0fec1fd1d413c4e22396629d8700dc325849092a3194c93a4207807e1944103482184fe0934b08481f8472254230cd4390b0a18642de870f1146219235bc071008e22ca30bc3770796207c35b91910c2d1ade410881f1146464435b45958b2a5522400c76926821efc4004eb9898a07ec750c6830d413a1e0d281a31ca93a061b894f89bab00c41209382968f00d4b2b48a7852e3162449c19b0b0a16f2439c05f0482027a3d1c2971ba91c2e27686a08c3b19fc94b46158e9e1d4c81641fb8c3a07ec0fe86590cb61d4c3a5874f213640e4263911b0c2a451a35bc70f0c3251b230ec68306fa1a7c25f458f808652521bec1fb03fa196432d869f0c7e1d4c3a5874f06fa163c7758e931d8a1856021855d06865ca4a4a458f8e9e1d2c3a9863f0d3e196c32c81fd03f63b3c1bec4cf09aa424c89c9115034a00d41a1820506fa1fc43fb83712322229c385861922624dd49ab90cf28da3f7a2a0d295040907ee0fe858f0cb2196c34f87530e9e18540fd85411e264dd47628099037229b22a0c1fb0c2a07f42c786590cb61a7c3a9874b0e9e1874536971b0b6a150230eceb91d0d07ee30a81fb0c3a07f42c786590cb61a7c3a5874f01660c8c19282650f462f3cb9286b717922e242d383b9179a1cec5d447a38b6216ac5e48bcd05b61cec5c483b9175118762c786590d3e1d4c3a5874f1d862f24b92853e83f718542c787530e9e07ec30e90ea83f718542c781fb0c3b0c5450e41fb8c2a07f42c786590caa196c3a9874b0e9e07ec59f8b4717120ee45d4873b179a169c2d5854197925c945e7448786863aca0fdc65b0cb207f42c786150c3a07ec2438b8903f20ee483a8ba9098e1cec1f8907683f7196432d874b1d0215040fd461d84a2135483a44878ea61d2c32d97011c2a0dac30a81fd0b1e196432a869f008e187405882db03522f2424385b1178a435c5e744878d6a121c877461d80de01d4038807305c652b45b18ba9043642bc26390ac8c2b1d3c3a587530d3e196c32c81fd0c2a18743d18ec310e60f0c1de82391126011c9e98ea0912707f43a98b3d16fe1cec2d38b9a8d6f1a7c05986550cb61d4c3a5836b084e57ac0a581a9055e02bc86b90788c3b3b0c43982510c3918563a7874b0ea6196c32c81fd0d6e18fc44986149e2f3fac7ff823b1cdd3c4e847974a91271d3c3a587530d3e07f43d186590cb6426c449804727a65cd475084c704724452449c65b0cb2426c59e8577172e0f0cb9791148f471a7c9b84615ae7613547498ec51dd6010c1e18615252a081a35bc3130b1e196c3a782730d6e224c19281fb83fa) (ReplayFast.packedGroup 6 0x11ae2ee85cf0ae20a94255800709de00343b5846b1c4230d42ae824917ba361436e86cd1c3d11ae2ee85cf0ae20a9400384ab09de213c43188d1132211ac61e4991801a24c62ae8bda91a31b74ae386e50dba38b43a88bd890c751bc61293e50492208c6ba86e50dba3722427c671054a12ac00384ef001a17842e783b504ba091c12c946f1852307448f93e5109e1994a658d4529fa30342928c050abe14245e9484f98520ed461e855d1b6a3044245d20d0ec1001e152800d0092122ca65847128d60ce44278863000e330c1238259197632fc9f293cf19a21b9466a4863801a0a94024848b299611c4a358339109e36ec991824704b235e46ce93cf0dca378a003c00d054a012424594cb0cca11c4a358339109e53f441e855f107e49b400388630e92374a431c4ab0ede1db42eb876b0bba16646e78583262e26445f89139251a1b346e44007801a0a94024848b29961994238946b0672213c338883d107e49b49c4855f042617842e782590346001c654860910c636cc9f282970a4a14f2431c247237e1d246ca484f9bb6333c6e1855f1c36001e0d18583000e1e82245c2a5091634b22dec07103521c92245c5dd0b9e15c4024800d0ce243fc2458de7109e4e246849437091616f2427c00d109a47b46448cd9188a16f66e5824704b236346d793e5279e38843728e24891738d424585bd109e1d440068671271221348f685dd0b9e15c462288d0909f003433885dd0956175c0b2859b0eda100c3b5840907521d1c344884f048e090c6e494f91b31213e6ba8d790aba36d22dec48b1c6a16f433dcd17048e34822dec76f0ed616f467682431bde1b948e78d048b7b0124a1b448b9c6a43fc2ee85cf0ae2003424585bd0aba15846f58cf7198e24c40d694ba8b7b38d42458049054a1d8442785bd286e33da2dec583001a16f4432886323da49b493c8001262d16f6006867b0b79213ea1b8d0c8b7b012400693f30b7919ee3b5805900de01c463f8d0d19da334c2c18cf10b721d7430484670f29122e87f8671001a16149c4884d109e47b4911882b0cf6157424585b90a02490233dcdeb1af21bd41c0867a9c6b19c42ee85cf0ae200340398e3524ee4e24427882b289a15742b08deb198e1bd433d837106f64f7c6dd862110815136024800d27e650e293bc5dd0b9e15c487f8e3500e601240069277286e343467b855d00164fce0c880aa8017160c00587a0a4ef17742e785711c6a0a943b04e358bba12ac2eb920d0b364e9c00691bf24ee4c8c2ae8e34a64736ec6ef82592e3549de33886e50dd649dc2ae8de3279e367293bcdb51a4146fe90693a719e609646f78cf10dca4f3c6824e358b0a2fba6f7ccf127ca34026dac19d2871254e1b8857d12a5323e12e8b0e99171a441228d80988b01241ad81af144f589c0af49fd8756091493449319af222ec6dd4927a322222484748bb80da22ea36ec76f0ed60b4c36e491f986a4f9461048d19c6a37bcb088ce09083014ca4f48239b8a097461a446b84923632152c9fd144e0a942eb84ab0bba1c7c2cc865b0ede1db42e781ef0d3a18f4420802700320fa4a26846b1b3a160c4c8855f0aba32fca658dae88d7175c25585dd0e3e16642c18933062a236a152ca2713fa0a9432d800d0ede1db41fd84030b9e07bc34e863d1082009c00c83e9289a208c6ce8deb0e9e1d4c23589271b75208e19c808507f6100c01b88230e9e1d2c3a9846b123e483449888d1124e09046ba49319b5e513c498491f923e249c6d78cf1034a193c2ae8618924f095c468491f9b9633cc327855d03361862468c8d1062e249a411c33900c236cc48f884706e20f4c6e78257034a0f2c41180a0923f36cc20684031b220904468957f06060b9448f4bd9801a378c70f8e29006e192c1d2884d23da49e46448bb19c4a532c66a4a2785de27f432d86970ede1db40f7869d0c7a289c3668afb8de2563c44b4a278ed626aa4fec2a515f627f432d936f010a003420684030ed64ee41728b5b144e280418a944f0eb636da513c0850ed61b3c51383150126513c6b88a7507b22ec25adcb110d9e2b7257dc65b26de34d24fec8a10a75229615b8adc857334d42968c82854b0ae415293e5020e1dbc3b58c29180a2294719803d0cb600343b7840d0eda100c0f78c390cee14b4604869d1b6a1d0c1b88c450e9e1d546208c3d0b065082452cc210cb60034206840326de4ee461c8c1d05ca0adc56e823f11490a9615c82a518690ae602484ed07d2500c05980af00b201c40c885d70956196c9b7800d081a100c2ee81fd27720bb41ef853b0a7e168c450860905724f546d942a59852192c15295f9187a30a432d84ab001a1dbc3b685d70b9e17740f7871f0ae216642ae858317b2264434e863c914b30943ad8c44854b30a400694cb181a1d643a58c251882160c9e1400d854a003469484cf182922862f085cf27ca1e8c292458d899a30b2152c00d00920a941f4881b0b1a46a46f9458d801a0a9440d804907d216342648d2c8b1b46a46ed42a5898a02cc20182a500de01c40398021001a1dbc206876d081207bc2c68c991afa33ec4528df30cb6228431e82e31b421a0c15a83b31c0a0e0407989fc914b0a94038800d19f601cc6be806f1932100c20488a5076a091c1bb83a901e6276a2c6c4cd0b19229600684c50b9e17748d49323296e)))) (q (q (ReplayFast.packedGroup 6 0x214c2ab87b7298a324405085191aea208c94694f08d130184035800710360d74898800d0d121a446e48d7504921ba497a8d9888d7001c40d806b0e36435a035c007103601ac33388410b9e17742ba90d707ba1dac3ca8d4280d7001c898866b10360ce462c800d081a0fec03594b7298a13a4273851b0a320ab42358dc3186231a40d280310e1e36041228cc523321ecc159921327420c8a235c00718b201aca62851b081a0fec28c82ad05de52dc27384e9226211ac352891e8e1f1a443b046a58ec21a24496446b801a001c898806b21ae52dc27394c50a321a9412e866b10360ce43b581a50eca1e5422883cd104a484c1d8888d192e4f9c985846a8d4b3714352876080d7001c898866b10360ce4006855700d613a427384db0f7e30946e18dcb1b7e190c030870f1b9e1a446ba8249110222249368c5f271233ca3dfc00700d6136c27384e907f6206c20483690286053c2ab91310cd600343df86890d2221cc4728c3d185a30e460e86431b6a091c2968c112b923022472c25d034a292a439c00722621a4434483fb103610241b4866b001a30c46f98e111b0236d467f87390e6e32723dfc00700d6139c43946499882160c616406b800e206c1fd840906d2053c898800d00d602cc32488e50f7e4944059800d191e001c898868918b201ac20683fb0cce227cae382ac925b1b9461c47bf87f610241b4814f016623946e292510d4b1a24a784649800e206c1fd840906d2053c62c806b081a199c44f82ad0166155c898866b06720034b3186810d061a1c3df8c251b7e37146e48dcf1aea11dc35283a503d221346e586490dea187a3dfc40908061a0c34383ab0ed624c43df892d15f229145ad83bf06322bfa498c5d70bba166460e8c41185a0de42c18bac925b1a1c34188d1048a01846c881a50f4123961fd840906d2053c6e18c31034a2914645925091b3137c9e248bb87a6494245ccdfb0b0638a2450cda10b0636ca387c6f5262e4aa438741db88e2076a439d25110351efe34086830d0e38a46e48d89034a22e20edc84126e500f63728dfa800f001c3df803d03b622ec6f941db8cb6598c61684ed26de076c6fd403d8f7e001c4398df3007a1d6c704403d800e239434e80071b7e196c01e876f0eda1dac0f7863d11b222846d086e70db637ea450c65b000e375c4508d45125a142463248d983de1db43b7865b0c7a001c6eb8257048a36846be88a1267e351464c8c650a12042446c48e5801a3ea4468cdbf0806102434186871c0a27f46be4873acc61efc696484380e229e23dfc7bf000e34a23dfc7bf295a34d23dfc6e500790e661598a6e83b70124364800d081a100c85792e71afa326417682bf01e6280201ec0070732375c6fb810727ca31946d0803d11a237cc8858873185a44dc139810718ca00f44688df30c8a4f946d0800d03b61404491884323da1efc445934119321f446be824329bd21ce0838c65007a23446f993e51b4200343b7876b021e1ba46fd81db275614046be8923250a21ca468d3e51b42041c6328661001a1dbc3b6876b03de2344616810f126235f4343863d29b623943668dfa9263043c3b7876b0482017c43987af23224c1c7198dfa91a33684006840d08061dac2768ccd26de35f46fd82e516b608fc704875b1b7d0e66006876f0eda07bc23f96630732376c70681070cc24f9463492830c7a369401e8d810cd61a2c70882b70cca22ee4318c308ccb0904087805f290a21ca1ccc76f0ed61fd433293e51bbe387c3368863186a00dc1cc88ba8d97222436587989177377c006851f1c42532c8e98cd08a3f4fb493c4399a7ca218c61a8037001a1dbc3b681ef104609246c2869326ae021c28f83710732340471090530b0e5082431c4e32d5119960f7866510c64a0c330920f09c62342431cd1d109f090c68b4665a24e00340f78665109e448c33092832235213e322800d297e36b2332c00d111647b43328da9020e316c01e89230a02076a332c88b23da00343748e1f020e31c401e883d24f22ec22dec76f0d02595a235ce21020e31d2152c03d2981076e3b796ac800f00343b6800708d619c40ed8665299653f438e835d1a4a19148e98cc3054a33743a48ce0854b12ac3b7876d0bae1dac2ee871f0b0622ec2cc8933163a32ec94686cd19a9076e2358671000e0a94255800d21fe213c6f3869b111249b49c48cf703b6158466385bd09de2c3a0edcde70bba173c2b8800d07f6102458584ef009216f4663943703b636ea427c46b000e2b84338800d109e15742af8c3d19b216f492f8d09133e2222427c5dd0b9e15c40038b1688d70a9469641db86d20d145774007854a12ac006876d000e13bc2358ddb186201844278665299653f4667871d03b606842af835d036e1e846e18e17048a48346c0484f854a11ac6ed8007186200dc0068e130aba31cc41f8845109249b491187b7074a224c70b8cff241a360466291671b8511ae003846b1852092412d8d791b3a1b749f28de30dca377a235c84f054a001c3b6886308d61994a65835d29fa1c72235c2a5000e12ac277884f10c600343b685cf0bba15c423586b10cc24f944208931187a247c2ae824312fa3074b0c86e9187124c63b5825b197e076c0d083e11952186c6db446b8bba173c2b882a5000e12ac277800d08d624c461e825b1b5d234661a825b1b51) (q (ReplayFast.packedGroup 6 0x3bc2bc401991c21ddc00c8481134a0554446844506320994b8b8d88911b12044d2877702aa2234483895d119b17b4624488d8eee12044d281550902269421e80f103c645e443c860b270217b448b477780321204b614021888600821e7c3cf2499189e21f87768c0f402c82c82bf1e8915e659294768573059c4be402b8256072200cc0190af1009e20f93da80430f3ca474019919a11146c18481004e22344d28155057233842ff8425037a189c0158021003211740af83dd08da084c055893725be1d543a78ccd0c0d23362408027111a26940aa88cd134a16cc4cb48fd91fa41ec84382571d1523f647e8ebf049a439a47ed73f04963ac2477c4411801223647785fd111a008401380190156120423f847d09de14fa477c021004e006405585fd084a120423f847d1b2e14fc27787592c3d23b66348ffa919b23b447e88cd231623ba303c47f005600840c2859f0c0d18e697d86390496093c11b90c08c73340411c9524804f009c2bcc4810af22692013c0190c4e084c31c847d18ba009c38e8937132e25344b281f91fda15747fb40278032009c6674d97ab9602d22bcc5791229365621f92b68af317b48f485789b1326ac500d219231d1e1622387848c5f1094a0f42b988fe18bc50082b91a51360e240853c9ad3001c6a9855d1acd25c620689709a3f093411b824f1d393416832907304823a0a680d0ab047a439267bc481134933261ea91c0991f365cb864c8b8842322a623d07f2146090c8384bb18866116257fc00f1ad234624b8c007055118d635a8cc88c5f18d431789710db5263618c8afe930710942344971890205544d2495b886610648d14933ae1a45ec4a348db82d23eea46ac1731f7505560aa88d50f1e25e246ac155095e2ec446688d5088e0bac2d688da82ab238418b893102aa2452498c5ed083241d20aac6090ed606f46b0841512ca05544ad8996895f24c44ce85a5126624c44ce8c8f122a17b44c181910c1211f42418997197e2594470853d23fa04acafe87dd22f22164695897124b21b24079853503be12bca1c4983991e24cc49884830f1e24544ce8979130624dc18985a50a4e265c4b283c308b620d441c87c710be4574623812b2c122632647cced191e06f43b58609132e256c4bc4ced888e1e3cae0457991c257d44a6415582aa15e2670c1bd0bfe469a66ad22d09e6553a669c43d2d9d333ea1480e72b593336317862700420064195924d06ce331e0039444997f1c6c68f4c8f8292323a64fc1f9060a41ca64ec2fd20c515e623e84830bfa15e2647c47d0906360a645c3cf283131c62108c7098170cac2258c0a98ff132c73a4c75a0fa41bc1208e8e8fbf1f7c0e44c7186560f3c1b4495b934a238449b85e9062e5a1c305907501e2220c20a841712b620ec4b2894d2342301c4b84c699cfa08ec8064c5faab621643ee4c17a8263c5a5b5c44b16d5156eac6871f0b3e05948ad45278c1211fc4bc8c17132e16cc2d288fb133a0f7c4989713126e25c41de8527122a051c2ad87951f2d156e23f85b311f616944ce971312e224dc1de847d0abe4082293c5a5133a24c44d584350ece11fc2d988fb2e2625c449b83bd0bd211f420c963d106620d48b987c7110a45742ad855f0f9a149c8874c1788fe11f4241871b281e305c2bb85c9122a04ac0a7915d11f61f742d69173133a24c42cc9635135531162ec86108b1713cc2c547bda3a21ef46094c09863247825ecc6010b31120649989830a6e23845ec876b0902183c5d844818042009c07980ff190212025f8c71d0ec92f76220957c97b3263447096d913552f4e07995429763280439f4bad8c02166a58ec3db25392bfe222927c92672c742668aff08fa24cc8184b1d88fa2bfc23f902e95ff131c269847f126640ea53cc64d219d292613f82ba940300847a749fd899e136426a9128933f18142f2495180862542498c6051261264628e829f01cd25f621c950e911b1d54b0f44818c6a18bc44686db08fe00840138481208a416c29680ff1e8d120624084830c1a183c2f24933898a18bc31386a083db1bd42a041eb83d607b43dc493188fe120c64f492d819654b248fc42108dd239621a8456911b1dac30191a690e7531cb8848218c9a2082411c3912749150632880430a82422a3dfc07326ed1e868c8926d27c24e3a387c061006a4a1a344c64b054915ae2b58fb10b0e410a2b5c5850b063ee229cc5391ee615747bc45398ac2157c81a446b87b206d2068c4eb0cb24dba035c5190cba12842b5856526fe183429c400d80861242003c0070e1e01ac26d800c80d7001c40d806b0a321c6ca62400d81a21a24006846b000e206c035835d299644c462c866708fa1dbc206876d07f6175c2ee871b298a146c15692950f4209741238c1d251a571a3d0cb17163616a42d281bb14911c3e03580070d4b1a9440d40d1800e206c2e785dd09d203440594689800e1a24a5b84e71a591a26003881b0e3601aa006c007103601ac1ae94cb22620034661870f184a1a240d08dc32cc61a0c34384e711a2373c89c94b70aae1e82387c007103601ac1ae91310cd6015c00684e901665aa405794b7032236fc0388557287233ca344c007103601ac1ae86891b7e136c352c71b296d1a2603594cb000e206c1ae8cc3184a00cc0d0866708fa00343b7876d00c21a246e783a50f42) (ReplayFast.packedGroup 6 0x2e5a427cc41000e30646128403081230741d58723847227d232acd2d1a86019c0038d1306fa00d432a865906fe4dbc3508687109e1c8c128823b1ae9213e2678d288e4710242018687075617742eb85990ed62c444688b0d15f21c8445c8dcf1b2225740d296788cab19541288d208cab1d54003840907f60d9c4a68d3906862bca2decd2d0b7a350c033884f0eaa001c20683fb0b9e177439186590caa15c415488a11b5e24ac6108d9d0aba13545c548a1800e2284452894d12ca354c26a8b0e929b2534587496592ca09fc6ef8e2109aa540a4b2cacd15920d0c26a8de6914b22840038c2518322dc4b178c3c9143001c4b28c2504963062391c7230c621a82391c0190eda1dbc9b7874f109e1d542eb85dd2bde18f42cc8687114a2da4b0e872312562284a278af08e472da420684030d0e0b942ee85d70b321dac59294a90e46259456b8ac715a21b3c45c4965800e093412b8d4e914b10349b7884f0eaa001c3b783fb26f2229459686bc914b103420182e5000e0fec1548a15125626ac4528964942b2bac5978309133925366dd84d51849213e00383fb0812213a2decd2d00ce350c00383fb081216f4427c75506cd16f66a180671a5a16f403887550b9e177442786590096129c4598574909f01c43aa894d0bba173c2b88d251a7215745c584c7245234a22decd430eaa019c4a6840307f611a42eb85cf0bba1d3c2ce8a150ae2213c2de8b81170a169c5c145bd87e22d0c2de484f8bba175c2ce840908060eb46cc8cf1109e36ca2dec007081a0fec2de830d16460aa45994b438bba1d542e78571000e10341fd88a10b7a2c8c154830d165e169c5984b238ede59222dec0070ede10341fd85bd16461954596c51d1a6d2c8e003840d0bc20fec20185cf05521494180961513f60c2c5914a1587e252a45b489010e462ccc59689ed062e22824a6c755068a011c3a7894d0eaa100c20483ad0da6100c49583fb08d2001c50a8add1a2528562ee85d70b3a102420183ad19e635d46e783810b0e2e9418b8a1495bb0d0c69c492b800e36646a583431b5d213e1bd858716f50d16003884f1a9e359c1a28cb6909f49ec1a1834719851c8e0038b431a96316c1418da88da71a1c9ef46cb800e35ac1a08cdc8b1b1b345cc406780ce2d921d2c061099e4f52033c58d09b2350c3ab8ccf0ea2019c365858d109e333444783b10da652b41d246d385de001c20684030ed60b9456e8b5b1a2e358c181861f80be2d1a2c6c6cb0b1a52b494b458d8d96187c2c691a91202133491f461f8d96019c6a19115109e175c2ee87570ea2333c2cc8ccd11124644936861f1b2238146309671263e4e2465582b306e24dac686461f8bba175c2cc884f0c3e17742eb8599000e333444588892462464427a8d571afa1b0463092ff18ca326467d804500de516a30fcc01185a13d62c18b0c80cf1b2c6a180070ea224ac600920f187230646208c2d03ce191c33784770b1a1d5c9688c3d1116222437a858324da22ac30f87270e4612c421d80670da613d4aa14c39a41e13643658d43125630043a883a5800e344c69f8d290c8e0e94984933c9803001c127825b183124ae3a880070f7e24ac6898d3f19663494127866f23a5288611486da8d971b2c68e492b80e65102365cd431b0633dc23387510d9608f449584d9144202cc0d681af1a7e33949fd8cb294431dbc26684d3185a30a4a568c390dca30d432f8a20925708f4339869b111622249189191125634fc60a92ff016606b4672492b847a00d453781050566491a365cd4308ce1dac3ca86090ea21d5c6c181e719ee300468b8d3f1a721b7437a8d350d96095460a80730f7e02cc65981912882541c69246cb8cde4cf449586cb162130062eb85dd099a134c26c8d0118aa30046164c5580e602cc0d6944118aa46a2680cd7d1af2340460e4d83800e344a680c075009602ba67bc757199d3386003824904aa351a5b2cb651a59333e00386470c86359a666d4df0d3619bc6c8489d80e622741689398980347ac6004c698b9e17749e64c558bae17749d38c018b3a314a5b8c007183209fc61a4b43800e2dc45a18d5e96e309fc13e8c6c96d3001c20683fb054e0d644b84b658eb6350a5a1c28118a92c9661c86e7186922964d58b2504fe26944528d84964b17742e78571000e351c6b482b716c926ae2ee85cf0ae22b345a18d69134b08dc1268c1c933b001c6b88d4b047630824cbc6d10d9a2dc24bcc6d116d125960038d6304fe387a4aec76b0daa2c424a6c071116524de20184090e3e0eac9344933878a24ca0e3c12f038d245e18b9226922b006422482650656468494d81c107f2558401696912cb1241e20283f706c912be02b8c5928c2510a1bec68306fa1a82144c1f90511120600a92f088fb5be423e8e750482401223ec25b048639aa00cc481134a0064257847c91f756d48ba922c8a4f0f44a33447f8622116a23ec481134a11fc43c847d090717b4305447d8902269429396f3003211f424195e31229149e23f88790902182c4d2447f920e5afc4d54457882a56120aac60b2d2e21e200cccf702aa0064293415591f60554483847f0b5a25944d5899d082a0f1421a84570ab7156c4194907803225e2472c41511c9156e8bc91730ab523961e2845691c30f4c9a2488d8c061e0a3dac41911c91dde12887b48af3))) (q (ReplayFast.packedGroup 6 0x2da23a0c5e902a91cf63a0873d0c791f7e3018791088e1e1a3dac4190fbe1ed25c2c5751b9a15c25c1c0f32ca52e060b28b7ba2f2456a591c0071a3a25c46898b23049e34b25b8d54f24592da62fc95ae96cb0e5c6bf4b5b806a08ec02f9193271d0a8e14982a3082122aea4a86f50fe222ac393437b86f60ddc85c4b479faa0de47e24b438152029c0164b3384824c1a598c64500be0924a719382965f01e4a7a4b2d817a013400c4b2589aa52c2588c62b07a60cac3168621126d2c3e39a8c3690ff016c43f4b0380f612f257cc73524b52bc607984f315b12bbe300930e95d74bf4a954ae18d1a0b4c411822e803300648c34add80322c0a568c01921612b2600c8da2954300648fb4a158032545a4fac0192b99279600c8d6e93570064b26426d803209b24b2c0191c45152e00c854a92bb0064b0c494d8032303a49bc01919f124ae00c8cea9167006490048a58032480a44ec019254121d600c928c8c7b006431e402d803200b2427c67300be191c1288035109e4e3c43a80a1077651a4a6f48758c8e4c42427c6730c8e09449ce463fa43a18ac27f44f580ea4bb2068c053288d019e93895e10921018e02584a2807b19bc3368e28801b006401e800d00c607c4068869700ce1dbc3b6863f0ec21a44b9b863d0d96197c42784f51b921b946e2484f8ed6472231fc01903e21dbc3b6866325064a3431f86cb800e36fc1298d568c7f001c27a8d4f1b92093c12a8d99184a22742968c9289eb001c129825904ba358c6a58c19113a14b4643403d80c6483c01e406b9a120d0c679405d806a0174050403d8032003401e806303e2034403380070ede17843b685d70b9e177403593b50ce20a9427a86cb0d2218f443a863f068a4b44444926d2712362c2588ce9183201641d391468d9717742f080070bae173c9da82a50b322c3227ac06300d617742f080070bae173c9da82a500ce0344006803d0d2e0fec20484f50e3e16645c697190ec113d6031806b000e019c006803d03e21dbc1fd84091ad61a4443a836715d50a96003857d0b0616146b5963f19d101ae033800d007a001c1fd840900d64f1c1b28aeb0032019c031803d0eda1dbc0f8800d00d6198c31e93c70bba175c3488599054a13d46df834119950a963658dce80d7019c068864700c6003401e806b0b7a0d1433892d100aa2224447926d07624e246908343197a342461e807d116501ae003840907f6019c1b3803d171d003601e806301a2019c6a1806b1b063494690864704a605c415288a515c237fc42780430c8e1db48f69231001a31ec15d82050aae0ce438e865d0d6a37da452c5d70bba30b461e87490b3231042c18bde854b0a94694484f91164cf43a48e04854b094ca2881710c8e19c465792d10672222c44491ed24da00349c48557109e4e8c152484f8dba3392152c76d19b2312c38e82a50cba334236ec11f0352011c4f2406ba41e018a01ec06301a201ac068806309b213349078c2d120237dc01e86dd0dd63682035d20f2351018e06880671a86001c206840f07f6102433d8063114a24ac49b884f09b2306461e84d31852198c9e3806b113e0d946068c35180a0abc1a08283159124de26c8c249257136460e484f800e10241fd870706ce19ec20184d918320d0c266884f185a4dd41d48c1106ee2b9a468c04d29552296068806700c63484003867b182a345c68981a5151224dc3238d291a7e4dd44954723876e58f2031c0d100ce350c3b587231b06191c45280630d6e1d244a68d911aea32ec33792610346474c3fb9231289635e4911888b08a2012c331869b0f2a129c26686090aae35f446885ba929b348403186b71b06229465986730c8e49840d1834123a61fdc918921311160f2ca6f8379099a1d247028deb120252b4ad340639a2e360c4528d2119ca191c2eb85dd06ee01a4290895500c61ffc266923124c21d242ce8d25278e4f1466548d18afa544a391c0d100ce001c2f085d70b9e177466787231a9e351c12388d1068a1adc674837700d225540318d53099a4ed4a5689011ac61b946af48d1800e353c6a3824711a233a40ce837725ed23460038d6708120fec1b386970bc2175c2e785dd0d6e15d465b8561171613343b0937527691c8e03380d10d2e1c8c35b83450ec24dd406880670e46001c20483fb06ce2e3c003840907f60d9c20685cf0bba46a4266804b1bfe26f448081a91bee15d46348ccb0a36158463282af25911c8e03380d111a21c8a495cd1720d63392468c0750d2e4ec43b0472380ce1c8c06848a584a608f46ba4723a4ea34a46908d17103e3392068c0671a8634b43aa80d10cab360c56e8d208b7b37fc1a18dbe81a3019c69685bd1a8619543aa874f114a1c8c468804b01a2001c20683fb080652a497382af2cbd234602587a48e4734b46a186550e9e019c3aa88a50e4617742e78571000e10241fd8367172d1c8e20484030756001c1fd83671ad223442ae8dcb1b1a1c8c71848d18812100c1d58dbb1af21c8c6f548b984722bba452c00708120fec1b3840d0bc2175c20185cf0bba1a1c9d193df2c861a8415783ad0cb21adc2b88525068a487c4508ddf18da22942ae8e20914b2cc455080cf172522865ca86b5166919566968d4300ce001c1fd85cf0812177432a8c2518320df43aa8367187a0d0c42786870d4219642b88c290aba) (q (ReplayFast.packedGroup 6 0xebc1d5816507e607841b287e7025658ca490cc870c6207c400f80290c7607d4490874707a61f541f98187075124866438029003e24840c5896d1332269c47b8721292524860f883d319320eba48ec7450b3924661df8d9a921b484422d4909847a307247fcc371e0609fe51d8ef704fe3bea1bdd24312d90b0e161893b061a253a161c2f70602250a073c2c307ba02d41bd80e707e60b0c0fa81ef07ba0d9c22281f10eaa18e460782f712390dee073844305860fcc0fa81ef07ba0d9c48488ff03e20dec3a480b492130f740f8801f005207bc0c295570eaa18e449a437b92120dec5a38fcc86f70e041bd90aa921343a41bd8fd491ff039c221896c91d71b5407d95a28587039c2228443088e252c4d3896112da0b0c4ab40e781ce0fec23788ff01ce18dc314875b0d7e23aa47fc0e707f611a2475c1f103de34c49358d131a3a119613f891881cf07c40f78cd11242311c07388eb0842109423289090eb249ac47f490983e207bc47f926b003e005c0588c7503de13ac67588f712c215dc484890c88cb311c47584652aad23ae0738cd103e607d420881ef1a2209fc68c40e7988e07cc00f802903ea039c1ed916f084223ac4a08411030a2522073cc4703e607d4073841115fe11ba63ac017005206bc0ac40e788ca109400b80292aae05640738f7c981f07c40f78c0e988f248449a81ef03e218e431886290e1524866688ccd19ba248405a493f9e1a38ec11d8f0892431094210893f2aae248447f8918924307c40f78c750eb2418c68f8c4691ff00a400b815903de23fc49088e9025a33aa49fc93f2aae039c0f78cf0927f1c1c00b802903de555c0ac8cf725ba24fa67bc1ef1f0a09fc7c74cf1a03e09fc7fd4ceb9ede09fc7b54cdd88de33360f981f5199a10442348aff8eb62bfa666c46503e207bc60b893498eb31d466690b704763aca623c1f103de311a668ccd1126933666828ea9047642aa668c6370c52336466886370c5207c411b86bf200d33660f786370c521afc7f94cd18d7e405a666c24d046e3a8a661c3d7030932ee31b862903e607bcb108caf8d7a0aba486c12d121932ae1e291b49933007c014818698ab14442f247878c6e18c43c38c550f05321e49a88dd190e1e4c3c6897506222584b4489a6992745dc4d34ae3a0f22b8c802823b1fe1321e318862903e207bc7fd900d047a08ec826870b1cf931b62c1904498d318dc314916508561af4a384c658bea565262fc5f50a9259bc8c24933882a24ca1c3c721070d0d2e383834a98ab113436f4909825e04c44844c4f862e20da1c1c3c70705312e189916a8b1717bc2c54c2b82fe4d5249cc4f3294524963f688c92ad1240e20e94dc91cf137c2cc48278c0a5a9a3eac017005207d40f7836706ca1c6c0ad44638c8e537c111888b000250c219ec43325962ec218dc34124c2068c92440e7927e23ac096890281c7118c18d80e312320dc41eb894306220cf2071c919002e00943ea80e301ce348461e88e70649039e00b802501c6039c2ff891903e2007c0f79413104e22544a19429078624fa18dc31b1269239e0de88e6904f06f40f8801703ea07bc221842508da4f5c1d583a92376210c6898d17001a3054262884f0e9e34b218dc31b08c607c400b81f503de009418387d501c6039c0de85ff05e60c94221842527ae0ea48dd884328263482179c2f318791f560f881ef1dee3be411c8efc8637118c1b8831b18a2313c413830718aa1f52413c46306360f5c492830b064a3bea18dc017004a038c1eb831b039e209c492830b07b2005c00f80ab12720c94736493991d206841928f6e904f0f5c1b88307067b0c943ea431b802e009407183d701ce17fc0de86310c5207c400f863b03ea07bc1b8845d067a0c1c3ea831b089209b46898d17047630540d78894867b0f5c0de833d0c6218a431d81f5124a2474185844904da0c9468e433d87ae005c012846305660bd462580e3037a09841da81f303ea0dc418d87d51a3a346c4928417086230ac4199179104e0cf4208844b1b5624e219ec1ef1fd2073c2148f6f067a2482625cc51189e3bec625831a91e7042473e446381e6118c479801f03de009407f8c5b9e620a0c79f4c41a2fa116a231c463123130e60ce8e56986f28ec7f9827d202d28ee14182811fd123ce31b86290d7d118e61c846291cf110c21291ba88c70dc451d830708c61f5461e4463947630dc23183d50649118e0668017003e02ac192844308c6239c0498c15182646ea473c0c711ce479c4794a3b802e007c6208c37147602ac4758093182a304c62ac3251897110c23191ba94770bbc1e883d5127e250c2198415147531061b88c3d062a1f560f88ffd03de3fa40f8926b002e007c11d8e6d286e02bc055942f28563eac26281af2026404403485851ede194c3ea4c3d83e207bc7f58fff046e403a61cc017003e07bc0f89413015e30e400b801f03de07c4a0980af0472094c276900485e707c40f782f31ff930e67f3824709da3fc261bc1f1002e007c0f794f71e2e13b405748e791ce0324475438786520e1a616d09313ed309629e853f09ce149208cc31502313046174895d05c5303e31c891881cb006c00880e4980b592c0f04c0186560f441b44ba598be2d025ccc4ad0a692e4e08f845c8a1713cc3e288550f5204442858531010a1214b344b8b8f1a) (ReplayFast.packedGroup 6 0x414c1398cc0820319fc036919104421da415981031e8902ee036904b0c8e1e840808e7b125202ea080d04b0f421ba411b8d3d02021b043f887f90dd64644936923520a6318430e8901206e2cac4b485070a06556c2a288288f4313348254101a096133405dcf050c8e19fc03682371a7a340473d80351a0a464443b8a6f1e8a0acc05e810100ee3ee43d080bb0141341601a86470f5e1fc404f830f24cd3406323823727e24644a398c611e89254e36e94511ef51b7633f806d0dba1ffc426938f12a6187267dc23719f3167c2b58b0c9667187c9458b3299ef097473d4cf1a056094c7fc967720a633ae9e78ce98dca41625b2c4c5206e138c8218ce320164f3c82c8b652056094c7fc967727d52d969e790590ce233a40238f7b107a20fc93693890a5a3ee47a282d116c933a6a199437032206bc7dc94390abe3dea671c671047a091c7fc902b009259dc238943720a641747dc855d271250e4426819723da3dec344835b1e0a0a5ca1a4cdd8ce2423c8e988891ef649b442193891f71336e03b807b0ad533460d0819b1ef62cb47dc4ccd83f6591265dc75f1d721d9265bc4d526f5062e00a8011031532be02494749933472443a4c87882e31d2623c605188d31d6186907498231064419883522f21f1c8ad819703910cce2248405066630420e7c1cf275926261e989888547001c15145f1800e53320e3c5f1038d16f62de8ad081a3001c0684c6985ee3f7a627c05f1ba9311e0bf969c988b001ca534c41800e51fa61fc007288d2cce02f8b3298570f646154843808e210a61ec4232c510f3e22183ce98170f4c6054c37835652ea611c4191681081e1a382068fab0ffc3ea4c1d800e5162587c78d161d306632d965092e30fec4b84c0f83e24a0a5a3c6b91ad92c5e271928895ff001c6a34ad1800e355a51dc0071aa527f60038cb693eb001c67449a1800e30624ccc0071ab5264e0038d6a886f001c6a540bb846e02ea1c4c437071124de2248936931311244fa496588522b4249dc007293524be0038d8e8a970f4c2a549298076336a474c00728f921c61ef95588fab10344b2477f81e631040d28c028efb031c36fc433189d153620b8d608a8305246f444658bda17a454896ff162e279c2a68b2108821194525814918ba37a42a08b0488cb11942d68b1a8a9b119458d89e70bd22c5cb7f85ed152215342d68a4a8a9b33b40a48b051bd210cc2a0cad5082e4d92232c465160a150459082eb888e1e3c175446588ca2c842a0d17713cd119621985e9162e15244f385c30c0a03cc6a887eb0f52562429844638a9a15ca163c4310b8614cc163886107ce35320f9c2db18b232fa073ce4910f1005e232905b03de0fcc0f9801708c2039c1538c6928e2147465d401788ca0fcc00b877d20b2112c0f8900908c624ec81444638eb61f5449a40178f2a005c0148974802f321c19c81ef1fea18a400b85f908ba575c63184630eb61d443ab87d520b2415c474892f0dea15042da9033125214dc2544463867207bc7fa81f1201207d4814836704721d543a4904920b20de423184c509a64f1c819446588ca1dfcb4944658dbe07bc1f986370c5207cc23282a710e251c2232c1f1201a07bc7fd901f046e18dc31486bf08ca415236fc6370c620b5c36f497f807649949334579865255ea15bc57928ee3d0415b8f3285e707c40f782f3201a3fec11b901e85e70bcc0f881ef0eb649aa179c1f103de30f4179824b047e3f9a4b0cd05046e093474b494f88665abc69546e386021b8cada49498f5a4a0207ed6ab03e607d407896a319023cd47a3841301fa10424a1cd1519020afc6994941860623da490c41d16811e263018788889f11241d940fd88c203f4225879481fb0bbc23086370c624a64490844f0efa25d400f802501fa07c446e89570c0e03c47998c4112770de44b6492188c211343ca48f7a50203c48d547d583e207bc8048ff5047a41223dac1ad0b391e1e1ec964e86f72b8c3ad8c16860b10cc60242c3934200a61bd82c30052244464387d507e6109c20c83050f0e1e34490478785d62482182c94b060a24d21bdc3b51222106464383d312da24d42179581058623dc419917906f50b0e0f88029190e0f7c61581ef05b6244464386010f0e106422887b507e6109c1618921a2d6269a3dac433083207d40f783650256269c4c9896d0be21ed461181c88f0f1e3439987868ef31e34175452b8ba23112014cc87133214ac48881f10ef2109c01489210fba45e46958b6b12d924864c485f3083218dc31481f303de072c0638cae805314ac3bc842708662664488841903e6007c01488dd062e248447b81872e1a05a48bc8ce31066421422983bf12d9248618b86030c62007c0fa81ef0f1a2c3c1ef896d06ce0d94a5a91f90f0e14dc3a593c713fa25fa3bcc52b12960c3430189110f1a2c3c4b6842f187e3b2c4c4452b924214ac47b83c912690b0e0f881f305de0b0cb4982e48a57248448881ef190e0b6c1da841903e207d44cc89a7132610d42f885451276250429583f326960ea2295c4350ece321c20c81f503de0d9409581c90fba45e48b987cd03c614ac3bc4941934e2664a12896c92432444490843303de321c16d83df083226644d389930be224ec6028165128205cc4b6494187be07c40fa92c520ee255a49dc1f103ea07bc38f872112da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40ac4748ff880bb159482186710162131401980551a7617c481588e91ff218647dc819b271249fc02e461998d600ca2f8c033034a2a247fc86671a8a1f3c7829053006257aa2b2c4db01610a1e5968f048447096c977901c816302c41da869700664f1c3b040b1806640ac05881011ff102c6815822320160a1c73d85f1016200cc2b28c6b1f7117c60c88a8907b24d5c8214223850e39ec01a80b100664f1c82e864300be088c0c884d925f2537a111c03b203a0a1c73d805f006a02c401993c720ba190c34b84d929be088c44583710eba48c423394070409159626c819b14890a1e01981af016502c601980b1205604047fc8255047a39ec3df900a8203199c42040b18066015412e8253048e39ec7fc900b195e199ca5b814f042901b65708236806701b480e810120963dec69d80b11cf613640199043050e40ac27a85651ff2015ca5c85f120ba402c321824911211596080904b00da4074019904309ea02c473d84d91ef6191c12a85651122402a2b2c101209602c473d82550066410c143902b1ef6068426c91eb0366136c52244f58ce619b4805905901024bba143c0332086040482580b11cf61364036901d1ef609741438ff9109e22a418d900b0cda0dc482c82d323e90a1e080904b016239ec12e8033208613647bd8d3b0be2402c3398c910762223c985890f20a500ce7bd80b11cf60684080904b09b200cc036901d0ce213d4815825d115245847fc8641050e414a27ac101209619c47bd80b11cf6068426c803300da407469d84f51ff2015ca5c905d0c8615848b0943b04923ee4805807d11d113d60d08a88816302c47fc852320860404825867109ea191c036901d1ef61594815861910a2223c34d823d20164f3c82c86e51202414a30cc101209619c402593891f7213a4a2e456584a622a2291c04b09be3702283d20f201513d6080904b099a410c4808b1719d2414a058c101209602c4266810a816302c4085c863208502c6080904b0ce2199c036901d1a8a3c140258f7b09d24b9c85780af1e8a402c03881e90fb23ee2036c50709d20404283806d1ff2199c02b94b7246e02c40ed9251042902c60368ff9296e155c27a90430202412c266810b1e8a141c037866700ae159482e86430ec2517410a80b11f720ce40c8861889eb13d4283c10b1e8a04042839043209619941ac45079cf60404825825b0a0e3dec01981012cca412a283c101209601b47fc86e920b2199c3208a4f20a50d6626d836e80db042c7a281010a0e0d648298e7b0076402c825806d208613440308cb50dd23c1482c80bd165d01b601d900b209601b434982e12651141e82589010d81042e085850709d239ea283c10b098a141c7fc81012096093c7bd803f00b621fc65a87690f623c1482992310cbe148c0828273014a01b23b4c10106b31bac825410b8a0e3fe4080904b0ed239ec02d86eb20a60d647828cb502161ba4268801120b2219c82147698096042c3b48f0484fb483c821410b849e191c08580b904fa25fc375850126a6414a3b4c3590d831bac82944f58202412c27a86658d1601b2283c1012096141c33284db2085199633386eb0a5a414c52790588a0f48dc375851920a50b5615a8f4484ff3d144b590430cb213ac13f410182023d1432c84e726de0dfc82c852d20850ad632c84e704ff4dbc11bc52d20b107fe042837f010607de3438c8c82033dec0fb801100ee01bc03d80791f7239ec821900b006604047fc81ff203a515c1f48cdb099e09fc93f861c83ff00cc12088d283ef34ec0fb8ff92476410c622900b00ae3dec0ff8e7b006606842678237203a515c1f4827f0f66488c273853f296e18249db427f9a76331481582d5125d08de0fb8ff903fe39ec69d8c45201609047bd81a10066017c469950b099e3ee42be80a10f5e464463b8e81263d07fe02b84eb25cd07de7bd81f720164cfc80e94a92906139c782904303fe39ec02592e683ff09f401f824d021e06840308cd7013641743d8923103fe1d6481542218fa241620fbc221017639ec01f94a91e0a0684267823b00be02844a287af20a6508c00987a4820302ec73d823b006a01dc03d8fb911a6410a05dc06f285501b63749058807700ec821806d1cf601d458b905924561ba4825406d817640dc26a8101209602ec81b8653006a017c01d904312523c140fb810d00d9040605d90370076410c37581010dd2414c15991e320b102ee02f803b208608dc05d904b04fe4c1c63090591e8a136ca74427f806a1ffc8c892311a0a1b0453c84c51e0a0d648294221a906410a05dc03b208602ec0fbd4831e8902ee01d904309ba1a1411b82ef03ee0434a548f0504fa4e7c15589d480db0ad411b806d14f20aec82982730a3a040405d904a8203017c11b84d714de464468240bba6c6416426a8b3280db1fe41d884d510fd00ee080803b099e39ea01dc1010076131c81b403b8176315c280867f00da08dc17781f7120252a48298f0504fe080c01d88010fe253bc7a24101817619fc036823705de07dc0808e7b09da141c81b89012952414c1558f0504fe080c4f987f123220c0c11045078176040473d84ed095608dc67d89532056140e0d680b2820302ec33f806d006a04047828929021e19943268b330566414ca069058820300d405d8237295240dc32981010fe220fc53c926718f6) (ReplayFast.packedGroup 6 0x581491590430cfe31dc30e8799057a151441786f6820f151c08e8bbc81a3402c82c860729190276020900b006640dc0278037198901763fc9235285a31ea027c03309aa40da020c033206e01747bd80d11cf6013c7fc8041203a4cfc7a2805b013a40ac26a8776813b013c7fc817101a239ec02e8f7b263a06643ac8fb9108a417408d87d3026d01060278ff90082034473d8033206e01747bd810d049a3d14a419043099601843bb87a702b640aa027c04101a239ec69d809d203a043c0868f051e8a013c03c8c3e813b01040688e7b267e1e8c7a281091e0901060b880d11cf600cc81b805d1ef601043438107267e3d1402d809d0f621ecc8f692312446066481581931ff23ea426284e12086157c449852d1f723d4c82c419384a205b204ec033013a40da083c17101a239ec019903700ba3dec02081071e8a016c0c988490f6e027626a809c832740740b880d11cf601740cc902b0376095c4d7410782e2034473d8033206e01747bd80412906410c2658061013a1ec48f68c6f020d05c60688e7b00ba3dec0cf819320564c747dc40d180ba3dec3438d3b183a4f7c7fc80d11e0a00cc81b84ed273e414c284828309da00cc81b80b30e160f6432b902b20ba0d042b1895081a301cc276965c8163019c815405d80ba1a1c019903703ee39ec06884e1208615ac030931d240a40ac0588cb7020d03460fb8e7b006640dc02e857d18a6410c2658687273e414c0f88d3b0ad64c7403e9205205603440b880b1034a3fe47a28945050d07de02e857d09da0fc435b856a833300cc81b875918e641720adc75920b9017602e80678eb6418202ec15b1e8a019c02e8e7b20561a1c0b88135240a08bc8218fb9033207dc1288fa91ff107de019903709962c343c38a4482e340ac058827d0d0e4e7c8298171203a0b4c11b4171806640dc265803710fe1ec49188a490a5a3fe4a73905882b7019c02e8e7b20561a1c01990371a7601e499f87d124aa034480e905901623fe4a41939f2086414c26580610cee292493784b080cf017473d902b1a7613140339043010204d406880b11ff200cc81b8171020f417405dc75520c1019e02e8e7b20561a1c255806724aa48147a28fb9033206e42cf80fb14a9019e02e8e7b00c213148158033206e34ec058806700f24cfc3e880d1203a41647fc86770ca612c4494884d1e0a47b491888d080cf019c7a240b19a7634fc12882571ff24074029945707d20b3c1aa919c80cf017473d84c5205606940308033206e00dc69e852d0a524164169901d021a095c5928cb70f621ebc82e91ed246249b4a658d8b1ff2184c41089692a121564033405d89da011c9e9403380ba412c0198e7b017609fa02ec0331cf613a4058403380ba412c0ad8fb90066410c03f923a806700cc02e904b020e3fe4a50902b1a7601540ad8fb91882402c122811f034a07bc26781f71e8a01dc5968f050062325ca8587af0afa464498f8371031d07de02e82b52095056e019805d2096041c7fc94a1205634ec0b2815b208622dc80580d100f207fa0adc03300ba412c0838ff9294202140b281b92056069432c805509ba48eca4e9479278e129c00e900b20ba155c1228617067231348b28158820f0174825810706fe410a083c05d2096041c11d81f72015041e02e904b099e018401a81072016056c7dc819b01421ec43d7923124da4e2433b905905aa4cfc170901d281a29e4829415b820e402c019805d20964c74815809f20ba139c9e341078066017482584cf006a0154469867f1f7252a43d28f0520a619341018283128a1fc45ad870f032246441b8810918ee3d1415994d8813f194401a8cbd06860944a67405d806602c4262809f201615948218671020e263c82e805d1ff209545448881034a066c444902b1f7249b403e8397266a491202ec033020e02c404f900b0aca410c33884c50cce017442094c500fa40ac2ab8db51f71041e05884c50066146c28c8f0520a6041c7fc8255128a06440cd82171f71041e28b851b0162125c24a809f20160214019805500ba210400e807d037223040ad409f8162131401986730492027c08387b10f5e48c493682df092a136c28d851920863c14829938904063ee461b8ff885bf041c1d8888f049202c42628033131e417432194de820f017c12480b1098a00cc0838ff90c8e00d430f80a10322136c821819b1f72047c10b898f20ba220444487fd232201dca4b8a6e842f047c02a84950a36145c46080ec820f027c0808032813f092405884c52056027c427901d1ff2085c08388a71e09085e33980b1098a00cc3d783b12322223c29093e71f72417408f898f042e4594715410780621314662409f81621314815825d0066041c782809f201619cc4278c4f1ff20ec4a6585f0813f02c426285652086018465a809f1ff1041e05884c5020e159416f4107a056402c4278ff9020e1b0216fd02b0dd2416412e87d10c31017602e901d013f096c2b2904300c219c40f880b1098a00cc69d8d3f0cce210481586e920b219047828031021e1bac04f90530762257444793e720ba263c10b86fd0df6144c151878105be1b82320d0430ce202c426286411f72146c6da85572989190612d8033165a18667a2810d208619c405884c500660694051851b0762263c2f8c88f27ce417202ec03300aa34ec02e825d04aa)) (q (ReplayFast.packedGroup 6 0x5cc42cd406798b2014c2bb405d88fa1d6c80f8e7d04824032027cbed16822b12020c5fd114a461201dd3572e0900deab895d10f0500ce1d1839d0821006600c904b006640dc269805d006e00cc00c84ef008100de01d901d0032412c27a8033206e013c00c904b0c8a4e7400c904b009e017473d80371e8a01ec033806d1e0a325c0d2819b20563ee48f5900b29da29ba036c03b203a017473d8019209631f495f83992015019e0199037009e00649a1904a806f0064825804f006640dc02e8e7b006e147c82e864500ce4cac2ab931100ba39ec0278019209600cc81b805b19623dec9c693831e0a06440d2819b009a40ac1588fb880cf013c00c904b006640dc32291d48077006482586e920b21b0400c803300ba0104277803b201640dc73d8037009e412c35391e305c23d1443f87b123da31cc491905d0a024e4201dc033206e013c00c904b0c8a537c02e8e7b006640dc00c904b00763fe40f7805f009e22244479191076231849c18c4f1e8a3344782405d8032412c0199037009e01042718cdd2085013e027905300ba019c73d405d80da402c00c904b1a7634fc12d825d04aa4074815805d1ff1019e0208019209600cc0338ff9049e2d9480e4067809e414c036900b00e6019c82c8019209634ec69f96770cc2012489b901d042a331c531829304b21a4c81590431276208c2968d7f05ba3d12036c0192096092411e82431cf63fe4b3b901c80cf0064825806d203a019c8058249047a39ecb3b8ff880cf01b480e8019209634ec69f806700ba4f3c7fc82551cf501b600c904b1a7634fc12d8243049e096473d900b1ff240ac0248a630465013e00c904b006640dc027901d04b6090c12782591cf6402c7fc902b00da3c1445786e704423d12036c47120ba01cc0208d3b1a7e0a84119905900da138c821406d8032412c3368033206e22540c881ad0aba50e47dc404f808200cc00c904b009e402c1248b651cf5013e00c904b009e3fe412a8ceb1cf5013e00c904b009e4bbc67440678032412c8158cf119ed013e00c904b1a7634fc00d801100f201cc0408f451cf6410c12e902b28f6013c147806c809f51ec1078213069e188431182cb045e09c44114041808239ec0278d3f1a760064825825b203a09748158249201609547fc805d20a61b94830905904460b4cab88011063a0e2c1c8947b08bd01763308299102e0844009801106ae0d3c9cb82cb0c5609c4411822c809f013c00c904b006640dc0208e7b006e222c8f6942d1245013e01990370032412c32292d10d36410c00c904b0ce6141a020c0410032412c02790430ce200cc81b8cf90d6e474c7bd40418082402c00c904b00ba3fe4129902b0f7e3dec02790430ce200cc81b883d107e49b49c485031f71017602090af2015013e283804180823fe40858033206e01047fc80192096013c121901d2cee414c02e8f050d1220fc9368049048e40aca2e8fb90ce64e2202ec0192096013c121901d006640dc5328ce32085013e0208ff9006640dc00c904b009e414cb3b901d00ba3d143228c6123222224a6f405d8082500c7fc404f80823fe40248019209600cc81b86eb203a218c05992e72086277c0578f45009e47b43448f05052e5814b789429041d013e3ff80f518ed010600c904b047a0104445804e808301048218033206e010c00c904b047a47b49188923020a1404139805d1112464403390530d8a086458b836f1e8a019406840678032412c11e8033206e010c918810523da1ad4491405d8032412c027c033206e1914a6f404180764074019903700860064825823d010a34f44ef80410c3a013c3ff8c7705660c7c02e808a809f010c32291ed2462248c4b4810509e617bc2a2848f0f92171a020c043047a21344299231100e0414a028c768033006473d80671ef601040d7809d016501060338f7b014a3fe402780191cf601048058033206e40ac11c80b109ca410c40f86dd1f7102c60528ff90082402c815823900ce3dec02780191cf61adca448fb880cf010480580a51ff2013c019903700ce40ac11c9450814b006473d935901623deca5080a51086167a058c0bb003239ec9ac9043009e00cc81b855f0082402c33f943b1f7202c4815807102564cc460c842720ba0da4327832d065653949e140b1803239ec02484ed28b9029681580412016006473d9359208619fc0278033206e532c82e855d1b6a319c7dc409d803213b473d404f803239ec0199037098a131c9b89042803302c4020900b006640dc01b804f003220141d88cc4803301048058033206e00dc00c80a51091006600c9043013a3ee403f922a813b0064821809d1ff20104805824500be00cc81b803706ee51b410e867905664164a0690530d123c143d19483203a09d47a240a58f6e331200cc0412016091498f837318ee0acc437809d1ff20064829940d0da2416200cc05f006640dc01b81e90c963b0c93880190f62331200ccfb903de00cc81b84751a7a12246448f7b020e014c3cd80b701ee00647a2409d8082402c122805f006640dc01b8d3d0ca6013c04e87b10f5e47b4918919124da31ec4b482bb040a52542f7833b067e0294a41904318ee4c7c30e826106ea1514279882c814b417432b8273006640dc63d850112d249b48c880412016194c0f484751a7a3d1406880a520a61a2413b86b31e0a) (q (ReplayFast.packedGroup 6 0x7e518861714620bec540801f01e614dc5878bdf17760254a824613917a46e4a99401f946219945e683170cca2f345408a3105f6007c3098bf9150228c458d83c91705184e2198be91eae2b043098b4f019a20da309c76b037a10cc0718bbb2342184c5cd401f96de007c47d8bf8803f03c433b8433003d19de5878bba8ccb2fa4518861705f628c40b186c92b7a2b04332866d862a2c6a332c0cb01e62e941f288368c971b24aed433d82ce0cf2320c76d24a50bce17987968c7b0bcc3cc463b85e61e6a31bc1892da518c6b0a86c92ab518a60cd8fba8c3f46ac8f9461981260c5475b46139c02239217dc2fb14622a045e68433062e1dfa17dcbf705f618642e38a310c3e10945408b4f1636184c3e0917924865a7c5dd461f8b8e17c230cca310c2f45dc5fc4613abee337c06391e717d1181e5608bf90bda2ffa2f8cac12be62d3a2e3c78f2a6d0bee17d8a308acb111c3c7959e8ac7158c5fc42fb95022dbc58d80f1087a024c17d8c028ac7506c5b7455983f20ee4846402180425c2c1e745478da23352294ce07248511e61ef92d288ef1e4ca9b420f882e4f2a07bc30101ed019e107952100cd0dd620c8c4a86d30c641ee929c869f1e4caa542f388ee266c1b4834f05e617b41ba4477869e0bcc2f687ad08f20d3c2d688f90afa0fac1b4847703c234ac0b2858712de0f6439a83af2726380a258c165104d11e6179834f0bda11e2250c663094111ee38d95b688b31c6c63844558e6e1cb409b439982f60372179c2f3069d0b56b6082d486e71c6c6f242f385e6244a164c459059220ca179c3990ece0dcc4ca85e905e6216c22a439986e60e6206ec0d701ba00b21ccc9a9132a17a42d2899b06eb14a425886c91c1625621b9c37313520dd41cc88f886eb16b44cd85470a9253543028963082a0f141ba447988f611e43e6918e8a5314a4305454b80a24aca2a3c99b05d625da294c87910b211dc23c852e8733317446f839912ed11d66fe887885930c94164434f869e268a1bdc17126990d5e3ca8114869f14a41b9837b06ae0d3c23a85a7130a2da448545298a5211d623a899a8a530dcc2948357069e169c2d4898511e25754587895f2c4a259a1abc54706ae0dcc4bd8c6512e5151e1b989951352180ca98446b825611aa258c43d096111d623a852986ae25da284c7932bd911d623a834f0a12140429487932072566c8eb84a3209a012c26c8e7c8a530d3c4c0451387024baa284c7930c020d3c23a90390c22566c28b84a123fe261c3318f7d0ac2417a283c6012609064e0c9802d093e15ca1cbc00d0bc90d5e1ab847708f20e6446b85f72b2a0e5c4714503897612f43108011094913d603f921c873310cc1cc43a3894612840089462873303cc1cc435788660d5c1d144dd809601d405643a393522e2c1d144b181f60e621d1c9130746237a247c3171ead12262fc842b22c6092c22e447185c20eca22fc32b07a2329a22ac47708f21b3429743a388ea11e461185f312590e6623b8479242e078a1cbd61b0d9a21721c8c4452b850d3e1c8899b06f60d3c23b84790a6e262c46f80f315e214c40b3886112de1fbc92791f313510e461a7847708f205a446f80f315b10e2e36692e886f71e341b44375928e20cc8bc8433180a490c0b2891d12dd0d3e1a788f886e711041abc47911be1b345e9434f869e11ec23b847911be03cc298885b10c21f2c3f783eb1aa10d3e1ab8995069e0da646f917713510d3e2fa86030a6e18444c5879111be25dc18b8433069e3d5c48943578bde14dc4c5434fabae481c9718d6111bd0d061c08b5a867f045c519433b8196250218ec50f258e492a179c47908f61f2a16fc239253d0b7628c96cc85ab105c22a42cf861a24c2163ceb7048a42ea161cee7224a091487042bd8d06006215dc26b01890ad6016815902be0354b0542b180a60fa2150c42b03ad0a4e13282ec85230ff48de42879d7608fc74d427f8b0640fa13ec97920b509de3c6888c84e34714ab442618d0607ec385424d868e0932127c6f5282909365ae8204808319743548136802f005c020424b802e2cb211bc017168508ce00b873c8447005c5884221802e245210cc01715b9085e00b95ee8423005c4b24203802e2a820ffc017142907de00b898883eb005c4f241f1802e26aa0f7c0170a95067e00b89368333005c4954193802e22ca0b8c0171149056e00b894c826f005c31e402d802e00b208ec0692641043e02b94b8802f24d400b82f2821b08fc1258e7e8217160c88141079ede0d1c80d40fdabd203f486c823b1db103f612a823d1d3d03de36880fb058e5a1a07ac37b11d9038e921917b22b103468448ec10476431205dc415129d02de826823d201902c611c90de8117447c864823d211900a672082831dc9007e8ac81672385005e177801f12ea005c48889310585005e00f808b0ed6005c22681bd237610ac1924017803e022c3b588dd05de005c4ab80fd12e9005e00f832112ae022c3b5897503ea00a48b181bd002e0a42045c9a722ee2372012c84306c9007e46e8c9311ba18dc31886290c76111c00f84230632255caf8808a803f237417786370c52007c01286bf1296038c4b6843901fe07bc41b80f318b5005e3688016814b11343c4409d8f26350a045c0f11902320c8dd4041942a010203ccf4711e63c1a036c549260a) (ReplayFast.packedGroup 6 0x186e22a87012619156e0038423051e534a1a9c1350d0e48149a842d7865204b4b5c40d98a92503a019c8b301b20b5caf3803310420d4cb7e8c49143d0d4e41080d905ae579c01996dd02aa2f4216bc033143a203c06cc61b01b222441978e0b03ea082c38c88770d3e38bc92040e781ce182a06cc0d90066287206cc0d911521824410889110ee03643ca96dd0c0a1dac424832f0206234c0b280f32dc503660198a1d00662084b7080658c1621e48bc928116c500ce019880111220cbc13288932482019443b847b01b21ae435d84550f5a1d8c1ef87d881b311ec21382ad10da03643ec945f07be1da2032c89300662004af3924111220cbc177887700ca1ae435d87c90f5a115425987630eba0ed41ef871b08b6156c3f24065898a0bbcaf3832f1a86350413282b3084e15f482a886d11ae1b2498982d705a63d1c94d8411201a01943cc84b5208a19fc30e8853100e31dc112842f180e0ef4419902d22e60f7c1a988852b6e1f9246bd05b168e1eb4372904c90db109c8d248018c361dac0198891089a4a6c3028893065e382c39981f50c1220041ef92910a7d200638c820b04ca109c92086bb055e45b406f82d90f3222f472292d30eb6341c5114143830606043cc403391262244304803302860f7c3ca902d06461e1c6bb901f201a08fc3c1c30113ad050e01992411122224c304879502063d1c4d885b30b6e24f423d88010fc900ce92088910e6600cca2f83df0206050c0be878282870f7c21387990412037c0a5890706460a9a019c8910e6618143b59241084e235c2a4871b104e22f49b9886d028600ca46bc8930fb1234e3e8828d0b3e167442684b509661e643e480df09324cda468d2f301d922f62a4859900fe4c12449c821112622a4b708ea091671824454853c806722740169209038200cc5b548a991221c6c30495b70a7d224e41096dd1d4122464548a1d104222a4b7e88931166182c43d88830f8e20ec8ae85530e4604ac4df8891142d22ce41088a91166224e41088a92dfa182c441883b112522ce20a88b3110620ec4a383c3138522ceb7e860a912721e443d91790f8e224c8ad48a990ee208445988bd11522acc2f6860b10f221ec8bc87c7124257f42a9812b2c1a29ac0aa9579178e311c5d048a9917a22cc41088d10bda182c43c887b22f221643e3964102aa03ccabc8bcb2dc62e8c30281651151234655785e901e60554305967d2dc62ad443c843902ca181442c88a9154d22f64598b88916f1814454c745169622a42cf48b394fe2084457c6eb154922a636484ab0a69229617987ba912705944e4841922ba251c09583b5032a06d44d9489187b232e243fc5ed156521de304853e90df16742cc817d10cd1e6e39b879a90c705740758f7c90bb1064562485188322742264c85110ba132463f485da076135c7394851a05e40c42688e70909f08f48e9484d837e2d82424c7330f292116025805503651e663cc80d9005903ae07589cf137604b4504482fa96e560c157482d80ee4822411c42b08b920868b29240903f060c0c0802c900b0cdc3168846900323ec50147fdae26483c61547f191f628123f2c9c10b6628ba3ecc9bf0fa716cc51647cf8f9e32923e8c5cb28c91f3eab992a28f931aec35c81368f331e6401647bf8bd228b2332d5650cc91ede1f4881b09dd1ece3ae835f0ec51ec600393f48cd319a422a47afa496011c27747ad8d3a1a7c09b47a79fb6066c76247a58a9e16723d0c81b28d615c23cdc54903fe115424e973c8f3322749df47058a9e1c12188c311180d149e0bf85268e471054391477f82fa1dfa336c0d50cd91e5e2f48796854310ac2e585510542117406d815e88eb11d430547978bd62f9a3c4c5490bf62d623c2c02d26ce1d443b4478383721e0603a859e8eff05e4016477782f204e40da4769805a08dcaef473d896a166a387c0d5018a173415046fd803a00440af46f7808e289a227c229089d1bae2f68ea08cdb036c01646178e5607d2145c0cd0d6a0a2a309c6d12599181e1e994668ac71b44aad401f946219b400f43918d221d1a00fc563169e28c400f8ac101920e44b3a8bf88be31084ae1439187222f342b18b4f1462007c56080c90be2058c36480f30c250e46518801f1582158caba8b4e803f17c42b18b4f003e28c430395bd084a2fe4ae7839116dd181e5e68563169e007c2f895d71736106c30b86ea8be32fdc2b18a310be2181c518801f17ee1bdc5fc8c5d0e822fba37bcbf71462158c2f88617803e33b4303c56314622d3c2a68bcc8ac7007c303861708460e44518801f0c0e185c2b184232ba5185e5e68a310c2e181c5c58ac12d6228c2375d16b17f11ba620e81ca8c0f2fdc37486eb0846459437b84450632554c30346f797ee28c43749165158217b44a48b6e8dd71ba45fb8bcd1262459456046e997ee28c400f8be90dd21bac5b7868917365b0c56080cb2cf62482375c5eb0c4e0cec5fc8ced15811ba65fb85eb1d422f3236ec62527791b162fb860d0a6e0e5a360c071031d1afe02581ba8d671d7c65d86a983fa1d92353c31904ca108c60482a70cc2210440d8576853b10ac14e469b87c24702344c319163919de30587e52af1199640d85248713086c16283890d921c7c3c242fba64e57d214ac28f052a104200fca3105f6007c18b830f06062f345a7847716dd)))) (q (q (ReplayFast.packedGroup 6 0x154a356c3092d951a9e20b841513d91a5618481f920f519fe224929284430f4c110451f883219fc28f89470fba06745bd467fa2ba106428f81a3128d189e6248b768c37186c27f40b7816e166230dc6ad082108fe079823e8acb227433f428b861e0a2a28fc5ed182113963008c5e887710ac43642d7883a0b5a1b0c3610f6105ae21d816a89bf009400f44dd884215921c3c4df09b9088e22482228017131c005416b82d60e1a18dc2530635135e2fa8aea8443109c110449989a6147a230c41915750e761df839c88630c4c67e42698e76186a133c26704d213fa1cec4192c790d4eb70860a866b10bc2188b5e84df13f413742c78ea2167a02ec4d7166100ce3a8859c804b00cc01295370066009434d805c81bf1aec46e405d806600941b4805d00661524012844504ca108c92091c122ca1d5c35393732b6e037c0ac800d0ff501760198025088a0c64132805d05d61efc5008a34851f23ec4fd423f81f6281a09ac38313cd009609a805d0066009447c81030c120f8431387990a7d04d602e88f90f7e04d44784143828643ac86482411d89050e1638257047d04d647d8a34804b050c012803305d604d4370887724820a3c19a4143804a00cc21182eb2a961b846bb805d10ee4904147916510c60cbc3e48786826b04d46bb93510e760f5c03e9684804b00942a48877073a04d46bb873b06a64d442cc89070206050c2e484950e0a13ba1cec05d00660bac01288770dc20a3c19a8626851f12cc34e8694804b00cc175805d08461efc012954d1aee040c02e88f2804b23b4019842308ce241c14781351aee1cec1a993510ec2040c902839d110a18b431084990e3a13bc1048024851f00cc17586e100ba1efcb8388ed08ce241c5a3916508c2242c9cd88f112860a3c23984e50e9e1eb42cf9695287d0a3e02e803308461c9414784b500e24b5c2cf89c10e3e477a485cb270f5a0cbc075815d1ee23db41228e4a920f00cc175805d0c4d23b602e8a228c4f5b7c478862711d923e6175803291e71b8415b88f19892281a476c54714551a5639b8694868319f41a048e98bf612742b9428f851e1ec4a6595b70ded237e10d8f508f3358340a6813d0ed2006c3cc48dd8ed6267a46bc5cb0b92166a469c6051695221609a8d770286167a436d2b10cd920862a48705046a02b23dec26701891c1602580470ae508d603880752ab902de11a859a80bb00cc02e9537016d19860c6859c816f017401980b7016a01740198423016e5a0c175860907ba35dc370853d0a7e2d1c23783fd0cc21d4c3ac87050f59198644286e108fa49ac02482150cc218943c3c8d720a91bce0dd898f09dd02de379803305d61b8402e8609110a490405b853f0d3a0cd2379c8212dba00cc17586e105de0174304888524822d1c05b86970a7e13b427087ad0d3a5af439685c90baa167c305920510fa226c37986b1184a0a5c47640b785d61b84211954b1aee02dc71382991ff519a633487870f7a08e474c855d1d451ef6747855d1d091e1e128824520de15748334669a10219a411d8e8c8cd3431c2ae90bc8ab71cdc0fd86a088e753dc239824727dd11ce7f88239200902c6025970e8117022c058824704a641c219ad5b7168e07fa118ce8710da3b12058c0b121450636a4c859880bb00cc175842300ba09941b48319088a11cc6f0818d2c2a4a948e4807b00ee08542cf8d0f0551063618c82650846559c604405d8206017208cc18d1c96068c737405d90ee00cc41082eb04621b8402e9241168e156c1f08787014e02a46bb87990aa2517c0bc81190eaa1d3c19a87ac82332214042863928d656dcb6e84e30b3617242ea86650c16031c43e87c50231156e01982eb0dc249045a3805d046221dc41084232a9a589ca2986690e4a01d42cf87490ea211543cd8df1092e5b7437e853925ae2524529405d80660bac3709241168e08c443b84232a9a35dc4428e3708fa017460b92ab065e1eb2118c8770066119c11887bd014e02a49208799037e05e40da86690242156a3dec2310f0e35dc019846108ce0bac21181b9037605f44428b27182e0a3c14b82b10f7a1ec2118c03308ce21dc211860911ba1cec46f88e9286604d41a98073008e01249a8876104620e7429e862d0c420d9446948e980660bac211887708ce237446f86e10e761184304935527665a5403888950e4a138c15784ed0d2a1f2429e48df91ba1cec019846108ce21dc17586090dc2221446f813506a64d4496f84ef0302060c02b87990a79237eb4a8b270f5a2d1c29e48dd80660bac30488dd2c4e1b84a29866905320a3c14b872500ea237c29e93370b36238e2e485d50a49237e2cf866708aa2d1c35794c50baa5572334c03305d61b8443b860909c6167c3a4874f0e6e1cb429e84e9168e1f2433448dd9aee00cc233887705d618244428b27182e1d3c14c82970a7a139c2709337269216642e48c2491a7583438e48b38c425042454c5df0d75224e3b088918c4a1a3631686a088e711cc4c6868d23820f5c3a8808726d12216232860b129221e4ac58ae48ff706fc3fd486d83423e5a429c5eb14ed21269af8bf0901f38f41218e389003126c277423f847e3a9a3f2c74f09dd0ab61568661054d1f66931964685431524150470f8c821f22380c22703064d5235dc5dd2d32104233fc02d0cda031230ec2670e1d) (q (ReplayFast.packedGroup 6 0x2ea450e830f2b65078e00f8879110645e441d8d2b2db610cc5d881e301e627ba197c20d03e60cba429c417122e28b22d8c5a50e050cbe1068967065d117e2f48b4c865f0cbc22f89f68a4f23e450b432f865e149cb6e8c4915890cbe293820d07be2afc2d285b115820cbc55c452788be5b74293878b989228d2293c78b041a0f7c29385a50b620b3c5e6832f17851e2e1758a310cef16945164527859e2f2222fd6dd041a0f7c293845f152e16942d88a99152a0cbc0aa8a9c88bf1bac2ec845f003e147e2d28b4c88bf0834175845f0a3d17666248b528a4f57cc293801f0b4a2afa293d5f32dba08342ec873b0a4d184e21a896a865f0cbc3998e0b252207d22ecc6771555147e33b8b3886c3374450b413b865653cc09d832783820d8215cca172be62cea106c2b906720c9c30483690a3e07bc10685d91a821e545b582d30f15147e15c84df08f6147c429860b10f245e46958a688a3f0ce419382b906d2137c23d916512ee147c3098a608a3f26fc3758a3c88f70ae42d684de867b378495e42b9a482147c23d8c63057229445368a7b061a105c2f4907485730ae423d8c632dcd0ae619c832708f6147c6318181067a0ae42d98bb6867b17a4b748b4d067a2eda28fc47b0a3e246400f96e70b56342c53949198a3e11ec17594d514f625cc542451f931a11ec19c832705d653540c0851f0bd21efc470d17717e9147e15c8c49178111ee23d896514da28f41678a5088f711ec4b2851f15662b044c58a9a8a3f259428f85ad179911ee470847b12ea5aec28f843312322ec45628aab10662e04605447b92ca229423d8bd091c3259419c8327088223345598a9b2d7624645d88aab1066112419588e092cb13744b28a8512ee31224b2c965131b16b400f496592ca263438d95b7189216dcb7d498dadba31224c5d70d22f62ec24c4d35727be1a442cf48dd8f3a5512184c313061227c2278c6050b3a166446e8165095613c456c498784763ff24c2d21b2709260699281f692ff0e443b1497d8d9a2f2a20fc41f0bda0722085c10b221921b630484c50a7d1e263e396fd13a25c544fb4747861e2a6a312c6250c421d1a193c62703620c9c3c484dd07ba21b4221832b12fa21e42d2897f187625dc305497f9376506c53e497da2f24d1494089c092f703cc4d849778bda28f23c4c5ad03611c0e5fa9425176d0c9e0d886270b5a03dc53641b18e06007a015c41f0bda1b3cada8d9525d2230c19381650f8e00ac0d847038e06189c4b387892dc2039a3c4c6270e061e244b3d42924811c0e381862705d603ec920843d03c61fb446489672b6a259205bd1f5016d25d6528851f1535259e47d8a848e071c0c31380f717991c0e31380f70e0522eeb768760914b29b42d98bc88f131e24b6e80e688f71814399882708f615244b388bd0b32482491488ba8e07189c0128c69167d189e5ab832d8e060cb431388cd16ed189e54f919b0bce189a196c4dd06591b064529340865b1c0c1ef8975084e00944bb814f0e3621c4600832d036a1b048cb497792ea009477749758e0607cc5b68b290bd22d8c5028433082e245a4b9c5e918911c0e5ab897314ae13743818b77119a2a7a4b9ca570e062d8c28f8a9e8e07318c2d98b6c8c2705cc4be42f785ee184a19bc703066d25be31c94351d7925b6b6e860a92cb16dc2d685b317c625945fc496b8bda106448b4969965257cc54f472f85e20c843049538850b1cbc14249678e3655aa4b2c47b17e91b662198c8e802f181470587330db222f400b480f887a55520c9c5fb0325096e407824104b63c3a487c433121d258e0bb967e92af255c747909f049241ba4afd0a708ce421a4aec3f527b9256600a8011031d255e4ab823d04aa3a8a4abd0db04763b6a4a8c95112ae094c11c90d892af4274123906c92a34474843823d218509764a88957048e097474f4957a1b2091476c495392a6255c12882531db1255e75f82552239254e843909d04ba3a2a4a8d11d1d7e0924861494f9ece066c725494d80aa12920c3c07f030d252e9b08e470e392516796852d1fad062e0c592d492875a94921426784ce1792481c5f31205250603e81b883632dd40d84331866204f4ab6493d888205cc39092b52da124ee1ec9338926f15245c249358e725b223f0c1b909861d820e6c0fb0da20794ace92cc8267073409987e092630ca41db957a925f10648da490f8832243a3c5c44b0f151f6e19587da8297546ca1a81ba827704ec0a5802c925b07c43af492b8d9e0c0c57d49298c021422491c6cd2b45248636680f32b4524760b98a38841308240164915883a4ea21dec915077a28fa48aca4107862962489c5f50ae91e1e3c38d2a92230fdc1358dbc9217242c25d490fac820f0c9ca490b9606241e345920f05cd23e66958a3091e7196c1b648d5913a2a0c5878a7711e629a43c695e71502062446a48f38a8e295a478c78d2bcd23b63998276913b2a148bb89be910b19b48b1486d950a509453448638312236a126c65104991f260119605030d1ec61e2841508a51e66210954a8f0f1fb446496d08e4b105c2f58c748c0f0f945a0436184d619fa144c7fb02bd088e184918284430c24144420d83de103c11041818e7611240de842907a6088c195832f0c0e1c049928137030207dc6ec820d005a0d9c13583608d7710cc48c4553a3d2) (ReplayFast.packedGroup 6 0x115e22b80672dcd115e8b2806517ca05c6305888310761054219891708ae279a032c1bd0ed6156403286050e6649042a48d9f117a13ec0b8837b0a2a47f2032c089003e01942d68a6c80cb02242ac85fd00ce0524215817302a6076450e80d500ca182c43c91790fb65b6a2acc089114a490429fd16500cd14c62c4853082e7599cb74854110fd022604485c702e60bac00f85ad090513c60158a0a8907019c0158a5e883f019caf98a5082e7120c0b9430790c6007a0b9d24102e645940b985ff084a0ce417982eb003e02243c7806714a226fc525830701e620440fc925905b23d2a0b9c0890b8e14fc044878f05d6107c00f818909e23eec48e81732be6293229fc0890b8e019a28bc2650632108c60483f90e1d142e2f6855281130224241c2eb131902262858a570906145c012801f0a1626fc18186d10111145e285897701ce295a285d563090513c60c489b51f75120e033848300ce295a241cc6914a111ee07d89c688bf142c3f5438982e60e221f6d5791ba22eaa1a4c5871cb23f0c1248fbc85e74b6ca8d81d884c70f640cc876281a703ec502408f8bfa2ee2044c5ad01e609cc0e18a4b11ea295c66a8ded16e24a0466988f714ee0fb413185c50fce1fac044808f1bd2034c3d4812b0f7614d417985850f3d0c1e676842508be0ca469587e7103216b45258a51060e0ee40fc95192b66106c1a4871f018e04ac8f78f1288bf16b4534444b86060c3c18a8ac6883f111c1eb92590e6a5474aa582d322e1105e96d951b03a50d3620d81f9078e0d32099c41b03f20ca41dc8132866f2124346871c8663109c43842f9882a0be493940f781ee189a196c32906590c762bb819282770f4409d4295800e0a5215cc19108f5049e093833684e3145c18e424d8f5e057a0dbc6cd04e106c61fd8b22821700fc126406780ce007c0db82eb0571019e03381b102160cc424182b9036e31741f0878f10f245e4695928112d22cec39a892d24b10cc603389f68573042c03385ed0bb1042e0db81b118ba2a6c033c0672be606c40db810b05d6007c198878f00ce17b462e86350c1628a443c887b092a45e43e387891a56107c06382b902562be492c962d0bf5042e03395f30bda1e2a033c417036e06c462e802b154a112c5628c5d0e8e0bac00f878f088e0f8462e80f318d22a7c03395531eba0fdc4c2810b199a1cac398873503ea1d0a033c78f1522019c0fc85591e962aac16c9258889745dc20bc1b1036e31744e84331866221b4af98a24866306dc0d88c5d10da2ae217dd17713a10b3e11b918d005908ce8e482e4836308cc5a68233036206dc67685e90bb106c611981b7059e0bec3a085e900562a748f481b085f717a44864233866208cc0db82fb19da2382198c23314590bee1198a2d2be62afa110c6b5019a0882119c23310ee06dc1f085a5003e1ddc92096c523ce035c3b44233836e0b3c11995f3046617a40aa8ac4846706dc11982cf85d6169400f423392e628d20f8c0f31731078e1f081b8836f078c59f81b70bd6078c50e860b10fa1f1458280cd060e54ca0dbc1e3036e2f120f1c23303e2078c2f5802b25c6182c441883b128e0f0c56a42338056078c59a41f183c606dc5a441e38e4a06dc20b8d61145106de0db8b3f06621dac0db82cf0bfe06f40f88605143a078c0a485491b3e23a427c80f3046613c20f1c1b703c6117a0f8c2cf036e078c00f833108be05242d58bc31a06582442985d303e257643a491d883c721e419881b703c60bec42c917901e655e40ef8165116e2ea20f1c2fb10f245e407981df02ca078c43e87c506620b3c2ff830f2a66031c22583d90e6a5b1c1d6445fadd2182a198c2fb036e45dc5e842fb943a06de0db82fb10664cbc0db42fb886600ac97191a2836f06dc4fb42c988be3a820dbc54d00560b3c1648a0b036e007c5d88c8710661f943df41b78cee05242ff8bb110660c348bc80bb22b6285c0b283d902ee1cd422581b7075e0eb4039833085930b2400f82cf0c120bec0a4960d0a7d0bee3df8c86859310cc3048a3505f6509450b83d905910cc606e83f503b10b3e48c82cf143a57cc59f417782ee0cc248ccab3059f246437582cf13ed24660158919138a29fc5494919882e10cc5d8830d1066489c8bc8dd12df9243662489f88fab0ba411487d490a731a45b147e59702209a2bbc1c10aed1f6e39a82cc8e5f0f0c64f470382c206fc96342cd87b20b342248963005917ee99b91fc8aef17ec2f284fb0325147e4988a16870b130c3f2432f829a127c2bb432d87720e1217dc6e105e20c843ca910883e70c3448641b1ac8228346138b368057083401593150a3e07cc19c802b065e06c42be82fb067206c42d2832d087a214c2d28949143516c65e8942517510bee61d89191af507ce19c820d00560cbc1ef81b118ba33b43ed85b080570ce419781b10b4a00ac28f832d041a0bec0f98aaf139e5aecb5142fb841a0bec0f98a2c80570834a9e802b065e1cba015c51f06720cbc0d887030b4a1084106832b10e22afc1068421065621c419c820d07be0cbc196802b17e91c0e19c832f0362169410681f30e05147e19c832f036208340f9851e85f70bec940496592ca2f340b98ba892cb21e48bc915b03c210e45d44919818e007c48c8965176220cc4b3d1791a560d824b2cb3b13ee0c5cad94919967e))) (q (ReplayFast.packedGroup 6 0x5540a3813b2bae013c5c492e52d450556aeb9163018e2e2407882ff0c3d054e09d8b8b2bae013c5cf41478276575c0278a0a8277013c08b8127804a0cfa08bc0251739039e012811681431314050408f82924c0c1ec8177073206d2027c04f082a023c50280e704be2dda073c025011e2e2c5b9408f811e013c20a96a2811f013c20a808f171628d436795b1119620ec17c89e6811f0094b518a32809f023c212804f024e039c0a38a0481cf013c04780e7024e4594212813b2a221b5421f80d32b462cec17b8537102a2ebc4188b988277023c3c98127804a039c8b2804f14662dcc8c58b5081cf023c212804f01ce049c09d81478f2654444908b5e8277049c027808f18ba1094078813b2a22051c36a95a30b162eca0a3d68b176d04ee047879301cd049e027808f01ce109450286cf0f26544450b832d13cd039e012808f18ba013c3b38beb14662dcc5f985ef0d9e0c0c22080f10a8a56c449586ef1186231c3e587c51026141408982c504922c7a047c04f011e459417883210ee2040c37086cd1eb603cc3b886e113fe1b34ad5408f809e28745b18bc501e20c0c04792072bca1b0c190920b167e1ad47ac408f978a162c5e44089a9f62312033c025179d013e0448067084a4594676804f16a62ddc21e82f5011e54440e68bc0811f00943c98bfa8113019c62e810319da2ddc5f6808917e9019e0128066811308fc37086d10a8a17bc2798563194620a2033cbcf17162f42027c025146a56f4519402b877215e2012c04f005608340448689011e07640338173004a50942d88613142d023e044804f005609941068689084e009430487951a82350c33f406781ce013c106802b01121a240128a350dd62f42027c04f119a019a027c04f0275019e027808f1549013e0278067024e17b40a3815309be154c20f4153828e16b42f680892be6184c5288a6d0c160c64211887922e63214aa68a68828f17b42a989be824f0554033c04f01ce009451a8a850b5a05c2027c1d9119a013c0ec841d0bda05cc2d585a50112019c132802517ea2f8c24a860b10f221ec44191790f8e20ec37495fd018e04ac68196090bf653f438b87130bbe1ae43d68153088a0f842118411028e049a0a9c0250c121e541318152809f076420e85ed011e009451a91e9009d07660738155811e0bea0a9c02517a21c8c5e041478112302418c842304ca0ab422482a707f20a8c19980ef011e009451a804f03be145c0b2893481cf051c047c08f22ee054a047c0e7011e0ae4505415381ce023c15c813b804a2e7a07bc0f31425039e073808f078a10544a3883322e6586c07b808f01ce0f1420a89471072217c4199179060a059435d893308a2009426f801f0c16066c09d83ed143104ee2a4808f0322114401292410bfe4d4419284652e0639b4382940881ef039c04783c5082a251c41991732c36023c2d9802517e9039e07b808f248216b400f84df0b6e039c09d8a2513ee5834adb958702561c1c4618819069a279a09dc7d3011d03de8bb80e781ee039c012813b17820ca404783bb004a49042ff92430b661f9c5fa88190b6e2f8c2d6849509be007cafd8b532b6e04ac20d834a82771094012808f248217fc15c819101120f5c09d84df003e2d4c3808b2105e6521c1e3809303f23a0a09dc5ad011d039e0128bd0811f023c8bb80e6811f0094542853f01ce45dc09d85eb00ce10ac012879718ba023c3be8bc682770554750817300ce0224012847501e6182c1f584392dc621e409d84f3178e2ed418c862e8277216429887cc81cf26fc07b808900ce05cc34d80e7284a04ec0b980f7284a02240de80670d36039c0a981ef0b4a284a0a9c5a51411039e0b98a1d01ee10d40ec80e72dbe147c033842b011e03540a98089059a1c7c5fe41d98cee05ce26f806682e3137caf98b52828f0094562413b942e30ec50540f7804a28d2044c0f722ee022207bc0f7004a2dda07bc08925021fac3d480f11292170cb36408981122812073c54100cd022647d9241004a022426f8c6913f1022601280890b5a2702044c02500ce039c2f496fd0a8228ba032c42b0cda46da012c0650056083426f8089004a0d4c2d5860b2df60dccb6e402581ee0194012802b09be21e48bc8d2b041a1dac015844d253604ec1b0408981ee019410680250ed600ac226929b0276137c1328427037a45940a38db108f207d4044860b0bce2f940ec82db052e5852044c96710f100963b580f700ca00ac226929b041a04ec04481730c1600944b2413b884e0f44193813b0656505ca79820880cb01940f98171115e282a0f9c1f30591005e70586d7037a1dac6cf84fb002d0b26032817101124b946b084f083e745940b8843300ca282c5ca85eb08e905c60328089171103de0b8806501ed05c6032808902e20ae45c4417180ca0224241817102e629b20b8c0650c4e252404482c880cb05c4285817103e60f1420a80651266251c1828ac11072059442f882712d907ce03280891565034e07980d282e301940f984151ac25bf40b842c981ce27fa0f9c06501122acc43f8a1d14da182c23a80f310f610e4b7187c71752059423595fc80cb07cc164806700ca105422b8d61137d115e20a83c512660c14258801e8593459403284151ac25b7c0b841f388ae009403281f30a9a0b220f9c067137e27dc3df83c503e5) (q (ReplayFast.packedGroup 6 0x1fec01684b5039610e45d48745103e167a0e5c0c701e6354441b87eb05de1ea431841c7804a2f3c50e80f30a6e2f142f980cb039a072c0e383e509ce117c6a841e5804a28745e781df03ca17cc55941e5804a28745e781df1566032c0e68b4107ca20dc18a8b0481e300940788bcf143a45dc4788bd081e328745b180f1060648b436887eb0f52226c29a84cd0de1077e2fc919b01b9076636486d12bb62d8a0eac025179e1b2436680a517a107363f188550f8a1f7442c84f30a1a03cca9986e70a65071e01280cb179e071ca6b8bc9025617d4afd41438eda1dbc09b40fb82862c3c34e869f039a08bc29b81cd161e07542a380fa83ab073450240fb82062784508821b05fa1b4407d8f4d058a0c8c40a82eb0fda079400f4143804a07640ea81430d3e073429b8b6302c61f7c17586c90e3e007c0ef8adf062a52d4a8c809316aa575446a41df81e648540f241d983aa050c587869d0d3e0734117853701e20c0c3c6810303b2058c17586c9003e07943f587e910261ea440e8389162603c4aad41d981e20c0c1918f4d04362c120eac78d16d21a7c0e68b0f16be14dc5878bb306762aaa0e8c1d1150e033454641d18192032c5674143961e1a7434f81cd045e1e342288323062e074401284ed09c23adc0a1861922061d4c1d2910c83a307445c58a9083a31a7c0e68b0f0a6e2c4c19a848e839b1e340b9817b889a53aa0b9c6172bb5056e0128e6f1f5a06e40cd88d482933cdc2969022827717e467341299276138cb8941138056007c0898b8b01ba037c5058a35061a10d4ac982d5185a0edc29b87fd142d044e0128a3301bb037c0a38b3f011e00ac00f815b0a6e1ff45c580df028e2e2420d8bd103be2f0c5d4876708820c3c366958701e60ca40db88c3118e1ee43e287a904f214d4268811281af0524951854903aa5794b06813b07ea035c06e81ad0252064c3a68780811f056c5c58147011d056e0128bcf028f037c9718d60828b1134469874508e104eeb6281b327a2035c3bf40dd8bfa05242a495e50e0a1f3c3bb81b502fa037209cc51b2991037e015801f00ca24a4b6140658056007c8b2829d02760094015801f00ca1ccc06f4065804a019406f40bb8efe00b43b4859f037212e425f40658056007c05d813904ca0a742158605089a382c454886f0b3a4d9c3bf80650c3904e614e842b0e7605fc16687d101aa075a05dc02b003e02ec399829d22ca04e409dc5f902b6006c00e86010c221e1429d4139804a037e1ab81528177040c015801f053a10ac30e877f051a1f4422e80bb26ce459429d406584ca10ac015801f037a1134705879d254a488436b931305c201941568c2b0d7a17fc06f4125804a4ffa05dc14502721592015c02b009f575c093402b809e051cae2802b028e02ec8b292e517162e24505825f173d02ee01580bb024a051c5c58b95173e577459a4125828e00ac505877d22c500ae0a3804f2b8a00aa05dc1471716023e0628bd08057051c05d9165011e2e2c09d8125005502ee04780bb018a04962198125106645e48b98c8506c102ee0a3808f17162f4451a8317017504ee5e88a3516a60c2c05d412583ea147a05dc0bb178100ae0a3808f17162f445d4802b160903165e296d91439023e0a385f907b20314af685d3024a052404792072bca15cc0dd9605288104960a380c52bda17541ec85f9009e04948b296c50a6e0c9409d92e7037606e412586b3278e18cc2924171886a45a4ac64125828e03141ec8b8b0bf214ec0ec8417024a05c40b98435041207d434b88332c6e1d8a0b8c32503f10496192820c818b013c0a38171018a57941ec8149036a059404785f9240e244422483252c2a1b2497440c5828e0f642fc804f0afa06f406291652d8a0884192813b0f3a4b9c0dc817b24420034092413b87b22e2c0e6813b03a20fdca8a4221828e14dc06241f993ee1cbc4f341df967e0c3c5ee40c5818a14ea09dc3d90892073417182e923964724a94871d0ec20e9c0da81b9028a02ba062c171028e0f640278b8b0bf215f40de81d9122207e49819515028a04e41fa841307f60b3ca798417064a0314910813b03bd08363618b3f160a07cc34a413b8c1a17942a186ff0aaa1bec3b086970276082621a8317036d04ee59f8bc902762f120efc0ef0d8630b40ef84352a8e28a2062c449018a0b8c17486ab144107e60a385f9009e0f640ec891108922e2c2be81bd0046581495283252c2a0b8c8e594c3239221d42aa876f0c1a17920fac415234507ce59f86b51789077e19289dd0d2a27c20ecc15b22c60a7406a801d059d049630686c5024a1bfc449855483a35b1406e80af027206ea0e6c449044e4d1ca794171828e05c42fc8b8b02e7105c1928b530d5a2c820b8c3d902b6458c8b2829d01aa0074167853a82ab1044a7d880523960a420a3c117004a051c0aa8ced163e2efc0158bfa82ab00940a38c5d009e1094664862f02a607441ea8ced17f62fcc22081550bfe479cb6280d727ae04e416785a717c105560128b51163e07e45f586c32d660334110895f1e162024405917311321dd41118e8b0b06299484b4153804a28ca08ac0250229051e012806714fe28ca09dc0cd0d6a17bc286893910ae0fbc406828a809f04ecaeb804f16ae04ec5c595d7009e051c21295c308862e7c4758b7e828f051c09d804f02a6) (ReplayFast.packedGroup 6 0x2dc19680252c561f72196d22f03e90b2e53a965b13710b060fa833907ae1cec3b1875f0cae566c19b427d87ae1cec330876283bb18041eb873b0b3a0a343e885df08e905f6b47969a816f0a6c1f080b70d521d7a05bc53b053605f4a9b80b70cae1a8434281f526de1d2c00c87df0bee54bc4bc827f003d05f605b86570d421a1c3a5801903ea1f7c14d955707c214ec2fb952f063e365c5f1844507ea0eac22f801e816f02dc14d83e103fa05f461e952103ba0f1c07486c31e023bf47818ef704a60faa0eec1f502fa0f8414d8c3d2aae0bbc8898be303fa2ae45a2832d144905f60fa829b0a76444c4bc82c0816f0a6c1f086b305361e645d795b9088a07d4aea8715016e2f8c5ef87210032077413e40b788420a6cadc83fd10e21e6422281f507c215f4300952f0b9617dc05b96ef05960e9c2ce876302fa48aa165c33903221d2c1658363204a40847ff82ad0c8a21a4a70436388360f34412886905590b2e2398b2706c60124956429b8f2607d20fec1f50536107cade830b0a7617fc3c9952f17c62ebc00f87210032189421295350f0e25e4222846f2b2e07f442083dd2b4a57b420f802b016610940de85d705962b8c58585a914890a6e20f95bd061614ec2ff87932a5e2f8c5d7801f0e420064312802b03124794a9885d30a3a227ca00973d0e261d2c3a683912b2e11144bc9009209e40a4824829b1f69107e5e1841b887a2f8c20d841f03e9106e5b38a250a9a106a232cd2b175d106e5a2846508362ae45c581f4883707d42328a2508e2007c4ad883322f234ac20d447191e207d2232ca2508e22ae421e916508c911c6b588a24886b10d4472883322e60f14499877308e20c1221ec43d09060c4c8bb820f13e645946508ab8887b2f5421e8a248907277c241843d1611120e4ef825f041e10645669165157111e618b8aa888eb1d7c3ec876288e3059438f8507003d11ae3cc8baf0312583a232c43d17ad117e3908bae88af3a942c38e5a87830f045bc444d95ea0f14583443f8baa18421e3c3c7120910f60fa84332db22f8c5c58ab9233e2f549d48a24883f444c2a38bd488372c3c5d74065abae0192209c4a52152128a117c44d2b2108260c88f371e723cf40d782e11e4d07e6104822f083207e2104c415083a0822061c0c30821102e48384be87f317d4a05952a87df1ad455d426d828609b21f6caff086e09044d043ebae562c4a1f2c06707920c4c0338aa902a5039e1f280e7022d0f9653f806687ab590413c43c784e60f1c4e680c9156d0f4677286e51dd10f1e06689cc800319f400043a79096184214ec3bf078a0a72066c0cb019a2a6a170c55f05c10e963708e47073303ec9b743959cf2066c7da4389a052069473c43739f6a06748144121931e04849f494d086c30ef496c8a5a86af0fcc9c5435386a63fdc3278fec86a7194c3289034869f1d7c1be876482b7056c0ce81a51cad065e4a781a1032e395a1a6c7572a55099e2058266869712ecaa4868b04ed0cce2fc802b06650c2e212834e85ef15242a8815e85a31c6cb0141cf85ee019a0c9c7930f3105de9ef8941108d05ce0b98319088a1e4cae195c102960d2c16982d1069a0d4c2fb85372a5e18440bb8193039e1a44a5e41938dba0c2c9cf897e82ef174c1fb83f529e608a40e786330a3a05dc9df8192839f0fdca4881ff066e198c32b88e30ec6073c90681b486a70b44361835306ae45dc17f43579fe6409c129904686a70bd40748078869b1e4c3af8765241a09840dc434b8632052c22295c307ee0fd43c995c102e60d2c2fb85372a5e184435985d306a60bb46f0834d25ce0c2c9cf8e8886a7472c8e495290e3a1d8c74494010e0a53cc057434d9bc20e5495693c711c50d2e3c9808b05ea305a0b9c319088a058c3c894eb05a605cc1f081fb029611ca19fc15303e704543c7917703e50cf62228421065626041b3433b80560cd6494801e866754bc518432d819259d2193ce771e06042479f430b8c4259aa17fcb530d6a2fb2121d319185e306c1218c1e85f71024003836485f30ca4096968c85ef0c4c10642f589da14ea179c4eb0096129a16fc1a30591081e2b0820724660ae2000c3790dea22ac3938001116a201c16f42e189a6477441e42d58b0a40ea012c02511a90b3e01283a4859b00949ea42c9804a32a2162c02515850ae601285ba855b00942df42a7804a16e2151c0250b810a760128b7c851700945d34279804a2fca131c02514b908be0128b86844700945334221804a2a0a10dc02515a508360128b1e8413009455841f9804a2a8a0fac02517c107ce0128bfa83cb1804a9841cb8396073411e8fd90b0a445a0ecc2a50b0a094c67941d599fe16146f941cda17e16147e341cba83a420a0e3c06f1b8d03c63148e7c818b00940628bc301e22f3450e8bcf01e645dc5e881c703b22e620e3c025143a2f3c078917717a221843f78b0f2db5031601280f1179a28745e78537178a03142a380f317a22d8c0e3864b2ab5071e50e885b10c21f1c3f796071aa229b41f2802b16822aca078c025143a2f3c0788bc30a6e2f14062854701e62f445b181c703aa493caad8ba910c21fbcabc41c7804a28745e780f30a6e2f1430781e514da071c55981cb167e1b0c0f980cd1e7e0cf478141cb804a151c5b1844d0ed62f3c50e82650856458c22e80db01aa))))) (q (q (q (ReplayFast.packedGroup 6 0xed419ed33308fd0ab626282ac866b131424842a3898a0a8a051c4c50145009e26a8026863b1a6401342fb89a6009a04bc097004d0246048802685e716bc01342eb8b4e009a16cc4cf004d0b4e2668026858b132c013429d898e009a13cc4d9004d048608f812084cf103413341f984ca24420d3c0170695044e228811282d71a140d3415f87f60bea0a3c65905e505160a18ac8824b0f241e283bf15cd045e1de8361148504562fc9303008e2302033c659129900de24092d4802f005c47888ed0f1a00dc399959b2a5e0cdc3e8807f2456252c3ae401785a6019c29e82eb05a6054c08a83170c0a005c0b5411585a6054c01b82eb024a0c5c08a80f303f1045629e8de1006e051c3ce815f05d6054c1698125062e05ac70582d9022a17fc363845d01fe0fd403b807b028a0b1c08b900e83f33cd429e81cfa2ca0c920b5c153020603cc79a96c30641051e1698153006e0bac0a3812583f235840a94117853a05aa033c037022e10541628067024a251c182883502ca1f1c41383d480cf00dc08b82eb00ce073c106831d121e311c13c4127a2ca009201bc037024d0c7611083e504190b4638c88ba831b4c142a4818c80033fcc803800120a100de399878d006e1ecc07d922f0a7500de3c6922f0e660bac3c688f10ef20ff41f9832307fe23b401b82d10eba1d8c38c831d26fa45b417842d181f61a04350871911e500de168877907fe0fcc1fe88f111da2c3c3c686050e660cd41b683650e321d649be803722da0cf4058835d24d60faa1aecf8d20a642cc882907b21de19f4427433da0c60fac80b43358ef20fcc1fe88ed0f1a1ccc18e8dd907321d8a18ec78d06ba1d7407d94e685a70bac03342cd8b6a009a161c549117a4c140bc831c85331cb43d242958b0a160c7ea42699fa2161c880418ba1ae0aaa0c2c9e113d22754aee89dc82b3186c2f240d9823e061439d92c281a3034442180d902b205ce2778537131d05663c9811f098601fc3b183e1198503663c9876507c20f5c1ee81f7031503463c9869f01f614dc0b980d90a56139c270833b0e961e4cb92931b0e9648343a982ef052a1c7c421869702ca0344adc972d088a1e8c081807902b2471c5154159aa4e2812068c753241a1d2c4218697023e0594158816112b201346f08159084630f413483570d6203440798f371e863cec798809f1c85034637082630dda225c8bc83830cd2034450983b914110a56421811f2a221e642118729056205663618159185a5d044f34159982e0d8a06cc69f0ea61d2c07d879303ee036439d83a103321204221811f02b2108464583671c1e0a6461e82950dc2178c6a440d983ee062c0c488d10bea139c06c41f792520c2c0c4417382e60f841eb83dd0eb2062c49482cc831705740c585f5126d05ce29b879305861114acb8c3d01d21d7ca65884301f61a7408f81f72636570c27083f50d860cdc169801112b20eac9778173185a033c71f82f91e49033e51489d1019e27da0b9cc3d088a56e4acb817283ef1e4c29b82c3088a565c166836901da14dc3c982c3187a1114acb82cd06d20574361891f0ebe1804a6580111bc24bcc19a81f7067a4bbc2ef85d10bc622c21b4c4e115dd0cd634e869f02865a5492683ab0f5a0574b40840705221aac9fb42cd89020cd2161c69d240a1e4c3af94cb108603ec34b811f02ca131405a84e105de1b8418f84232a9611b40818337003e063c02c836903120d5c03c81910d62098c376889722f20e0c16180d1059a426411c90d28707203c4eb4369809a0cd401580e4866f18041d342d38f264c6ca65844523825704ae195b901d21b0c84d801f07ea0fdca9581ff0baa1abc16983ab066e05ce0b983638d860fac0e88f02866f30b4ba0905313d21c844ed4335823e0624185802102b10cb63668b1885f31b344f442d78d9a28ba165c79303220dc431b4095812a009a0f8c9bf05ae1b340128537004e0b2cacc88c70f5207c419a42d7ab7a2a12165c4250f26552c53442a78d26020430091f885372c04b6c8b0684c71b343688a06844712f4a8981b92c2d07f60dd8119004907d60b4899683bb001c91b94b70a1e367a0d1d02d034606947be8c671cf907162568026834f13847d440998132009a0b5c223076e098a05bc4c9004f107c0138b8f016e07740fe8ab9083a04b40e2816b168a0324512416b816e07740fe8ab903ea326c3c985c304e6108c0b58baf161e5a0c5f183190d9a2dc45b3416b83fa2ae420e81dd016e04b40e2964103ea0eec294843902ce490c38f81a70fce1fa43ef8031103220745f182d705f205ac1c1865124ce48cc15340b7816e29ca013c29b016e29cc5128bdb004e2f8c2d482eb17bd009e0ee81fd157202dc53993db07ce009c5a283692b422d9a14dc2cb05361e62165c1f50f2613740fa959b175e2f8ca128bde83bb1f748bc81f503ba0b2c1758b0f08ca007a165c0b7059507760fa87dd22f20cb40ee42c18e760cac3b183cf2dda4f020eec2c10fba45e419b81dd24862eba0eec1f50f260f5c39d87630ebe195c0ee93c1079d077639d82eb03ea1e4c16087dd22f22e44aff81650a0e077219bc1f50f2602dc5c6842107ba552c58693e308d50b063ee917903ea0b0419b801f065b34ac477832c866f07d405b8a711a562ebc58782ca865b2ebc5878be2858307d43c982c1175e) (ReplayFast.packedGroup 6 0x28c4090812f004a02d40e1822d063e08642e987a10d8630b4074830306e20fe4b9280d10e2606e409e82f5046e28d43b182bb072203bc4a882f92b4504860a995310ba617d41ee8121281d04be2f989431415034e51681530f2604d421083dd08da11140a58025025e04cc37082cd04c6040c1b980d301a23ca20a5c53b026a0f740a984212b861114090813306e21b84131810301a63d847af855f1e52034479781b91afe0ddc7a84135826a0f840a9855702660dc43c9853b045a30b4361814b13ce0d5417a869d02ee5d021aac84912a2254c31093de845b0f840a983710f2654dc11686e104c6040c50289e701a6237a198c3e102a61e4c3b2875f04c206ec0dc80d10d6504d60998025141604d451a413382a604cc6328a2c826710e426e80171462111c0a98a290be6282cb9080252b86108c4fb813313cd044eaeb811285973f8c2c3914884031b348a241e58c8e08020c9d5d701bd051698081448243064c165842103ca0cc44c7970102424a3c2f8815286630dac05881fc83cb064c0a981e5131e1e4cb9641e583261c6c1b54193a46e064c1aa84e903f9064ea62815303ca31648e08153298a17d4add81590dc2098c0c983310311064e1b99189004905660c981528187030c0ac42cb82a60b2c1858a168597054caeb802512520b2a268d61b0d9a4712267c19907650a5674a8fe920c608e404d8ea884d30a5413443bb8c5a12ea092c12507751336736901701260faa265c6c3185a23f40c244c98f06277217ec31305f905ee34086a12a524d3c0fd817a898f44440138ebe87b70f6c01382d9205d13161bc80188927010c24943bd8cfa0ef225fd33b2a910e5e307839682f722340bd8e4688d725342b6862108d6006c90e44b186fa0632256d3592045128e20a86d8893b01fc9618118892b3f0c731823b1f91027e89090a51dc2450c04f9152892344b416c8ec8870718041c1959b0a9206ac01944838c024d5c01d8bac88ff39f481c82c5208911d623a8ec705f63b6223ac02704f244ca061c0c30bc911c62388ed3053a3b1a238c02705b244aa237d1c905d911ae311849d09fd0fbe1f78a9a88cb2afc096845f972e04bc552445385a639ca1ffc3ff1ce90f4e1e9871b2d6d0fb61f689a513390a26132844923420a22110c221113910fe287856c887b2a14110c2212226009220fc1c52089107616c829d1d55106e0e2901288171804a8043c18ea615aa1ddc11707822bdc1dd8ae887834b641e0420d841a0c5e18a83171609101e76f82fb1d9d0ffe17d8e7087eb086c15584af079d0fce76f82d31dad0f960e2801e87b739cc14e8e7087ab019402292ac841b56fc106402b8056007a028c0510a364aba1e7c31705f90c3e76b85831dd9086e18a830f062e2b2a084c36900aa1afa04dc3d52e3e0f547f4809b02121a1490e80112dd63aac329920f1d2a526472e87531d6a086c3ac8eb2843715741c0867d0dea093c45688a30e110426342921d00225bac9079499004e1d4c7e790ad21ea08ec1c0867d023a200c415824f0eb243ca04dc3d50d0a487402c920f2932520c1f2854907b61d4c3e8809b29521d642b8409b8a0e155c2be8fe905560f3c04d89870435026e7f4803505063d2485990531fa6042411d819b01364a2c08e43cf927e3c3478c8ef3023a066c1e7880287cf201c43543e5a9020f561ea82d907b71d6c75b43d58eb6440a0bac17505590f3e91182b8879b589c9c343c78c02367a151c55d18e6476c15143bd823a0e0444343838c0217d430885492c0615cc33187570e9207f44738382877339bc0cd8fac845b35fc4a0822c870712949e3870503f90db62fc802b2a5e007a194c42107b6365a0dbc31d036d09261248e568517464444493ae8417108ca884209865224f20edc4e30b3d04464ec8aed02222a2a032c3e100c906fe3e8952e835f07040df823680cb0a2c0d7838300ca1d640a3875b09ad0196032820907064f14025828b035a0ed448092e70a764f4c00f83b90a3615ac2e9860306da0ef41e383230556062c40d820b03b50f1e025826505da0fcc2248357105e18940ed43bd87b250021b6cc5906d90ee60328209278a0a2c0d6853b003e17dc2b583b78ea218421d3c42719dd0e0e1c18209035a0fc43a983998ad6007a1c1c20900ca4f141b4436d864a23fc9358acb08f227521b4c36920760a74818420987b206b4145833326ae01d400b81af09ca18042be8065076a548c43384bf26b259743da86210b4214ec99b91af2d521ac4104836d08160bbc0798a1d2b2628d21b6c323056e49ac07989d686d30b4c17d902e86c31614795435d9e760a7479c433d8b0e3eca032c35d003e019419e89d1143a106421983b513ce0c4c229883322f234ac1ec8a16867b0a2c29b8065076a021419e836102222c0407983152a0a0f645d04361876a019419e83170832355219ecab3067a2a421aec28b035a138c1994111819603cc08887c10f8645e43e386071aa10d2e300861109c64db2199c6010b36172c163952e8607173421f4065851606b40d781df2606011401580650666007c29b8dc1058d019614581af2606011403281df035a00acb028333003e02bc27182c685fb0c0c4ee82fd13fd0c0e18a830315b50b5616a8fb285170f640a9820d05160214a5a420d862a0832145c34b07c20a2a1a5c153041a)) (q (ReplayFast.packedGroup 6 0x13a40418cb302ba58e42b8811f025e02f63a48398810704aca7e80ea80df05a4672406781ce17e4215845d01c202f4033806f265a039c0c992c3003e4e4c2b5406f81ce02f40c980e1258610aca438067045a09940938117089208a40e5840902860eb40fd800d00de039c0c984970105072e3fd81498cda079a093c0e7017a064c07092c30856007c0338265037a4e4c2b58691108e0e7c6df858519e503868b280e7032600940738193045a019c11383e300e601f40ac40bd81ce10ac2fc845d01ce019c0c980bd0022020403e82f7175902f6073888500ce00742a8811f017a211c39d80e70c02167205ec0e70c021a4434985a281070564012406fa72601da033c0e7085617e422e80e701c2019c116819300de045c690406f81ce02f404181270c0203840378067045a064c2fc81bd03964bcc904955105ee006c2f2916523e2045c0a48388839b1e9c0d2819d1ccd072e073808301c201bc033822d0326045c1dc40bd81ce049c03381930856072c41680bd0542039c30085f9037a2eb403d85e4817b039c2158127039618042ee800d017a079a0e5d56f01cd049e8b280e700ce064c0c4822d01c201bc012812701ce064c01281c782d2007a093c135022e397a092c125294a399a092c1a103363da2070c0e7032608b403383e28107039c0c9812680df039c03381930856020c070948700de01d40e34117824a045a0e3c0e7032608b403383e3003e459401281410ad650041b9812502d225120a0cb8b01cd038607380670106064c30080d9008e0bdca04859a81b3039c215956e816f0a6c4ee408381ce064c21585f91726514a033c0e7085617e4033845c80ef13bc05b406781ce092c0738449032610ac0de8067046e039c8b180e70106019c03b8141032617e4a95959b0ba6007ca5485710e960ebc0c38c6d0031020e073806700ee03640de8265089210ac32081930ec61d9439c8ccd0ade09b41d081e701c210ec012853b010650240ac4083838e072c04140d98562532c3b2407781ce064c0e692c100ce099422480d907d207c42b3837f08164b0c03b82ed0d0232320f8c0e70e9e1d544218557023e064c139953f003e061c1ed80190b0603d48178fef0086522a06cc0e7108611240c9842b04ca17e40de80d907561d8420485690c1a45940eb84890bca530c17640d9889219041d080d9264a10440cf807f100200320e6c0e700ce064c8b28025039a056609a815883cf458c07341cd81ce0ebc3a78b0f0892064c13281cb2a8211bc10a41cb81ce08b49aa801f032610aca4380e7161e11241b8826505660164037807505da1b240b481cb1f7e3f0c7de824703cd072e17981cb03ce07347ec8673043a191c14541e7a5d211320e5c1cb04a608e47e4406781ce2c3c2248371032610ac13285f9037a0acc8b2802500ce07c414484110ff60e3c2ab838d0a0e007c142875b0eae075c15a805904660bcc0e3950d050e0bcc00c84ef04ae161c3fa86a31f4e3ebc0f380430ca60cd441f91910c7a089437a8fca8467099414b823304290a1607381bd032610ac0f8828904ca0e3c2248411071a141c142801e850f01d42b542858032161c7dd42578cde0cf20f8c0e700ce11240c985f90bba175c0f8834d0ae107c63b784090dee1bf496084cf076618840fd873b03e2130405b41f1a3f213ba033c0e70892064c21585f9037a019c14492c10812175c1db83b280cf039c40d9165089209940f885d700ce1d44a95406781ce06f421586410ede019c2eb84090ace263c1b882730bf20ecc421800d26fe126c157813701aa10ec335881f096e007c3248d831a2e2d6c3288ccf1c25019e3d6806683e3039c8b281f10cbe4df48e6829f22c507c6132842b037a0e3c2248411071a263c29d881b0856099415781f129521d720f8c0e703260ed40738507003e206c012856b070e155c0b480f503e109464d089091861092e06d9162846f0a249608409075108b623b80e682a701d403882c6821b054c20e90ec80db04347f4806d19b104364b082570219086623f875b10e6054c10c825704820b1485f4219853a0a1a0a9c41d004e3ab2036c23904a23a5201dc549007601b2073c0e702a507e60098011008a0dea0fbc27921f107ce9ab8ae281cf07cc07341f187721d443ad875700323ecc7db866f0dea190c95393ae838704140ccd239275d055e19f815703e21e4c49481f702ab236c00f4023867e0c2c18f8445067e54d48f2804d0bf256f421281bd02ee565c29b95ed257a008cb0281f90bae0d440aa41778f260cfa0acce57033a0ee20abc33b067d03fe0d4962280f701ec91040bd817a03fc125873c829706946904135810a06941dc41338fe60282097c5511759048613c80272269034e17382b724d62b7c56d8ae52bba2b1a05ac0b5142e054c3c9954b0846034c61681c302a61e4cacd8a3118ca28a42f98a35019e11043b384f30d9a24e42c0857f2a75008614283d708861e4c210871b0656322c22c83d302ae00843b283670e72333440b9457028a066461e85e3074a3522069c0b5142e034c0a9879302420cc41058633185a4152090c0d30386057407581530f26552c2118c2d0d863e8a069c159142e02d651480d3024204bc01283e101a628a4090812f004a0cc429d80b5131e13a40dd40b582a61e4c06985f50a7654c451481332b36) (q (ReplayFast.packedGroup 6 0x10d4073418b8316039a136c91301cd094618180e684970cdc07342378826039a0d3c1a701cd08ce63280e681f703ec073413b8276039a0efc1df01cd08beaed80e6845b1424073422babda039a114c27701cd089e44680e6841b141c07340a5814a039a102cb0f01cd080e3ef80e683eb2bbc07341f189ae039a0f6d53f01cd0766b0180e683af435c07341d5ae4a039a0e5d5c301cd06c6a8a80e6834354bc073418fab36039a0bed52b01cd058e98d80e682bf4c0c0734157a572039a0a9c16301cd052e30080e6828b17d407341438c06039a09ec53701cd04b63c680e6824f184407341178c1e039a088c60d01cd03962fc80e6817b17dc073409d84f20bec755408388323592037c22f01cd01665ec80e6807b5654073402381ce175c2e786110bc2103c2ee86c500b200f40118db900de1e4c19082f11a3901be07384030bae173c308876f081a1db43b594b305c63264174405981ce008c2e7803d08ba075c2eb840f0bc2177430886c503260354012805900ce080c07385d70b9e184420785e10bba0e5c3a8808309c6210c0a9839880b3039c2e7803d08ba075c02685e1081e17742eb86110d8a064c0128023000e103402c87570ea20c8c154937f1b0e01bc19c8d831a7200640d881ed1a4901be37b92c101ce175c2e786110ed61b842ee8033072a07d46724059813a039a011c0e70bae173c308879301ce016401e85d7081e17842ee85cf0c220e5c0118193017a117436280070ede10343b683230f5a01bc154946f26fe1bda02cc0e7004600f42eb840f0bc217742e78611072e1b143b7876d00ce470403787ad00b1008e07380bd0b9e00f40eb85d7081e17842ee8611072e1b143b7840d0eda100c3b584091b72581407281110046260a088c325247a0ba48e4819e81cb1dbc3b68403063e11a417887ad1b3210dc1298da481c348949d740bd81ce1db43b785d70b9e18442f0840f0bba1b141cb803d0f5a11740eb804d000e10340ab805900de02f40c982a9004a4dfc96086f702b102f636183eb1a6101be07385d70b9e184420785e10bba00f40eb86c5000e1dbc20495d706ce1c6401286bd010625c4970405981ce175c2e7861108ba075c003876d081e100c204832506460354033821106ce051402c822b131e1d246928d210032345c696837912a901ae05a89c2807b01bc03580e70bae103c2f085dd0b9e18441cb806507b206443b7876d07c21eb43ab875107be02f40d580e115e600f42cc801f022e192407280070bc2175c2e785dd276a332c1a38dfe81cb2a241678992807b06443b7876b09b61fd49ab803d186230a41648c0c807b06440728ccf007a4ebc445888f24620ec4051820d022227f48e98a3a822300d408280a104e6017c1928d7081cb376c1518e1281c3039c2eb840f0bc217741cb800701c2136c9ab895704a20a8c6708dda81c3175c2ee8599003e045c324825519c20a9456840bd81ce175c2e786110ea21d5c2ee8065032200cc07385d70b9e184420785e10bba0e5c00f856b09b6305469282a31a7101ae073806f0bae103c2f085dd0b9e18441cb86c500d6038427184e929fa02f42b840e181ce1db43b787ad0bae173c3088403081206e40dd813d01ca1d2437981ff01c201fc08840e583721db43b787ad000e0b6c3b0920d1d12195457940e18de61a4c0ff406b81ce01bc2eb840f0bc217742e78611072e1b14003876f0eda100c20487930f5a01ac0dc81bb023e038403f84c30ec203941688143181e044625983ab031d03963b6876f0f5a001c206876b02c25b5c38e804d055e18848fc893b26ae0c947448363099503860dd81b9023e01dc379805506ce0582035c0e70bae103c2f085dd0b9e18441cb876d0ede1eb403786c5000e021427184e901c203943b0806b003e5c4c2cd848310860d14239811080d7049c0968af3068a16f40d4858500d627d2096c6cb0cf648340ec41279332370c6ed81d51c260d0c906855d11723602072c0e70bae173c30885dd0e92166400f80e5022f37cc2c18e1681cb175c2ee8599003e06442b5884319660b2469240e181ce175c2e78611000e10242ee815f06ce02f60d480bc80df039c2eb840f0bc217742e78611072e001c204806f01c2138c072815f06ce011c08b80ed017b166c05e4117800e102438d836681cb039c2eb840f0bc217742e78611072e0384274806f000e1024b1396e506be15c4abb40e181ce01bc2f0840f0bba175c2e786110d8a0094041c0e701c232cc19c85d7081e17842ee85cf0c220e5c60a8d830296066c1af8ce51a72020c12a823b1a5a4c7468b40839b06194401a82050ff248c491a888b18e6349427384db1a5a2204694406f81ce178420785dd0bae173c30886c5004a001c206808300de0384659817d02ba4dfc1578d8318a234c40668283169103860d08c1480df039c2f0840f0bba175c2e786110d8a00941cb876d0ed6138c274806f29fa038407296b52dae360c6598d390a7234d41a3858c81cb039c2eb840f0bc217742e786110d8a001c20682af01ca2252070c6c31a6222841f7812d196501be07380252c72047c097806f003d020e07385e1081e17742eb85cf0c221b14012808301c204643ab8cb30aea03aa070c007081a103c2eb85cf0bba05f40ae937f055e30b4698408381ce175c2e786110bc2103c2ee839709c6) (ReplayFast.packedGroup 6 0x2048c0e12e3d01a6034812680bf14ec085821704ca483c13d825921b207a402f811d0482024407e825d220a52dc0878101114e07647cf8f210976544c58193bb2a9219ac7f28f650252414c1c0811b0172089208ed20f21b202f4697850f04da414c08e9513003e161c7f2411d8cfa34bc2be814b0bca16447f28381023a200c3eb882b1866093c7cf93c72299096613d853b0216085c697971f2452004412c96ea84f7042c899868529323f74b8f857d04ca483c866853b017a085c697828d2676414c350865b04f6424437a823b07790a360a5829909f20a340fd8136842f38346ef8659042d06fe0dc87530eb606fa132c10b1d8e3b6432c868504ca19d425242658cb230d4697971f2452004425382598a1e0a2a085cd2f0d2e09e47638c3502163b8c9e38e5304b202f4287826d241e414c74f82650afa052c0ee85e501fa16442898e6484b3198c25084a500260044281863f0569042e61a8d2f0216414c11bc59504da1a3caa48259243a004411b426d817a143c25f410b986a1a5c69786f5021602f4287920f1d3e09942be814b03ba179407e859104723992132c01f2a26161c732410b986a1a5c69792371d160e8c2ab920f01fa042c72985030296096623591fe84a70b6413c913e848b07147b142398dea0ef2116c31309a107de11682d903ed08b675682d31d5d087e1698d26824304842034215821a11c43738253053a12420d6ce7505b240ea013c3ff04f2009c818419f84f2114a057c14b028a208200dc53b017a03dc34386810d0618ac310862d06460c9410a824b024e007c2e9856b00360f6c07f81ad03561d64136401b803601948c080af0522067a10ac0f7064a0c8c341853b042a007c0fa80bb01fe0f6a10ac75b0eaa1a0434182290a7603dc15e86870c4219ac0e282150ad6400c8118239048a3fbc73980712d41085619182b3032209fc801902320820de4175821f065a200c1979213255a0f2c0a78343042a3fba07bc22d07c205dc341824b0d0e1a048d780f70416007c2b580af80e22564057422d845a0f6a129c491004e3b52116c17707c2051c0d6c34f02ff4f1c0dd41478096019495693c70d6503fe13294a90d0e1a0416e96eb296e004c00883571c3903de18f8d97088a46ca05dc003095602f409e800b0a921c1415081f5001a0962031c14b027a08b4021c0b513a1002e005800309560384031804280170384031801b0352000c25583690eaa14e43a780190ffa1b4c0d68179032202ec8c0804906ba0d4c07b800b01fe4082031c06504a6018c05e814b0a1e00344268139009646542539583028e05fc12c81b5003600b4b6a8073002e472414d96130326077c192896f054f277408989d4853752dcb808e1505da0c8c0c582f1203109660a5877f0b260b8a0bfc04b02fd094e0318247817a08d60a5821d82ee049a0bfc147232a1d820bad0fd21f21b9487d4129a1b23d9415f914a8213401c80286e5201103860d08069817a14ea001c0690005029e18f82970f7901a6199814b00e201d4053829f0b96049c021c32106d1000e19980650322000c0548047008601a47c98f9126b20bec7ca40698afa01a4170902080d312b4812404380ca000c02381b501521ff402483330afa064402193570b2e4d6403480e1025204220b6c1770ec504a6239816d0fee488c2af82b882130384818831b01ff131480040e19eee0bec7b9406980d23dfc17d8f8280d33fb41708ff0808701247f780471eea0ccc07f80a9008a011c3fe80430da640bc329815f20063bfc11c855f02da2a3c4f187f9019648d4249404380ca02a40844003815e138c276800320760ccc81781a9032215f4057817f00ca0ccc021864505c20ab4434888f192a3e1c9ef8e690cd63e7407086e504b2094c7cd8f8b102e3e02021d10f222e0b847c94003866602bc27684e300ca06440da8043299601a40948003204504a609480ae80d301a4894864f227901a63228643225d000e2be9003043a44a47f0913d00d20ddc2ae82ad02ea219400191ed06690876339824701c1010e05782a709c6167c27680650afa064411a8043222e3f8410e812921a1087611c806906ee0caca36821d0cf20acc3bd913a80870a9c271859f066601940c881290536443c85f8043047a19cc24c874922310a6e323859f0afa094c3a480e1055a19cc43290cb21aa48c42c7423589c613b4032857d032242548418fc1066241a4094c129131103fe0a581450a9208d4382829b01fe02ba199c14b066608d4a20433383ae148c7f783330a4601948114333828e148c81d804b00ca0ccc1298523035213a4a2087fd00e63ec4801837715f90cce27492ac81c3038415643318a420cae1f382ac844b18ec3ff822486431d3c2cf401b8026006c057430b81e62822181c9e9041e275217bc7f114690ba6b5d955e85c702f40e091b085b7106467a42d193a228d46508a1c858b152414d42bb943a279c1898a2d13a2243c50542b58296495a097c65703f61d7a073c12f01cd008601080e68227044c073417b82f6039a0c9c19301cd0ac61cb80e6855f120c07342a98706039a153c34b01cd0a961b680e685470ccc07342a1ae8e039a0dfc1bf01cd0a7e5d680e685374fe4073428b878e039a144d5bb01cd0a1e15380e681a30344073417382e6039a142c92901cd045608a80e684ef)))) (q (q (ReplayFast.packedGroup 6 0x1a5c0fb81910b0a018472e80a703ca041401f8e4d035605cc2438ea8814f19c40cc4061806a01840998104811f00ac7f480850d2e07dc09e819101d207a471d8a891e290216047808b014e06b4032808f0116029c0c88084814f13a429d808f01764f140cf408f811e007c05d82f4811f13b42be83f10835022e0d48002810b438c87282c91f1101e624a85871dba437411d90a080d301a400181b9036601e4042831d0202022c00f808f0ea60dfc2b5408f95c6314c16a408b800606e41ec81bf03e60a8a03cc003037201e4045808f027a0aa2047c00303720f6400f808f15c64d5c9e4856b05aa09543a88e7c811708cc00181b3029a06e41ec83df2942532c40d88412aca1edc0f691c90c4a4e4c00f810900320cf42c3824880f3000c0dc83d907be06cc005808b029606fc151935715c611f4a8d8053052e064c0b082bb0aa21e7401980788117000c0dc83d907be06cc00f802b2c2604f4045808f014e2b8ca6594c50eba47ec03b40a7a65a4d5c2b5408f89c20f02045c7510ad647e49c98621108203d2042c00303720f7c0d9802707b61d6c3ac81bf24ba0a940ea961280d301a4001812d0466005c0a081b903663eec00f83df0b0e01acb0991fb003101a6001800b037201a409e83df016e10cc04780cc80d3021400f814b00d2021400f853b000606cc0dc80230296002c0df803307be009c2a88549108a0a440b0842b01ba0a9a042c0030372010e2be800b076a0f641ef971d08f2022a001c0030152010c042942f0e9e076c1cc4085800604f4053871f00ca002c064808501ca00ac02781930e76105c19289890c710216021812d000601940da812b035e021400580f7062a032c08181292db22ad2094c31502520c4422d83c3158a0ba45558aa5283607bc54f4129906645cc3b98ac482072ab455e846102e1032e0658bc517da1c344ad40cb8196457ca6b40f793a228741ba8a348193010c096800b016e10cc06480cd93ce03348bb8b14819b123c54840c98016013c047c08f03260612053c00303b6007c271856a8007029c25580032789029e29d80bb003e010c053874f0ad5029e29d80bb003e15ac03281b5008614ec05d801f022e0444006836905aa087c28785e5087e56a2021c043014e138c05ac06b003d029e021801f278a01ae82285851f75010e00181a10956235a005c0b50086058c177800b00d600ac0328085003e033409e84e909c613b407b842308420c7ca1a82b3014e0bfc2208ddc814f032407486c31e3e161405385831dea483482940f782ee01ac06684ed09c613a4005801f0086058c0328d970632040c07b81a901e60d8479d40f780d601940b18d970632040c02180f303223cf479382c91e710336066806b235e002c9e2804301e63cec1698f3c819b058c035806500160fc406680f70e1502d60218163001601ac015806502a6080c144953d284e4f3c58b8261017a108c29d80e90d8613a418f94350566029c058c47307d5029e4a881d11e423c7c78e8f11124e31da021c00b0056029c14480bd0085029e0bb806b02c6002c0158065014e098c2228319039656e41fb80b1027a02d436689d2814f029c22281cb07ee05dcadc8163063201ac005802b00ca02c409e80428163094429d9745028e1acc8d780bd0a4a049c36e96d70cba174c38288bf27a60bb2053c17702c6029c105831e814f029c370800b00d628c401589d3016a04f4081823f278a0912053c00b0dc205dc0358a3100560a3405a813d278a04a2045ca3113b627a44ec82f9041101ae1f08177011601ac005817e813f1bcc3b2408b87c20992035c08b00d605dc1f0875f037606e406893c707b501ae1f0874b037606e4068806a80c7018c04f408b89c21a14005970903c5002e005817701c101ae0bb834e80c70c9c131400b827a002c1f0827a8017091c05d8003095601940c78177050a05b43b2971303421cdc05885cb27be0a7c0d4800b065250d423980e90d860fac03581d11e3a3c8478d82df1de1002e123800b0152019400184ab02ee06842e5829f02f21da40d480bb02c65c4c0b6873727be094414284232382072c081806307fa10b4053836501160802005c2470016063e00184ab029605142a4818f261e0a840d492ce8017002c123c3e1048d016626d8058852302f402a81390a1e06c43814247848e06e40dd80d10a750a364e989cb08f6568a13dc53b05ea09960dd80d1037106b67b7901505be4042067c0cf07be32fc2749196833f404c1699014829f067c0d640cf997e053c1ef8216815f14ec05e82f30772064400f80af25ae011c9ad9409003a585c81188c1053a1c42066c65703f605dc3af40c9819e099406680c91575099606780cd1691008e1fd802284bb0bcc00f42598c5a13d414c424f817a093c0d0816b84b21d6c1ed920f02d6305a12cc0bb0165093e1b480270956090600180b2844b152c0d8417f8ec61d94aa4817f00ed046e08d82790929085e0dd804b255908065898a91122a2bca0f4c1d12c7504c621e8129838a0802091c45f067204c4232411d9ca20b4c727411b9cc20bec731410f89f213ec09b84b90059042e0a584b081fb14e415b8b6c81730c941498322800339dc16c80012079024602a812311825bd2000c00100be121423a400181221d3c829805f090a1d6c263971f0eaa15f4907816b2e82) (q (ReplayFast.packedGroup 6 0x14600e804900820df400d805b02f6025c02e843d062a017c0fa805080bf007c0e286cd1da9017612e8097062a015e00e804900820df40fa805b00a3093c32c81d70d421a1c14a832301fe0c92020c31d00ba025c00e801b0092016c02880770a32146c02080570a1e30c402f405d8036016c02e89b706260c74268843c80bf30bc768828b07c9017602d800d003a006c024805100ee146428d804100ae143c04c8c1305160972020c077064a01040fb405780ee075c677842700ae025c18e8e7480af0574075831d023a0b647cc405180b6012400e805100ee146428d805703ae01741918325074e019a02ec0570092007402880770a36146402d81f707ea062c18440578092007402880770a1e146c28c805b017a017c24f8d7b03ee0fd433282ab0611014602d80490036007405e837d02f608a4028810b003e017c02e868700ae0bf4134810d0312120428d850f1876199404d806c80af0b9c02b80ef11ba09a418b8313141e248c50f405f86460c94691806680a3016c0e7817b00920df402d801b003a017c00f805d0d0e014413482fd05ce3784b75821880bb05ec02e405f82f601241be805b003600742cf805100bb1a849cf86590429014634382190d0e18840bd81d72dd601b46f092f30136014417e405b827a02f411a801b04ba0882029c0bd0341012600d804880a30b9c22487d4809304f4059401b827a014400e80492806014c03b865b27721a8410c801b00ed0126028804900a7206c06794b68093014400e805300b6012403b865b27721a8400d82e680b70074028817b00ee0126024806501164ab2029c00b06460bf4042810c80a30074028805301760194045801f00b601cc3439739285604f40bd93d30d424e7c8d7822f008a2cf40fd85fb00160bac00c835d04fe160c185897d0786408a02dc05300a2002c02d808505fa04f40bd91af05cd016e0298051003a04f402d801b273d016e09e91af027a05ec0058325011602e41ea835680af0b9c22482e5080a09ac8d6844e80a7014409e801d07b604f41be80530b3e0e62029c13d017a014c3ad83d90eb206ac0d081f112b25baa029c13d0cb21a84343801b00d9014609e801d00a2022c032821706d1014609e831d209a0c740c892df1cea40ec3a882cf04a501061fa8308803b04f400e403b817a087200ec03b003a001cb54802680770074003920f00764f14aa49513003e046c03c858705f609e4766403b800e093a00ec0072e3e052c05e816b024d001e1bf800710ce00449dd814b0a46483c00e81d703ba35cca5c810103b10076a56850f10ce00449dd8523241e4d7414584a7002e4722003c01d0a46483c003803b2a92544c00f807904f2115c11e83491d2100ee907852326ba3a2428d85190a1e02f40a5803f06ae00ec05c8cef06b218841fd8040807f0c9401dc467024d001e287801d000e075c33380571036084c5a381370d1e00ec0a5828b117a357201dc01f0076002c17982208077544c58182ef0a46483c19180b900de1004216803b0222033c07882208077143c2b681b3032e06dc542401d8a32007401d8523241e3af4a57803f03ae015ca5c8101095e07645819513003e246c17981b312f500fe01d94af0a1e148c242805f241e0fb49ae90630556096c140803f12160b9c020c14b1b3e3784253403fa0c6112c64e89ea8077483c29183ed0c42199c331836f26ba418c173826d05fa05dc3ae401d803a188c9dd868b002e1b6a00ec867002200749dd814b241e148c1f684a7021e090c6cf402f88420f74160400f878a128a004c00f010a002401f84db00b601440c890bb00ba43da007c085001200fc26d805b00a200ec0c8800f0d1622cc03086e521e2017485a400f8012003c8fc807f00d1003e0118111025a045c0428009007e136c02d803b096a01041ef875105521d5c03186b10d865ad400782730326441c017859d0bca06ac03d82e701f900be04286970bb616440d98703005e014c7f490630c8e070a031c03f001212d4088812d022e1a5c01d966100c616440344041804604440968117010a1a5c0dc87e10b220104b308063a03258043fa4061a1de017485940418d62547c020800f0bc9016e9ab80810d264e4c6fa933880a30214736403f8a7600ee042813d007609e4609403b810a04f401d8519000200240d3920f0a361a5c0288c211c7609b401f881b0d4a515201fc08500163fa41559063050600fa028c13d04f100fe4ea8acb15ae077cb5d825e807704f404e40358b0e08e2004c009010a1a5c0fb8077006a045c01d803f07be0b1c3ab881b03563fa4831810715e500fe0118017029604f403b81fd03721bcc02a87610efe1cdc2c981c10bca02fc06084fd08aa1b6c333865f05ce0aac05880628077021434b81f7027a00ec0dc86f3091500ee042869700ee07dc09e80092e26052c01d94c51fd200d40c882c700fa021c73488b302ea2a24736403580125c4c0a5857d010a1a5c0fb8077032200d41ef881b1fd2191c1568869111e00fc83182af0b96049a01fd3af0ce2440a01ac0850d2e07dc09e809e8013021434b80770012206c06781d68013007c34b80851fd2002483182551d5a16142c18e5d241a3ad2004cfe90056021434b81f700ee06440478273007e3ab401a81050ff20ec405180a10012016c78a80511ea900fe323801f010a) (ReplayFast.packedGroup 6 0x232c41d820f1ab227ba021c04522ca010a023c6e31aca10544fd4045946a06741c54043827a00ec51a82cd008500e609e8039145e0bac518403994621b340e2803b2c36231c3d4852f09ee170c02288c30ece114400d8501008e10640f584192c36232c41d88c30f8e03e416d820f07165bdc0e4816f00721b02023ca31008e012401582eb139d012617589ba808f28c401d961b11921fb4b864045838a586c36688c70f5214d2021c9cf05ae020a01dc007143900de05e803c8063081451a402f88a20b42014c0e522ad00860728416802b07e400a401d81ca0842005c00b03bd006e2208433143d001e0bb800707ae002c000813d004a0c1c002800b02ee08ac00383dd003605747be801b000a002c00383dd02ee08ac000813d0246009200dc005000e000400d930505421d3426d81ec803700142a48177028a001c1ee80010456002c0688b85058a1d3402c4007800a05dc0be800502ee0074028822b0016001c0688020800f014408c801b001650fc0bb800700a10086b0b857b0399007629d80050075006e00281770016006c39d816d0ebe04bc00e8025027a00bc13e818d0df61c7200ec00502ee006c39d816d025e08ac005801d005e02cc350868503ea0574118401d82ee006c39d816d09c2092a00dc01b00a205dc0aa401b80160f340288119000a002c2408177045600dc01080ec800b052c00f8111000a002c0a5801d031201441eb801a803b0014028816902ee3eea002c01d000a050c5e84005800a050c00e8a34800b5ac40a580050056050c562801d88822494002844103c200460b280688007000c0dc400582961724008801d00860004002807f030e4b0c26d8462800b004400e80430052012c0024029829617242e988d9006215c43ab8028808700440a58043002200140a5849d0222073200ec011000a052c00e94090902011c024401d803a01140298011000a052c02a81190446585c8fc91fb0d3a1d8202ac01d00a6004414380050296007c0a18001091a0124b0b835b23f24ff434e839515c616a41964053802200140a5813b02a204fc0c39409009704440784045803a0044002814b008a04ec09f835f030e010c0ac4045803a0044002814b008a120424680ed079a0462022c045032e0d7c0ac40458296010a00ec011000a052c00e815d008a012c008814b00fe014a00ec0050b92015441181d300ae04640cb801d0001015e0088075002a02aa02ac04b0022052c37e8053a3f218b4310871c809700440a5805300aa1bf48fc91fb009612f202ac011000a052c2e4882303a60114008814b2a26007609e801c80a70044002814b02ba012403f84c32a2647e4025c69d02221d72024c14b008b065c021c4e327890046008814b003e0444035401182960624008811100360012018c14b079900760a587c88037052c0d14011873600640a5801f022231b2002c14311390006008800500ca000402580ad00e20a8c00f856b0ea20072000c001000a0da2008c0050002053a002c043000202cc0028026801b0f3c006400580860014008817707ae00c2008c3b5000a010c00f801b008a314ca8984bb0a7612f4aa486210a3600442538d7b07c625740d8401b80920eec00d404985e60092022c01f05e60122021c005003e069c25d853b0c5a006c021400d85fa1322002c00101c21d4402983d907be4d5c08b800d02ee12ac120814b0a7601141618055004e146c287884d000a06cc422816080ab077c4f3405381c21d44255824100020ed402280270a76483c08b800d02ee12ac120814b0082146c287804900a6001603f88670009014e0a5859d041a02440cb4049887a290c4978a36800b052c03f85910562100446780b9000901160a58259003614ea01ac30313b900063ad800100ca00d41bf8044806b1d4c3ad824b003e15ac3a9875b0002092c03283d90eb206ac0f889592dd60f6a000c75b0ea602cc01a817b0002042c00f971f061e025409840018ea61d6c0bd8227112214ec00d803501661d640bd8001293211fcb7580550092025421e8a470d9a3e942b0915480933bac7748e550ac20cb201ac049003e22441798034809314ec3ad8052806b009400d89ae80630624000402989c60002003cfbb205a06547be40018002000c05940018062000400383f304f20b648a04007800e04840068236800f310c13c8e188003012401881211f7600d42c3801f0296167c2ce93050a9e075c16e81390002001c8ca8011241e219c01483d11dbd00a613c90a31e46437c32682830681001e01a85870242001c01440359dda09e48a84029806a09e47758e931caa00a41034035a29e428c7918fa10506081a003d1ff000e483c01a827921be08e48a740359dd600d47534049806204840068fbb024a4f1c0cd83f3188608dc3ae4031806212ac7dd85850092007a018c0310092007c1be82ca80a3002c11040498ab6167a018c6f9008a5bac7dd8031054202d2018d3d90cb2055cb7585190a1e52a434b800d29065274b8f81a7029606342a4828b0f36185439d8c43195a51246c98c7911620ddc01886c9143209d457d40458a7611fc05e81a12e3d005600a8045022901060de851b0362057c214843f04e1007620f801e803704f400d805b00821a5c028801d0092017c02e837d059a0bcc00f81f500ae0c4c50d405f813201764db822d0879))) (q (ReplayFast.packedGroup 5 0x14ec093803d0046001c0c196bd002613bc1c286970f5a4d2418b8017052e264407a8d4915fa02dc3648df922b1005e80781a51cd9004e00280d9023e05240c181e701aa036c21580e50a7600f40de8007044a139c3b085930bca099c27f86230952318c033808880230014001807d018e049c01e8023000e0ed43ad875100ee00440fa8c3701ea0c5c05b80f30f5500460028189091a0e4c1c686fd0ace030a007c07f001e036408f8148801f000c002807f01ca000429d84db024e002c011800f0eae004400992c30f92057a009c003000a002c0de80e503da164462a80288023000c002807f01ca14ec270803d001606f40118007002612046f08da7003a12cc2c885e5004200fc00880d2801f001400180010d8601fc26180e50a7613840058025007a06f4011800702321d8408f92c3096616442f292210022003c02683251c6d003e001800b005a144413781ff0051000600180050016008c09e804104420004007802729320f6a007c003001600544de400180060254000800b25ae003c0598c38801300248bb80028013000c00b80070012000c00380f30055002601e812d017a14ec07d904d062e002419180a526261cfa00bc00301e645dc21e8007002e00ae5e8800310ba45fa00bc12d002e0814183400f8006025473786b7015d000e0038a1d000600ac012800f009e037c08989f6801f2744007883322f2562c51a8031002e149a007c00f05b500ae0158a2d005e285c1028a35006a274461d8a0b082a09da01ac02f142e081451a89e7079224ba017c02b145a000c514842f005e21444e885f312060e745058833106a1c6c8bc87c7039204ac0ec88f8805f059c1b8802f146a0efc0158a2d284a0c1400f841529aa282a017c191002e04b44318a30805700aca7f87c7106a10c44f3402b93a2050451a81bd000628a417b95dd071627dc0b3806703de285a00dd1a100cd004635586da800700dc001803b005e003e18989e6800700ec228801b0056003c01d80031a4627e41868011150a038c61d8a18801f000c0088a8500762834007830d060227e40338a06801f001401d80030f62003c419801f22f2490c0f08a1902ca1cec982402b800600ec0158c63041e00d40338263008e0f1414740358d4e09dc4f6402b937e004606b802a800700d451a80390006064c4df4003946a00d400189ad00220e2a001c03b083200ec366838b1aca312c0b283b5000626ba01cc03b041e27da01ac03b146a1144021804500725aec6258034808b00ec02186a7146a011465589ec808b00ec1078a348073010c51a803b08a200e4178963122d500e6021803b146a00e40c096312c36) (q (ReplayFast.packedGroup 3 0x52400740138006007c0e3833d1cae3edc7d78257011a024c24c4011800a002400680e5024e00443a882c707310046001800900160004012800d026a4b5c0098e570022000c00580152a81004e0018005001a002c000802501ca14ec0938007038e167caae80e70e9e093421481b1018e031436f800280234aec001400d8006002c006801528790036001800b00020094003800d001f000c361821b064a1332006c003001e002c000802501ca06f401180070856079c06c811f029200440098189003600341918016803706f400d4013800a000c07281bd00160004007842b03ce036406d811f0292004403e80d5004a) (ReplayFast.packedGroup 1 0x30012002c000853b004a003400884e302b60014001800b0002009400680e50a76138c26d84e1024e001c3ab87510032004c25a80330aa2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37069 : (runProg 6 (evenMask 217) (s37069,get4 s37069 0) p37069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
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
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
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
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h44 h56 h62 h64 h72 h79 h80 h84 h103 h104 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s37069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R (R Z7413 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z905,(R Z4816 u72 72),Z905,Z905⟩,⟨(R u93 Z1491 93),Z5939,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z6594,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3763,Z7512,(R u65 Z130 65)⟩,⟨Z1111,(R (R Z5045 u62 62) u126 126),Z1111,Z1111⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6110 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z6794,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4128 u84 84),Z7658,(R (R Z349 u72 72) u103 103)⟩,⟨(R u56 Z1210 56),(R Z5364 u84 84),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1924,Z6276,Z1924,Z1924⟩,⟨(R u113 Z2934 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,(R (R Z4583 u62 62) u126 126),Z554,Z554⟩,⟨Z1380,Z5598,Z1380,Z1380⟩,⟨(R u44 Z2192 44),Z6428,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3257,Z7206,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3582,(R (R Z7434 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z959,(R Z4859 u72 72),Z959,Z959⟩,⟨(R u93 Z1527 93),Z5984,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z6680,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z165,Z3842,Z7555,Z165⟩,⟨Z1138,Z5120,Z1138,Z1138⟩,⟨Z1759,Z6154,Z1759,Z1759⟩,⟨(R (R Z2677 u84 84) u120 120),Z6814,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4262 u84 84),Z7723,(R u65 Z440 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z5417 u62 62) u84 84) u126 126),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1968,(R (R Z6308 u16 16) u80 80),Z1968,Z1968⟩,⟨Z3018,Z7022,Z3018,Z3018⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4702 u62 62) u126 126),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1402,Z5654,Z1402,Z1402⟩,⟨(R Z2240 u108 108),Z6460,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3324,(R Z7282 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R (R Z7458 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z995,(R Z4940 u84 84),Z995,Z995⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6024,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2523 49),(R Z6730 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,Z7582,(R u65 Z233 65)⟩,⟨Z1169,(R (R Z5181 u62 62) u126 126),Z1169,Z1169⟩,⟨Z1815,Z6190,Z1815,Z1815⟩,⟨(R Z2783 u120 120),Z6835,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z492,Z4322,(R Z7786 u64 64),Z492⟩,⟨Z1321,Z5464,Z1321,Z1321⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨Z3042,(R (R Z7078 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4750 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1421,(R (R Z5707 u62 62) u126 126),Z1421,Z1421⟩,⟨(R (R u44 Z2268 44) u60 60),Z6510,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3392,Z7311,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),Z4991,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1641,Z6062,Z1641,Z1641⟩,⟨(R u113 Z2555 113),Z6769,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z293,(R (R (R Z4044 u62 62) u72 72) u126 126),Z7628,Z293⟩,⟨Z1193,(R Z5333 u84 84),Z1193,Z1193⟩,⟨(R u104 Z1850 104),(R Z6232 u64 64),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6874,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z510,(R (R Z4462 u62 62) u126 126),Z510,Z510⟩,⟨Z1350,Z5537,Z1350,Z1350⟩,⟨(R u44 Z2152 44),Z6386,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7133,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z4790 u72 72) u84 84),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u124 Z1458 124),(R (R Z5781 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2325 109),Z6554,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3454,Z7364,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3527,(R (R Z7419 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z926,(R Z4831 u72 72),Z926,Z926⟩,⟨(R u93 Z1495 93),Z5960,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R Z6600 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z147,Z3793,Z7518,Z147⟩,⟨Z1118,(R Z5074 u84 84),Z1118,Z1118⟩,⟨Z1729,Z6118,Z1729,Z1729⟩,⟨(R u113 Z2612 113),Z6800,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z354,Z4138,(R Z7684 u64 64),Z354⟩,⟨(R u56 Z1214 56),(R Z5373 u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1943,Z6284,Z1943,Z1943⟩,⟨(R (R Z2967 u60 60) u62 62),Z6947,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4614 u62 62) u126 126),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1386,(R (R Z5606 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2204,Z6436,Z2204,Z2204⟩,⟨Z3261,Z7227,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R (R Z7440 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z980,(R (R (R Z4874 u62 62) u72 72) u126 126),Z980,Z980⟩,⟨(R u93 Z1532 93),Z5992,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),Z6696,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z182,Z3848,(R Z7565 u64 64),Z182⟩,⟨Z1143,Z5133,Z1143,Z1143⟩,⟨Z1763,Z6162,Z1763,Z1763⟩,⟨(R u113 Z2713 113),Z6818,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,(R Z4274 u84 84),Z7735,Z455⟩,⟨(R u29 Z1255 29),(R (R Z5429 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1990 39),(R (R Z6316 u16 16) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R Z3024 u60 60),Z7049,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z593,(R (R Z4731 u62 62) u126 126),Z593,Z593⟩,⟨Z1407,(R (R Z5661 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u44 Z2246 44),Z6476,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3335,(R (R Z7294 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R (R Z7475 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z999,(R Z4947 u84 84),Z999,Z999⟩,⟨(R u93 Z1590 93),Z6034,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),Z6742,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z261,Z3885,(R Z7587 u64 64),Z261⟩,⟨Z1173,(R Z5314 u84 84),Z1173,Z1173⟩,⟨Z1821,Z6198,Z1821,Z1821⟩,⟨Z2787,Z6844,Z2787,Z2787⟩⟩,⟨⟨Z498,Z4345,(R Z7796 u64 64),Z498⟩,⟨Z1328,(R (R Z5479 u62 62) u126 126),Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z6354,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3079 124),Z7083,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4755 u72 72),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1430,(R (R Z5736 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u109 Z2313 109),Z6520,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3399,Z7326,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3730,Z7492,(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),(R (R Z5000 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1653 u80 80),Z6080,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2574,(R (R Z6779 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z297 u72 72),(R Z4058 u84 84),Z7641,(R Z297 u72 72)⟩,⟨Z1198,(R Z5341 u84 84),Z1198,Z1198⟩,⟨(R u104 Z1857 104),Z6240,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u56 Z2847 56),(R Z6880 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u15 Z519 15),Z4490,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1356,Z5550,Z1356,Z1356⟩,⟨Z2172,Z6394,Z2172,Z2172⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7187 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4798 u72 72) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1474 29),(R (R Z5805 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),Z6562,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3463,(R (R Z7399 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3538,(R (R Z7424 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z931 u84 84),(R Z4840 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1499 93),Z5968,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6660,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z157,Z3800,Z7526,Z157⟩,⟨Z1124,(R (R (R Z5086 u62 62) u84 84) u126 126),Z1124,Z1124⟩,⟨Z1736,Z6126,Z1736,Z1736⟩,⟨(R u113 Z2616 113),Z6804,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4182 u62 62) u126 126),Z7692,(R (R Z375 u16 16) u40 40)⟩,⟨Z1218,(R Z5381 u84 84),Z1218,Z1218⟩,⟨(R u104 Z1954 104),(R (R Z6294 u16 16) u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2972 u60 60) u62 62),Z6966,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z565,Z4652,Z565,Z565⟩,⟨Z1391,Z5616,Z1391,Z1391⟩,⟨Z2230,Z6444,Z2230,Z2230⟩,⟨Z3300,Z7238,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R (R Z7447 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z985 u84 84),(R (R (R Z4892 u62 62) u72 72) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1555 29),Z6008,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6704,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3855,Z7572,(R Z191 u84 84)⟩,⟨Z1147,Z5143,Z1147,Z1147⟩,⟨Z1789,(R (R Z6174 u16 16) u80 80),Z1789,Z1789⟩,⟨Z2734,Z6824,Z2734,Z2734⟩⟩,⟨⟨Z475,(R Z4288 u84 84),(R Z7740 u64 64),Z475⟩,⟨(R u93 Z1292 93),Z5436,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R Z6332 u16 16) u80 80),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨(R u124 Z3030 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4737 u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1411,Z5671,Z1411,Z1411⟩,⟨(R u44 Z2253 44),Z6486,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3352,(R (R Z7298 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R (R Z7480 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1003,(R (R Z4964 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1606,(R (R Z6044 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z6758,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z270,(R (R Z3988 u72 72) u84 84),Z7599,Z270⟩,⟨Z1180,(R Z5321 u84 84),Z1180,Z1180⟩,⟨Z1828,Z6216,Z1828,Z1828⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6850,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z502,Z4381,(R Z7842 u64 64),Z502⟩,⟨Z1336,(R (R Z5501 u62 62) u126 126),Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z6362,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3085 124),Z7103,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4766 u62 62) u72 72) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1442,(R (R Z5752 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u109 Z2317 109),(R Z6530 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3413,Z7334,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3738,(R Z7500 u64 64),(R u65 Z116 65)⟩,⟨Z1091,Z5015,Z1091,Z1091⟩,⟨(R Z1657 u80 80),Z6088,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2578 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4083,Z7648,(R u15 Z308 15)⟩,⟨Z1202,(R Z5346 u84 84),Z1202,Z1202⟩,⟨Z1871,Z6248,Z1871,Z1871⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),Z6912,(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨Z528,(R (R Z4508 u62 62) u126 126),Z528,Z528⟩,⟨Z1360,Z5576,Z1360,Z1360⟩,⟨(R Z2183 u108 108),Z6404,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3211,(R (R Z7191 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4802 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5842,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2336 45),Z6578,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3488,(R (R Z7405 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R (R Z7430 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z936,(R Z4848 u72 72),Z936,Z936⟩,⟨(R u29 Z1503 29),Z5976,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2496 49),(R Z6670 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z161,Z3827,Z7535,Z161⟩,⟨Z1134,Z5096,Z1134,Z1134⟩,⟨Z1751,Z6136,Z1751,Z1751⟩,⟨(R u56 Z2647 56),Z6808,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4254 u84 84),Z7702,(R (R Z379 u16 16) u40 40)⟩,⟨Z1229,(R Z5402 u84 84),Z1229,Z1229⟩,⟨(R u104 Z1962 104),(R (R Z6302 u16 16) u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u124 Z2987 124),Z6980,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z573,(R (R Z4686 u62 62) u126 126),Z573,Z573⟩,⟨Z1395,Z5637,Z1395,Z1395⟩,⟨(R Z2236 u108 108),Z6452,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3318,Z7259,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨Z991,Z4909,Z991,Z991⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6016,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2518 113),Z6718,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,Z7576,(R u1 Z195 1)⟩,⟨Z1158,(R (R Z5155 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1811,Z6182,Z1811,Z1811⟩,⟨Z2770,Z6829,Z2770,Z2770⟩⟩,⟨⟨Z486,(R Z4310 u84 84),(R Z7767 u64 64),Z486⟩,⟨Z1307,Z5443,Z1307,Z1307⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R Z6340 u16 16) u80 80),(R (R u104 (R Z2077 u103 103) 104) u120 120),(R (R u104 (R Z2077 u103 103) 104) u120 120)⟩,⟨(R u124 Z3034 124),(R (R Z7072 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4741 u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1415,Z5693,Z1415,Z1415⟩,⟨(R (R u44 Z2263 44) u60 60),Z6494,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3366,(R (R Z7305 u16 16) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨Z88,Z3680,(R (R Z7484 u16 16) u80 80),Z88⟩,⟨Z1007,Z4979,Z1007,Z1007⟩,⟨(R (R Z1630 u16 16) u64 64),Z6054,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6765,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z283,(R Z4016 u72 72),Z7618,Z283⟩,⟨Z1184,(R Z5327 u84 84),Z1184,Z1184⟩,⟨(R u44 Z1838 44),Z6224,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2831,Z6869,Z2831,Z2831⟩⟩,⟨⟨Z506,(R (R Z4415 u62 62) u126 126),Z506,Z506⟩,⟨Z1345,Z5522,Z1345,Z1345⟩,⟨(R u44 Z2138 44),Z6378,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u124 Z3093 124),Z7113,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z722,(R (R Z4786 u72 72) u84 84),Z722,Z722⟩,⟨(R u124 Z1449 124),Z5768,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2321 109),Z6546,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3430,Z7347,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,Z7506,(R u65 Z126 65)⟩,⟨Z1105,Z5036,Z1105,Z1105⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6098 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z4115 u62 62) u126 126),Z7654,(R u39 (R u15 Z318 15) 39)⟩,⟨Z1206,(R Z5353 u84 84),Z1206,Z1206⟩,⟨(R u109 Z1905 109),Z6258,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2921 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z542,(R (R Z4548 u62 62) u126 126),Z542,Z542⟩,⟨Z1369,Z5587,Z1369,Z1369⟩,⟨Z2187,Z6412,Z2187,Z2187⟩,⟨(R Z3237 u47 47),(R (R Z7199 u16 16) u80 80),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z894,(R Z4812 u72 72),Z894,Z894⟩,⟨(R u93 Z1487 93),(R (R Z5862 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),Z6586,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3495,(R (R Z7409 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R (R Z7414 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z906,(R Z4819 u72 72),Z906,Z906⟩,⟨(R u93 Z1492 93),Z5954,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z6595,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z139,Z3764,Z7513,Z139⟩,⟨Z1114,(R (R Z5049 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6112 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z6795,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4130,(R Z7659 u64 64),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u56 Z1211 56),(R Z5368 u84 84),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1931,Z6278,Z1931,Z1931⟩,⟨(R u113 Z2939 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z558,(R (R Z4584 u62 62) u126 126),Z558,Z558⟩,⟨Z1381,Z5601,Z1381,Z1381⟩,⟨(R u44 Z2197 44),Z6430,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3258,Z7209,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R (R Z7435 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z960,(R Z4861 u72 72),Z960,Z960⟩,⟨(R u93 Z1528 93),Z5986,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z6690,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z166,Z3843,(R Z7556 u64 64),Z166⟩,⟨Z1139,Z5122,Z1139,Z1139⟩,⟨Z1760,Z6155,Z1760,Z1760⟩,⟨Z2681,Z6815,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z441 65),(R Z4265 u84 84),(R Z7726 u64 64),(R u65 Z441 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5418,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1969,(R (R Z6310 u16 16) u80 80),Z1969,Z1969⟩,⟨(R Z3020 u60 60),(R Z7026 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4703 u62 62) u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1403,Z5656,Z1403,Z1403⟩,⟨Z2241,Z6470,Z2241,Z2241⟩,⟨Z3326,(R Z7286 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R (R Z7459 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z996,(R Z4941 u84 84),Z996,Z996⟩,⟨(R u93 Z1580 93),(R Z6026 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,Z7583,(R u65 Z239 65)⟩,⟨Z1170,(R (R Z5185 u62 62) u126 126),Z1170,Z1170⟩,⟨(R Z1817 u103 103),Z6192,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6836,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z495,Z4326,Z7787,Z495⟩,⟨Z1322,Z5466,Z1322,Z1322⟩,⟨Z2083,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2083,Z2083⟩,⟨Z3043,(R (R Z7079 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z671,(R (R Z4752 u72 72) u84 84),Z671,Z671⟩,⟨Z1424,(R (R Z5715 u62 62) u126 126),Z1424,Z1424⟩,⟨(R u45 Z2299 45),Z6512,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3393,Z7314,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3725,Z7489,(R u1 Z99 1)⟩,⟨(R u29 Z1056 29),Z4995,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1643,Z6066,Z1643,Z1643⟩,⟨(R u113 Z2556 113),Z6773,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4047 u72 72),Z7633,(R Z294 u72 72)⟩,⟨Z1195,(R Z5335 u84 84),Z1195,Z1195⟩,⟨(R u104 Z1851 104),(R (R Z6234 u16 16) u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6875,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z511,(R (R Z4463 u62 62) u126 126),Z511,Z511⟩,⟨Z1353,(R (R Z5540 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2156,Z6388,Z2156,Z2156⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7141,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R Z4792 u72 72) u84 84),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R Z1460 u84 84),(R (R Z5788 u62 62) u126 126),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2326 109),Z6556,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,(R Z7369 u64 64),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3528,(R (R Z7421 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z927,(R (R (R Z4836 u62 62) u72 72) u126 126),Z927,Z927⟩,⟨(R u93 Z1496 93),Z5962,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),Z6654,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z148,Z3794,Z7519,Z148⟩,⟨Z1119,(R Z5075 u84 84),Z1119,Z1119⟩,⟨Z1733,Z6120,Z1733,Z1733⟩,⟨(R u113 Z2613 113),Z6801,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z356,Z4151,(R Z7686 u64 64),Z356⟩,⟨Z1215,(R Z5375 u84 84),Z1215,Z1215⟩,⟨(R Z1946 u40 40),Z6286,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2968 u60 60) u62 62),Z6954,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z562,(R (R Z4615 u62 62) u126 126),Z562,Z562⟩,⟨Z1388,Z5610,Z1388,Z1388⟩,⟨Z2205,Z6438,Z2205,Z2205⟩,⟨Z3263,Z7229,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R (R Z7442 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z981,(R Z4875 u72 72),Z981,Z981⟩,⟨(R u93 Z1534 93),Z5994,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),(R Z6698 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3850,Z7567,(R (R Z188 u72 72) u84 84)⟩,⟨Z1144,(R (R Z5136 u62 62) u126 126),Z1144,Z1144⟩,⟨Z1765,Z6164,Z1765,Z1765⟩,⟨(R u113 Z2719 113),Z6819,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,(R Z4275 u84 84),Z7736,Z459⟩,⟨(R u93 Z1281 93),Z5430,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1993 39),(R (R Z6326 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z3026 124),(R (R Z7053 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z594,(R (R Z4732 u62 62) u126 126),Z594,Z594⟩,⟨Z1408,Z5662,Z1408,Z1408⟩,⟨(R u44 Z2247 44),Z6478,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3337,(R (R Z7295 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R (R Z7477 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1000,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1000,Z1000⟩,⟨(R u93 Z1592 93),Z6036,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z262,Z3886,Z7588,Z262⟩,⟨Z1175,(R Z5316 u84 84),Z1175,Z1175⟩,⟨Z1822,Z6200,Z1822,Z1822⟩,⟨(R u56 Z2789 56),Z6845,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z499,(R (R Z4362 u62 62) u126 126),Z7833,Z499⟩,⟨Z1330,Z5489,Z1330,Z1330⟩,⟨(R u109 Z2115 109),Z6356,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3080 124),(R Z7094 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4756 u72 72),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R Z1437 u60 60),Z5737,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2314 109),Z6524,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3403,Z7329,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3732,Z7495,(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),Z5003,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1654,Z6082,Z1654,Z1654⟩,⟨Z2575,(R (R Z6780 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z298,Z4062,(R Z7642 u64 64),Z298⟩,⟨Z1199,(R Z5342 u84 84),Z1199,Z1199⟩,⟨Z1860,Z6242,Z1860,Z1860⟩,⟨(R u56 Z2853 56),(R Z6882 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z522,Z4492,Z522,Z522⟩,⟨Z1357,Z5566,Z1357,Z1357⟩,⟨Z2179,Z6396,Z2179,Z2179⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7188 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4799 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1476 29),(R (R Z5809 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2331 45),Z6564,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3464,(R (R Z7400 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R (R Z7425 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z932 u84 84),(R Z4842 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1500,(R (R Z5970 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u49 Z2490 49),Z6664,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z158,Z3813,(R Z7530 u64 64),Z158⟩,⟨Z1128,Z5089,Z1128,Z1128⟩,⟨Z1737,Z6128,Z1737,Z1737⟩,⟨(R u113 Z2617 113),(R Z6805 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z4183 u62 62) u126 126),Z7694,(R Z376 u40 40)⟩,⟨(R u56 Z1219 56),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1956,(R (R Z6296 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u124 Z2975 124),Z6972,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z567,(R (R Z4666 u62 62) u126 126),Z567,Z567⟩,⟨Z1392,Z5618,Z1392,Z1392⟩,⟨Z2231,(R Z6446 u64 64),Z2231,Z2231⟩,⟨(R u124 Z3309 124),Z7239,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R (R Z7449 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z986 u84 84),(R (R (R Z4896 u62 62) u72 72) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6010,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2515 113),(R Z6706 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3856,Z7573,(R (R Z192 u72 72) u84 84)⟩,⟨Z1148,(R (R Z5146 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1799,(R (R Z6176 u16 16) u80 80),Z1799,Z1799⟩,⟨Z2744,Z6826,Z2744,Z2744⟩⟩,⟨⟨Z478,(R Z4292 u84 84),Z7754,Z478⟩,⟨(R u93 Z1293 93),Z5437,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R Z6334 u16 16) u80 80),(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,⟨(R u124 Z3031 124),(R (R Z7069 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4738 u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1412,(R (R Z5678 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u44 Z2255 44),Z6488,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3355,(R (R Z7301 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R (R Z7481 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1004,Z4972,Z1004,Z1004⟩,⟨(R Z1627 u16 16),Z6046,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2532 49),Z6759,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z272,(R Z3992 u72 72),Z7601,Z272⟩,⟨Z1181,(R Z5322 u84 84),Z1181,Z1181⟩,⟨(R u44 Z1832 44),Z6218,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u39 Z2801 39),Z6851,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z503,Z4382,Z7843,Z503⟩,⟨Z1337,(R (R Z5508 u62 62) u126 126),Z1337,Z1337⟩,⟨(R u109 Z2128 109),Z6364,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3087 124),(R Z7106 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4767 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u124 Z1443 124),Z5754,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2318 109),(R Z6532 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,Z7338,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,Z7501,(R u65 Z117 65)⟩,⟨Z1095,(R (R Z5019 u62 62) u126 126),Z1095,Z1095⟩,⟨(R Z1658 u80 80),Z6090,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2579 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4086,Z7649,(R u39 (R u15 Z309 15) 39)⟩,⟨Z1203,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1203,Z1203⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6252,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),Z6920,(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u15 Z531 15),Z4527,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1362,(R (R Z5579 u62 62) u126 126),Z1362,Z1362⟩,⟨(R Z2184 u108 108),Z6406,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7192 u16 16) u80 80),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4803 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1484 93),(R (R Z5845 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z6580,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3489,(R (R Z7406 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R (R Z7431 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z941,(R Z4852 u72 72),Z941,Z941⟩,⟨(R u29 Z1505 29),Z5978,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2498 49),(R Z6672 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z162,Z3829,(R Z7538 u64 64),Z162⟩,⟨Z1135,(R (R Z5100 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1752,Z6146,Z1752,Z1752⟩,⟨(R Z2652 u60 60),Z6809,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4256 u84 84),(R Z7704 u64 64),(R u1 Z408 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z5406 u62 62) u84 84) u126 126),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u104 Z1963 104),(R (R Z6303 u16 16) u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u124 Z2988 124),Z6987,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4687 u62 62) u126 126),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1396,(R (R Z5641 u62 62) u126 126),Z1396,Z1396⟩,⟨(R Z2237 u108 108),Z6454,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3319,Z7260,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R (R Z7455 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z992,Z4916,Z992,Z992⟩,⟨(R u29 Z1566 29),Z6018,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),Z6719,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3868,(R Z7577 u64 64),(R Z218 u13 13)⟩,⟨Z1160,(R (R Z5163 u62 62) u126 126),Z1160,Z1160⟩,⟨(R Z1812 u103 103),Z6184,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2779,Z6830,Z2779,Z2779⟩⟩,⟨⟨Z488,Z4314,Z7783,Z488⟩,⟨Z1309,(R (R Z5452 u62 62) u126 126),Z1309,Z1309⟩,⟨(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R (R Z6342 u16 16) u80 80),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120)⟩,⟨(R u124 Z3035 124),(R (R Z7073 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4744 u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1416,(R (R Z5696 u62 62) u126 126),Z1416,Z1416⟩,⟨(R (R u44 Z2265 44) u60 60),Z6496,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3372,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z1008,Z4980,Z1008,Z1008⟩,⟨(R (R Z1631 u16 16) u64 64),Z6056,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z6766,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z290,(R Z4028 u72 72),Z7620,Z290⟩,⟨Z1187,(R Z5329 u84 84),Z1187,Z1187⟩,⟨(R u104 Z1845 104),Z6226,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6871,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z507,(R (R Z4416 u62 62) u126 126),Z507,Z507⟩,⟨Z1347,Z5526,Z1347,Z1347⟩,⟨(R u44 Z2140 44),Z6380,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 Z3096 124),Z7114,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4787 u72 72) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1451,(R (R Z5772 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u109 Z2322 109),Z6548,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,(R Z7352 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,Z7507,(R u65 Z127 65)⟩,⟨Z1106,(R (R Z5040 u62 62) u126 126),Z1106,Z1106⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6102,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z4116 u62 62) u126 126),Z7655,(R u39 (R u15 Z320 15) 39)⟩,⟨Z1207,(R Z5357 u84 84),Z1207,Z1207⟩,⟨(R u109 Z1906 109),Z6260,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2927 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z546,Z4551,Z546,Z546⟩,⟨Z1370,Z5592,Z1370,Z1370⟩,⟨(R Z2188 u108 108),Z6414,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3242,(R (R Z7200 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z895,(R Z4813 u72 72),Z895,Z895⟩,⟨(R u93 Z1488 93),(R (R Z5868 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),Z6588,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3496,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R (R Z7417 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z907,(R (R (R Z4824 u62 62) u72 72) u126 126),Z907,Z907⟩,⟨(R u93 Z1493 93),Z5956,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6596,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z141,Z3765,Z7516,Z141⟩,⟨Z1116,(R (R Z5056 u62 62) u126 126),Z1116,Z1116⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z6796,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4132,Z7673,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1212,(R (R (R Z5371 u62 62) u84 84) u126 126),Z1212,Z1212⟩,⟨Z1934,Z6280,Z1934,Z1934⟩,⟨Z2942,(R (R Z6944 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z559 u79 79),Z4587,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1382,Z5602,Z1382,Z1382⟩,⟨(R u44 Z2198 44),Z6432,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3259,(R Z7214 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3586,(R (R Z7438 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z962,(R (R (R Z4866 u62 62) u72 72) u126 126),Z962,Z962⟩,⟨(R u93 Z1529 93),Z5988,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z6692,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z167,Z3845,Z7557,Z167⟩,⟨Z1140,(R (R Z5125 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1761,Z6156,Z1761,Z1761⟩,⟨(R u49 Z2682 49),Z6816,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4270 u84 84),Z7728,(R u65 Z447 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5420,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1975,(R (R Z6312 u16 16) u80 80),Z1975,Z1975⟩,⟨(R Z3022 u60 60),Z7027,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4704 u62 62) u126 126),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1404,Z5657,Z1404,Z1404⟩,⟨(R u44 Z2243 44),Z6472,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3327,(R Z7289 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z997,(R Z4942 u84 84),Z997,Z997⟩,⟨(R u93 Z1581 93),(R Z6028 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),Z6735,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3883,Z7584,Z244⟩,⟨Z1171,(R (R Z5192 u62 62) u126 126),Z1171,Z1171⟩,⟨Z1818,Z6194,Z1818,Z1818⟩,⟨(R Z2785 u126 126),(R Z6838 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z496,Z4334,(R Z7793 u64 64),Z496⟩,⟨Z1323,(R (R Z5471 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z6350,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3044,(R (R Z7080 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z4753 u72 72),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1425,(R (R Z5723 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u45 Z2306 45),Z6516,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3395,Z7320,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,Z7490,(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z4996,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1645,Z6068,Z1645,Z1645⟩,⟨(R u113 Z2557 113),Z6774,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4048 u72 72),Z7637,(R Z295 u72 72)⟩,⟨Z1196,(R Z5339 u84 84),Z1196,Z1196⟩,⟨Z1854,(R (R Z6236 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u56 Z2841 56),(R Z6877 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z512,(R (R Z4464 u62 62) u126 126),Z512,Z512⟩,⟨Z1354,Z5544,Z1354,Z1354⟩,⟨Z2170,Z6390,Z2170,Z2170⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7158,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R Z4793 u72 72) u84 84),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1468 29),(R (R Z5800 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),Z6558,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3460,Z7383,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3534,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z14 1)⟩,⟨Z929,(R Z4837 u72 72),Z929,Z929⟩,⟨(R u93 Z1497 93),Z5964,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u104 Z2469 104),Z6656,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z152,Z3797,(R Z7521 u64 64),Z152⟩,⟨Z1121,(R Z5079 u84 84),Z1121,Z1121⟩,⟨Z1734,Z6122,Z1734,Z1734⟩,⟨(R u113 Z2614 113),Z6802,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z359,Z4162,(R Z7687 u64 64),Z359⟩,⟨(R u56 Z1216 56),(R Z5376 u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z1948 u40 40),Z6288,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2969 u60 60) u62 62),Z6959,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4616 u62 62) u126 126),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1389,Z5611,Z1389,Z1389⟩,⟨Z2209,Z6440,Z2209,Z2209⟩,⟨(R u124 Z3296 124),Z7233,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R Z983 u84 84),(R (R (R Z4887 u62 62) u72 72) u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1553,Z5996,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R Z6700 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3852,Z7568,(R Z189 u72 72)⟩,⟨Z1145,Z5139,Z1145,Z1145⟩,⟨(R u39 Z1770 39),(R Z6166 u64 64),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2726 113),Z6820,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z471,(R Z4280 u84 84),Z7737,Z471⟩,⟨(R u93 Z1286 93),Z5432,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1996 39),(R (R Z6328 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3028 124),Z7057,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z599,(R Z4733 u72 72),Z599,Z599⟩,⟨Z1409,Z5666,Z1409,Z1409⟩,⟨(R u44 Z2249 44),Z6480,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3339,(R (R Z7296 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨Z1001,Z4954,Z1001,Z1001⟩,⟨(R u93 Z1594 93),Z6038,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),Z6752,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z263,(R Z3976 u72 72),Z7592,Z263⟩,⟨Z1177,(R Z5317 u84 84),Z1177,Z1177⟩,⟨(R u44 Z1826 44),Z6210,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6846,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z500,(R (R Z4364 u62 62) u126 126),Z7834,Z500⟩,⟨Z1333,(R (R Z5492 u62 62) u126 126),Z1333,Z1333⟩,⟨(R u109 Z2116 109),Z6358,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3082 124),Z7095,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z696 u13 13),(R Z4758 u72 72),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1439 u60 60),(R (R Z5741 u62 62) u126 126),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2315 109),Z6526,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3410,Z7332,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7496,(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R (R Z5010 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1655 u80 80),Z6084,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z299 u72 72),Z4064,Z7643,(R Z299 u72 72)⟩,⟨Z1200,(R Z5343 u84 84),Z1200,Z1200⟩,⟨(R u104 Z1863 104),Z6244,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u56 (R Z2863 u40 40) 56),(R Z6883 u64 64),(R u56 (R Z2863 u40 40) 56),(R u56 (R Z2863 u40 40) 56)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4506 u62 62) u126 126),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1358,(R (R Z5570 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2180,(R Z6398 u64 64),Z2180,Z2180⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7189 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4800 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1477 29),(R (R Z5816 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),(R Z6566 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3465,(R (R Z7401 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,(R (R Z7428 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z933 u84 84),(R Z4843 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1501 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),Z6666,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z159,Z3823,Z7533,Z159⟩,⟨Z1132,Z5092,Z1132,Z1132⟩,⟨Z1749,Z6130,Z1749,Z1749⟩,⟨Z2626,Z6806,Z2626,Z2626⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4184 u62 62) u126 126),(R Z7696 u64 64),(R (R Z377 u16 16) u40 40)⟩,⟨(R u56 Z1220 56),(R Z5389 u84 84),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1957,(R (R Z6298 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u124 Z2976 124),Z6973,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z568,(R (R Z4667 u62 62) u126 126),Z568,Z568⟩,⟨Z1393,(R (R Z5623 u62 62) u126 126),Z1393,Z1393⟩,⟨Z2232,(R Z6448 u64 64),Z2232,Z2232⟩,⟨(R (R Z3314 u120 120) u126 126),Z7242,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R (R Z7450 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z988,(R (R (R Z4903 u62 62) u72 72) u126 126),Z988,Z988⟩,⟨(R u29 Z1557 29),Z6012,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),(R Z6708 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3857,Z7574,(R (R Z193 u72 72) u84 84)⟩,⟨Z1154,Z5147,Z1154,Z1154⟩,⟨Z1800,Z6178,Z1800,Z1800⟩,⟨(R u56 Z2750 56),Z6827,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z481,(R (R (R Z4306 u62 62) u84 84) u126 126),(R Z7758 u64 64),Z481⟩,⟨(R u93 Z1299 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R Z6336 u16 16) u80 80),(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R (R u39 Z2002 39) u40 40) u47 47)⟩,⟨(R u124 Z3032 124),(R (R Z7070 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4739 u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1413,Z5679,Z1413,Z1413⟩,⟨(R u44 Z2257 44),(R Z6490 u64 64),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3357,(R (R Z7303 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z70 65)⟩,⟨Z1005,Z4973,Z1005,Z1005⟩,⟨(R Z1628 u64 64),Z6048,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2549 113),(R Z6763 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z281,(R Z4008 u72 72),Z7602,Z281⟩,⟨Z1182,(R (R (R Z5325 u62 62) u84 84) u126 126),Z1182,Z1182⟩,⟨(R u44 Z1833 44),Z6220,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u39 Z2807 39),Z6852,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z504,Z4383,(R Z7850 u64 64),Z504⟩,⟨Z1341,Z5512,Z1341,Z1341⟩,⟨Z2133,Z6366,Z2133,Z2133⟩,⟨(R u124 Z3089 124),Z7109,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4784 u72 72) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1445,(R (R Z5759 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u109 Z2319 109),Z6534,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3422,Z7341,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,Z7502,(R u65 Z118 65)⟩,⟨Z1096,Z5020,Z1096,Z1096⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6092,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4113 u62 62) u126 126),Z7650,(R u39 Z310 39)⟩,⟨Z1204,(R Z5351 u84 84),Z1204,Z1204⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6254,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2895 49),Z6927,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z536,(R (R Z4546 u62 62) u126 126),Z536,Z536⟩,⟨Z1365,Z5580,Z1365,Z1365⟩,⟨(R Z2185 u108 108),Z6408,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7193 u16 16) u80 80),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4804 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1485 93),(R (R Z5852 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),Z6582,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3491,(R (R Z7407 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R (R Z7432 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z957,(R (R (R Z4857 u62 62) u72 72) u126 126),Z957,Z957⟩,⟨(R u29 Z1506 29),Z5980,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2499 49),Z6674,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z163,Z3830,Z7552,Z163⟩,⟨Z1136,Z5101,Z1136,Z1136⟩,⟨Z1755,Z6148,Z1755,Z1755⟩,⟨(R u124 Z2662 124),Z6812,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4258 u84 84),Z7718,(R Z429 u13 13)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5407 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u104 Z1966 104),(R (R Z6304 u16 16) u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2997 u126 126),Z6996,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4688 u62 62) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1400,(R (R Z5645 u62 62) u126 126),Z1400,Z1400⟩,⟨(R Z2238 u108 108),Z6456,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3320,Z7261,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R (R Z7456 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z993,(R (R Z4919 u62 62) u126 126),Z993,Z993⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6020,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2521 113),Z6725,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,Z7578,(R u65 Z221 65)⟩,⟨Z1165,Z5164,Z1165,Z1165⟩,⟨(R Z1813 u103 103),Z6186,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6833,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z489,Z4316,Z7784,Z489⟩,⟨Z1315,Z5459,Z1315,Z1315⟩,⟨(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R (R Z6343 u16 16) u80 80),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120)⟩,⟨Z3037,(R (R Z7076 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4745 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1418,Z5697,Z1418,Z1418⟩,⟨(R (R u44 Z2266 44) u60 60),Z6498,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3373,Z7307,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,(R (R Z7486 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1009,Z4986,Z1009,Z1009⟩,⟨(R (R Z1632 u16 16) u64 64),Z6058,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z6767,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z291,(R (R (R Z4042 u62 62) u72 72) u126 126),Z7621,Z291⟩,⟨Z1191,(R Z5330 u84 84),Z1191,Z1191⟩,⟨Z1847,Z6228,Z1847,Z1847⟩,⟨(R Z2835 u120 120),Z6872,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z508,Z4420,Z508,Z508⟩,⟨Z1348,Z5527,Z1348,Z1348⟩,⟨(R u44 Z2150 44),Z6382,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7117 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z4788 u72 72) u84 84),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u124 Z1452 124),Z5773,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2323 109),Z6550,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,Z7357,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7509,(R u65 Z128 65)⟩,⟨Z1107,Z5041,Z1107,Z1107⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6106,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4120,Z7656,(R (R Z347 u72 72) u79 79)⟩,⟨(R u56 Z1208 56),(R (R (R Z5361 u62 62) u84 84) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u109 Z1917 109),Z6270,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2928 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z547,Z4564,Z547,Z547⟩,⟨Z1374,Z5593,Z1374,Z1374⟩,⟨Z2189,Z6416,Z2189,Z2189⟩,⟨Z3244,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3244,Z3244⟩⟩,⟨⟨Z897,(R Z4814 u72 72),Z897,Z897⟩,⟨(R u93 Z1489 93),Z5879,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),Z6590,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3498,(R (R Z7411 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R (R Z7418 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z908,(R Z4825 u72 72),Z908,Z908⟩,⟨(R u93 Z1494 93),Z5958,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6598 u64 64),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨Z146,Z3767,Z7517,Z146⟩,⟨Z1117,(R Z5073 u84 84),Z1117,Z1117⟩,⟨Z1723,Z6116,Z1723,Z1723⟩,⟨(R u113 Z2605 113),Z6797,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4136,Z7683,(R (R Z352 u79 79) u103 103)⟩,⟨Z1213,(R Z5372 u84 84),Z1213,Z1213⟩,⟨Z1942,Z6282,Z1942,Z1942⟩,⟨Z2946,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z560 u79 79),Z4595,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1383,Z5603,Z1383,Z1383⟩,⟨(R u44 Z2199 44),Z6434,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3260,Z7218,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R (R Z7439 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z979,(R Z4867 u72 72),Z979,Z979⟩,⟨(R u93 Z1531 93),Z5990,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6694,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z176,Z3847,(R Z7560 u64 64),Z176⟩,⟨Z1142,Z5127,Z1142,Z1142⟩,⟨Z1762,Z6158,Z1762,Z1762⟩,⟨(R u113 Z2708 113),(R Z6817 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4272 u84 84),(R Z7731 u64 64),(R u65 Z452 65)⟩,⟨Z1254,Z5426,Z1254,Z1254⟩,⟨(R u39 Z1989 39),(R (R Z6314 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z3023 u60 60),(R (R Z7038 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4730 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1406,Z5658,Z1406,Z1406⟩,⟨(R u44 Z2244 44),Z6474,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3328,(R (R Z7293 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R (R Z7474 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z998,(R Z4945 u84 84),Z998,Z998⟩,⟨(R u93 Z1583 93),Z6030,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),Z6736,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3884,Z7585,Z247⟩,⟨Z1172,(R Z5313 u84 84),Z1172,Z1172⟩,⟨(R u44 Z1820 44),Z6196,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6843,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z497,Z4336,(R Z7795 u64 64),Z497⟩,⟨Z1327,Z5474,Z1327,Z1327⟩,⟨(R u45 Z2090 45),Z6352,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3051,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z4754 u72 72),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1427,Z5724,Z1427,Z1427⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6518,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3397,Z7321,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3729,Z7491,(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z4997,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1650,Z6078,Z1650,Z1650⟩,⟨(R u113 Z2558 113),(R Z6778 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4050,Z7638,(R Z296 u72 72)⟩,⟨Z1197,(R Z5340 u84 84),Z1197,Z1197⟩,⟨(R u104 Z1856 104),Z6238,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u56 Z2844 56),Z6879,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u15 Z518 15),Z4475,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1355,(R (R Z5549 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2171,Z6392,Z2171,Z2171⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7173 u16 16) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z4797 u62 62) u72 72) u84 84) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1470 29),Z5801,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z6560,Z2329,Z2329⟩,⟨Z3462,(R (R Z7398 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R (R Z7423 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z930 u84 84),(R Z4838 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1498 93),Z5966,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u104 Z2475 104),Z6658,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z153,Z3799,Z7522,Z153⟩,⟨Z1122,(R Z5081 u84 84),Z1122,Z1122⟩,⟨Z1735,Z6124,Z1735,Z1735⟩,⟨(R u113 Z2615 113),Z6803,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z365,Z4165,Z7688,Z365⟩,⟨(R u56 Z1217 56),(R (R (R Z5380 u62 62) u84 84) u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u104 Z1951 104),(R Z6290 u64 64),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2970 u60 60),Z6965,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z564 u79 79),Z4649,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1390,(R (R Z5615 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2229,Z6442,Z2229,Z2229⟩,⟨(R u124 Z3297 124),(R Z7237 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R (R Z7444 u16 16) u80 80),Z35⟩,⟨(R Z984 u84 84),(R Z4888 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1554 29),Z6006,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6702,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3854,Z7569,(R (R Z190 u72 72) u84 84)⟩,⟨Z1146,Z5141,Z1146,Z1146⟩,⟨(R u39 Z1782 39),Z6170,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2731,Z6823,Z2731,Z2731⟩⟩,⟨⟨Z472,(R Z4286 u84 84),Z7738,Z472⟩,⟨(R u93 Z1287 93),Z5433,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R Z6330 u16 16) u80 80),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨(R u124 Z3029 124),Z7064,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z605,(R (R Z4735 u72 72) u84 84),Z605,Z605⟩,⟨Z1410,(R (R Z5670 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u44 Z2251 44),Z6484,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3351,(R (R Z7297 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R (R Z7479 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1002,Z4960,Z1002,Z1002⟩,⟨(R Z1604 u79 79),(R (R Z6042 u16 16) u80 80),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2530 49),Z6755,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,(R (R Z3986 u72 72) u84 84),(R Z7596 u64 64),Z267⟩,⟨Z1179,(R Z5318 u84 84),Z1179,Z1179⟩,⟨(R u44 Z1827 44),Z6212,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 Z2796 56),(R Z6847 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z501,Z4378,(R Z7841 u64 64),Z501⟩,⟨Z1335,(R (R Z5497 u62 62) u126 126),Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z6360,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3083 124),Z7101,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z714,(R Z4761 u72 72),Z714,Z714⟩,⟨Z1440,(R (R Z5745 u62 62) u126 126),Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z6528,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3412,Z7333,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,Z7498,(R u65 Z115 65)⟩,⟨(R u93 Z1088 93),Z5014,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1656 u80 80),Z6086,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2577 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z4068,Z7647,Z300⟩,⟨Z1201,(R Z5345 u84 84),Z1201,Z1201⟩,⟨(R Z1868 u108 108),Z6246,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R Z6886 u16 16) u80 80),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4507 u62 62) u126 126),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1359,(R (R Z5575 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2182,Z6402,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7190 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4801 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1481 29),(R (R Z5841 u62 62) u126 126),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2334 45),(R Z6568 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3467,(R (R Z7402 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,(R (R Z7429 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z934,(R (R (R Z4847 u62 62) u72 72) u126 126),Z934,Z934⟩,⟨(R u29 Z1502 29),Z5974,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2494 49),Z6668,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z160,Z3826,Z7534,Z160⟩,⟨Z1133,Z5095,Z1133,Z1133⟩,⟨Z1750,Z6134,Z1750,Z1750⟩,⟨Z2628,Z6807,Z2628,Z2628⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4188,Z7699,(R (R Z378 u16 16) u40 40)⟩,⟨(R u56 Z1221 56),(R (R (R Z5401 u62 62) u84 84) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u104 Z1961 104),(R (R Z6300 u16 16) u80 80),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u124 Z2986 124),Z6979,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4668 u62 62) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1394,(R (R Z5636 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2235,Z6450,Z2235,Z2235⟩,⟨Z3317,(R Z7247 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R (R Z7451 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z990,(R Z4905 u84 84),Z990,Z990⟩,⟨(R u29 Z1564 29),Z6014,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z194,Z3861,Z7575,Z194⟩,⟨Z1155,Z5148,Z1155,Z1155⟩,⟨Z1801,Z6180,Z1801,Z1801⟩,⟨(R Z2759 u62 62),(R Z6828 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z483,(R (R (R Z4308 u62 62) u84 84) u126 126),Z7760,Z483⟩,⟨Z1304,Z5442,Z1304,Z1304⟩,⟨(R u104 Z2067 104),(R (R Z6338 u16 16) u80 80),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u124 Z3033 124),(R (R Z7071 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4740 u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1414,(R (R Z5691 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u44 Z2260 44),(R Z6492 u64 64),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3359,(R (R Z7304 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3679,(R (R Z7483 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1006,(R (R Z4977 u62 62) u126 126),Z1006,Z1006⟩,⟨(R (R Z1629 u16 16) u64 64),Z6050,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z282,(R Z4015 u72 72),(R Z7604 u64 64),Z282⟩,⟨Z1183,(R Z5326 u84 84),Z1183,Z1183⟩,⟨Z1834,Z6222,Z1834,Z1834⟩,⟨Z2828,(R Z6855 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z505,(R (R Z4414 u62 62) u126 126),Z505,Z505⟩,⟨Z1344,(R (R Z5519 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2136,Z6368,Z2136,Z2136⟩,⟨(R u124 Z3091 124),Z7112,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4785 u72 72) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 Z1446 124),Z5760,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2320 109),Z6536,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3427,Z7344,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,Z7503,(R u65 Z125 65)⟩,⟨Z1102,(R (R Z5027 u62 62) u126 126),Z1102,Z1102⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6094,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4114 u62 62) u126 126),(R Z7651 u64 64),(R u39 Z316 39)⟩,⟨(R u56 Z1205 56),(R Z5352 u84 84),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6256,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2916,(R (R Z6932 u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z541,(R (R Z4547 u62 62) u126 126),Z541,Z541⟩,⟨Z1368,(R (R Z5586 u62 62) u126 126),Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z6410,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7196 u16 16) u80 80),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z883,(R (R (R Z4811 u62 62) u72 72) u126 126),Z883,Z883⟩,⟨(R u93 Z1486 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z6584,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3493,(R (R Z7408 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨Z958,(R Z4858 u72 72),Z958,Z958⟩,⟨(R u29 Z1508 29),Z5982,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),Z6676,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z164,Z3841,Z7554,Z164⟩,⟨Z1137,(R (R Z5113 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1756,Z6150,Z1756,Z1756⟩,⟨(R u124 Z2668 124),Z6813,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4260 u84 84),(R Z7722 u64 64),(R u65 Z434 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z5410 u62 62) u84 84) u126 126),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1967,(R (R Z6306 u16 16) u80 80),Z1967,Z1967⟩,⟨Z2999,Z7004,Z2999,Z2999⟩⟩,⟨⟨Z579,Z4689,Z579,Z579⟩,⟨Z1401,(R (R Z5652 u62 62) u126 126),Z1401,Z1401⟩,⟨(R Z2239 u108 108),Z6458,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3323,Z7278,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R (R Z7457 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z994,(R Z4939 u84 84),Z994,Z994⟩,⟨(R u29 Z1568 29),Z6022,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,Z6726,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3880,Z7579,(R u65 Z227 65)⟩,⟨Z1167,(R (R Z5176 u62 62) u126 126),Z1167,Z1167⟩,⟨(R Z1814 u103 103),Z6188,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6834,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z491,Z4318,Z7785,Z491⟩,⟨Z1318,(R (R Z5462 u62 62) u126 126),Z1318,Z1318⟩,⟨(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R (R Z6344 u16 16) u80 80),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120)⟩,⟨Z3038,(R (R Z7077 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4749 u62 62) u72 72) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1419,(R (R Z5700 u62 62) u126 126),Z1419,Z1419⟩,⟨(R (R u44 Z2267 44) u60 60),Z6500,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3375,Z7309,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z1042,(R (R Z4989 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1637,Z6060,Z1637,Z1637⟩,⟨(R u113 Z2554 113),Z6768,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z292,(R (R (R Z4043 u62 62) u72 72) u126 126),(R Z7622 u64 64),Z292⟩,⟨Z1192,(R Z5331 u84 84),Z1192,Z1192⟩,⟨Z1848,(R Z6230 u64 64),Z1848,Z1848⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6873 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z509,Z4431,Z509,Z509⟩,⟨Z1349,(R (R Z5530 u62 62) u126 126),Z1349,Z1349⟩,⟨(R u44 Z2151 44),Z6384,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7124,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R Z4789 u72 72) u84 84),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u124 Z1455 124),(R (R Z5777 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2324 109),Z6552,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,(R Z7361 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R Z7511 u64 64),(R u65 Z129 65)⟩,⟨Z1108,Z5042,Z1108,Z1108⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6108,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z6793,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4126 u84 84),Z7657,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1209,(R Z5363 u84 84),Z1209,Z1209⟩,⟨(R Z1920 u103 103),Z6272,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2933 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z548,(R (R Z4582 u62 62) u126 126),Z548,Z548⟩,⟨Z1377,(R (R Z5596 u62 62) u126 126),Z1377,Z1377⟩,⟨(R u44 Z2191 44),Z6426,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3246,Z7205,Z3246,Z3246⟩⟩,⟨⟨Z904,(R Z4815 u72 72),Z904,Z904⟩,⟨(R u93 Z1490 93),Z5907,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z6592,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3500,(R (R Z7412 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37069 ok37069)
