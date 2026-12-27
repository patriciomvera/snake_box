import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s30393 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 3557138469) (lf 105565196386356) (lf 3557138469) (lf 3557138469)) (node (lf 97926681115941660810297348) (lf 14496784472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584161865) (lf 1071947978161569824) (lf 7584161865) (lf 7584161865))) (node (node (lf 83572078723204) (lf 16107724912) (lf 83572078723204) (lf 83572078723204)) (node (lf 11142328842320922066958) (lf 8855256897381701435422) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510207053) (lf 7969660047360073564168) (lf 6510207053) (lf 6510207053)) (node (lf 1080995317913796782) (lf 9076897052742051069988) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731948680) (lf 112159850332176) (lf 9731948680) (lf 9731948680)) (node (lf 101717107957927) (lf 1135006070465953844) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917878626533526) (lf 9003056017858387312648) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1693418338862694456) (lf 1153029269094957112) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 31337759285257) (lf 7527055291976643887128) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466523) (lf 137998104789004) (lf 1466523) (lf 1466523)) (node (lf 1826975) (lf 7969669061156398088212) (lf 1826975) (lf 1826975)) (lf 3375401))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 127005338427527) (lf 12885491776) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933166964805) (lf 1130522266074546232) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 140749836845088) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 1080971124496269356) (lf 95117487743115) (lf 95117487743115)) (node (lf 3557187603) (lf 1134993975838097438) (lf 3557187603) (lf 3557187603)) (node (lf 7583899665) (lf 972852292208558088) (lf 7583899665) (lf 7583899665)) (node (lf 140753663541480) (lf 1153029267886997542) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 117108257235091) (lf 783705504831881232) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 1008906378532208694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 140746883858444) (lf 15101272217) (lf 15101272217)) (node (lf 139104127525053) (lf 7969885260326791331908) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 101715094446217) (lf 9298023787849274884120) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 16845537300) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 7305739396888977145876) (lf 1925349) (lf 1925349)) (lf 3506487))) (node (node (node (lf 11074183301) (lf 864774695634100248) (lf 11074183301) (lf 11074183301)) (node (lf 1333096278577676296) (lf 131955086458956) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 5973286921) (lf 972886381565771846) (lf 5973286921) (lf 5973286921)) (node (lf 139104127639725) (lf 1099005860212703264) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43433863553039) (lf 1008913531129298998) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593337380) (lf 1135001672419491884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 107761266884616) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852433461) (lf 134152767569976) (lf 7852433461) (lf 7852433461))) (node (node (lf 10256632912558071889926) (lf 1008885487811280912) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 466997) (lf 1008922871206674504) (lf 466997) (lf 466997)) (node (lf 1827019) (lf 1153052355886694412) (lf 1827019) (lf 1827019)) (node (lf 141304157569216) (lf 1153055658179723332) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 18144022421519) (lf 98966650126366) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575583) (lf 2056224) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 1153055654958497812) (lf 7852630117) (lf 7852630117)) (lf 3227973))) (node (node (node (lf 13355835527) (lf 589891) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 6641611579735509680158) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 1130537662727225452) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 134151425392676) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783713206245908614) (lf 83572547584016) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002857884217955877012) (lf 7822338317239982850094) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 7969876220142187741192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974903) (lf 135254426697816) (lf 974903) (lf 974903))) (node (node (lf 12282159239) (lf 131951596797976) (lf 12282159239) (lf 12282159239)) (node (lf 499763) (lf 747682759421771784) (lf 499763) (lf 499763)) (node (lf 15101305045) (lf 127552879132686) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 8781713147352444665944) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293663) (lf 11543363628) (lf 53330676293663) (lf 53330676293663)) (node (lf 140750441922748) (lf 1130504672546062372) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927751) (lf 8560181045397803286550) (lf 7449927751) (lf 7449927751)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 116560312827956) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 15838961772) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957033582820) (lf 15570108448) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624254603) (lf 783715955963707422) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 8265006123018195828766) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583948873) (lf 7231799291609604079624) (lf 7583948873) (lf 7583948873)) (node (lf 1974385) (lf 127554489745446) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 131951059927056) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 8265096207105371308084) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568218308758) (lf 1153052355618258952) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2072827) (lf 9002902921859335503928) (lf 2072827) (lf 2072827))) (node (node (lf 48930482233353) (lf 9297942723055982067736) (lf 48930482233353) (lf 48930482233353)) (node (lf 2056347) (lf 140754333827084) (lf 2056347) (lf 2056347)) (node (lf 141302345490649) (lf 1062930883167911956) (lf 141302345490649) (lf 141302345490649)) (lf 3359023))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 123158187999296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028807) (lf 891820488761327684) (lf 7047028807) (lf 7047028807)) (node (lf 68727060930605) (lf 1062957271447273504) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112709673787525) (lf 819750800632234030) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148170899) (lf 8264925065921484406828) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473472877395984) (lf 6125057697579801018376) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16577896691) (lf 8781623047872106397734) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136316053) (lf 9297942718657935556624) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 7822338327135587500096) (lf 31339772813337) (lf 31339772813337)) (node (lf 761939) (lf 108861046964236) (lf 761939) (lf 761939)) (node (lf 9445872513899808129212) (lf 9076689904751377694788) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 828746454143238280) (lf 1008889885857742872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592311) (lf 140747891441684) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 9076626827968315326484) (lf 1925351) (lf 1925351)) (lf 3506491))) (node (node (node (lf 1543577607) (lf 11544059948) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 16107044942) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 1071965573368102982) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 91270471270436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43433863667727) (lf 1008911880586788928) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740181) (lf 8264952088618760306734) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400518164) (lf 129751499767816) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134706483601589) (lf 127556503011396) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 87421443301511) (lf 9298239956233342550032) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543129) (lf 954875276826361932) (lf 4362543129) (lf 4362543129)) (node (lf 2056403) (lf 9529720846) (lf 2056403) (lf 2056403)) (node (lf 1157563658807279808) (lf 8707908146763358076998) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 105014031999119) (lf 112160789856286) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581121) (lf 108862053597216) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 972859988789952534) (lf 15906709733) (lf 15906709733)) (lf 3211591))) (node (node (node (lf 7305658333200028598407) (lf 639011) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884109) (lf 8264925058224903012382) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472097464516) (lf 76974940848136) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584210991) (lf 8560118002699601379364) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973581) (lf 7526956208386795044880) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 1080959575597367342) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352151) (lf 1153029265873731592) (lf 14564352151) (lf 14564352151)) (node (lf 7986913385) (lf 134155988795496) (lf 7986913385) (lf 7986913385))) (node (node (lf 13745439023113) (lf 711652308840333336) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 1130511267736879112) (lf 417835) (lf 417835)) (node (lf 16980353237) (lf 7305739393590442262542) (lf 16980353237) (lf 16980353237)) (node (lf 3326231) (lf 1153056759033544792) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293649) (lf 138550008840236) (lf 53330676293649) (lf 53330676293649)) (node (lf 581699) (lf 11141341222) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1153049058022850582) (lf 16040927463) (lf 16040927463)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 1026919682631049378) (lf 105565330604086) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026937276495052932) (lf 16846274670) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16108036326) (lf 16509747232) (lf 16108036326) (lf 16108036326))) (node (node (lf 7453250302387237781643) (lf 1134996726899245086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 1134993975838048286) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7583948817) (lf 8707538817509052563464) (lf 7583948817) (lf 7583948817)) (node (lf 1657386792662171752) (lf 135251071254566) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161207443) (lf 7084261372214724771856) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 918834384642572342) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973385289) (lf 7231790286609372577804) (lf 5973385289) (lf 5973385289)) (node (lf 1711436585663037532) (lf 9076770962947600744504) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 84628054252200188107210760) (lf 7084369463003828371480) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4362575917) (lf 1130512367651176462) (lf 4362575917) (lf 4362575917)) (node (lf 1153045214564942040) (lf 6789140490831622602772) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3277107))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 7046750245) (lf 639048) (lf 7046750245) (lf 7046750245)) (node (lf 57729259986953) (lf 1044942876092203076) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 1044943972181000224) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918813498284261508) (lf 819754099167117364) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929043885775664726162) (lf 9297969755648862617644) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 8707601867903835865096) (lf 16309199059) (lf 16309199059)) (node (lf 16309182643) (lf 9076897053841562697766) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087250813074) (lf 819734302253563920) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543159) (lf 9298113881832055013440) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 134149814779916) (lf 680011) (lf 680011)) (node (lf 210014640521278) (lf 9076770969544670511172) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 972878684850667656) (lf 954846689524039704) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309039) (lf 738675561106538518) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1153029266679037972) (lf 1990891) (lf 1990891)) (lf 3408193))) (node (node (node (lf 4764917767) (lf 12080021539) (lf 4764917767) (lf 4764917767)) (node (lf 15772016811) (lf 138552693194836) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710789) (lf 1044953871208480856) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 9002758795676143108132) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96216999387271) (lf 112163272884296) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973625493) (lf 864786791201767470) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 17180983304) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980628) (lf 118760544075846) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10268893319) (lf 98966247473176) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 8855446073854818779212) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956932425629850) (lf 90169483231246) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3416479) (lf 1153051260267364422) (lf 3416479) (lf 3416479))) (node (node (lf 999903581552459926) (lf 131951999451166) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702560) (lf 138004547862560) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16443613413) (lf 6789149499130388987926) (lf 16443613413) (lf 16443613413)) (lf 3178833))) (node (node (node (lf 4899086345) (lf 14227767363) (lf 4899086345) (lf 4899086345)) (node (lf 1062952877763674252) (lf 810734799177547806) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854107422429315212) (lf 8707502788712033533960) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 7969885242734605287460) (lf 7449927759) (lf 7449927759))) (node (node (lf 18143082815497) (lf 9297843639466133225488) (lf 18143082815497) (lf 18143082815497)) (node (lf 65424633258023) (lf 8855446057362144362542) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577667271) (lf 9002902895471056437256) (lf 16577667271) (lf 16577667271)) (node (lf 7986815033) (lf 135255768875116) (lf 7986815033) (lf 7986815033))) (node (node (lf 31338296188951) (lf 8264852997332330070040) (lf 31338296188951) (lf 31338296188951)) (node (lf 1548459) (lf 1130522262853320712) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 8560172033800502018062) (lf 6510338127) (lf 6510338127)) (node (lf 3408159) (lf 1153056760107286632) (lf 3408159) (lf 3408159))) (node (node (lf 319523) (lf 11677532206) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1044926383417786406) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 11006148640) (lf 16577847527) (lf 16577847527)) (lf 3539297)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 116560447045686) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 16846340214) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726091) (lf 972878680487821344) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217674757) (lf 864785697394393132) (lf 42334217674757) (lf 42334217674757)) (node (lf 1071961176664227982) (lf 9298077834343338311710) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7584096333) (lf 9127067656) (lf 7584096333) (lf 7584096333)) (node (lf 141303419347177) (lf 8707691956389057855526) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46732801122323) (lf 7527046280379342618640) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925158) (lf 918834384776822838) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 9395503116) (lf 6510288921) (lf 6510288921)) (node (lf 14020088509751603462204) (lf 1153049060304551992) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 119307280507029) (lf 9297978751853001097240) (lf 119307280507029) (lf 119307280507029)) (node (lf 8389107757) (lf 85222083526676) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 7969741118750436147220) (lf 843877) (lf 843877)) (lf 3359031))) (node (node (node (lf 13221568645) (lf 107212048023568) (lf 13221568645) (lf 13221568645)) (node (lf 3825508361) (lf 16912449608) (lf 3825508361) (lf 3825508361)) (node (lf 57730333745221) (lf 1130537660042870852) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091627) (lf 1062968266563715104) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918828891648401540) (lf 1135006073083625524) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64325255864357) (lf 1135001672419442732) (lf 64325255864357) (lf 64325255864357)) (node (lf 46734814781461) (lf 8560036922513145774088) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566565) (lf 118759604551736) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 8265006115321614434320) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 1080976068271767624) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 8560262104693537964044) (lf 1810635) (lf 1810635)) (node (lf 141304224686273) (lf 9076843027138708570180) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1302683) (lf 8855446045267516456984) (lf 1302683) (lf 1302683)) (node (lf 516143) (lf 90170355646496) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 9002983966861419020308) (lf 1990819) (lf 1990819)) (lf 3522881))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 6715389548831227346974) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551661581) (lf 1130538760896692312) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 118758262374436) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 6420178585566483398790) (lf 1135019269370642508) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936804533563976614036) (lf 95662746697774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 8560117987306438590472) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041811574325428) (lf 17181491270) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12282159251) (lf 112160387203096) (lf 12282159251) (lf 12282159251)) (node (lf 101717040857240) (lf 698139315229851656) (lf 101717040857240) (lf 101717040857240)) (node (lf 8389402717) (lf 1153011674090078222) (lf 8389402717) (lf 8389402717)) (node (lf 3383707) (lf 8781695132953935151192) (lf 3383707) (lf 3383707))) (node (node (lf 35736342749209) (lf 100067101294636) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197728441) (lf 17181925408) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 1153022669743390742) (lf 16443547813) (lf 16443547813)) (lf 3293523))) (node (node (node (lf 84122371432581) (lf 15033172035) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026049810471) (lf 7084369466302363254814) (lf 61026049810471) (lf 61026049810471)) (node (lf 7449731087) (lf 81372987424776) (lf 7449731087) (lf 7449731087)) (node (lf 132507192090799) (lf 8707908128071660404772) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 79724190736521) (lf 98965710602256) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 8265006135112823734324) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14161600663) (lf 9002983960264349253640) (lf 14161600663) (lf 14161600663)) (node (lf 7852466233) (lf 7305793459875714990136) (lf 7852466233) (lf 7852466233))) (node (node (lf 48932092846103) (lf 8264916047727113371672) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564843) (lf 1130537656016338952) (lf 1564843) (lf 1564843)) (node (lf 6375989279) (lf 8560262105793049591822) (lf 6375989279) (lf 6375989279)) (node (lf 3211553) (lf 1153056760509939822) (lf 3211553) (lf 3211553))) (node (node (lf 1368227) (lf 123156980039726) (lf 1368227) (lf 1368227)) (node (lf 55531042086981) (lf 13154607172) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781927) (lf 140748494503968) (lf 16577781927) (lf 16577781927)) (lf 3342691))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 29140078338053) (lf 12080185396) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115943859833552900) (lf 16846094424) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 925801) (lf 12348489760) (lf 925801) (lf 925801))) (node (node (lf 83572548509830) (lf 16912769148) (lf 83572548509830) (lf 83572548509830)) (node (lf 11142328850567594852366) (lf 9297978755151535980574) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583948877) (lf 8559955857719852957704) (lf 7583948877) (lf 7583948877)) (node (lf 131957436268718) (lf 1153055656032239652) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 9731932296) (lf 9664315408) (lf 9731932296) (lf 9731932296)) (node (lf 101717107957911) (lf 918833285265195060) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568621060246) (lf 1153049057083326472) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 13872483031964266987576) (lf 7969885253729721565240) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 48929945329673) (lf 783709903281045528) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056371) (lf 10403020812) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 9932374036) (lf 1843297) (lf 1843297)) (lf 3457321))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 112163071557696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 1130537659237564472) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478765) (lf 891820483057057824) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112709673787531) (lf 1135001675037114412) (lf 112709673787531) (lf 112709673787531)) (node (lf 7717953587) (lf 9298113863140357341214) (lf 7717953587) (lf 7717953587)) (node (lf 7584096273) (lf 1044909887320227848) (lf 7584096273) (lf 7584096273)) (node (lf 140753663525096) (lf 7969885243834116915238) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 117110136283283) (lf 783705505234534416) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 8265096208204882935862) (lf 1515577) (lf 1515577)) (node (lf 123709622493337) (lf 90169349013516) (lf 123709622493337) (lf 123709622493337)) (node (lf 9445872513900345131228) (lf 8560181070686570725444) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119307280490633) (lf 918817891968155672) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091061) (lf 1130504671472320532) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 7969822183543728963604) (lf 1990885) (lf 1990885)) (lf 3359035))) (node (node (node (lf 13221666949) (lf 10940039198) (lf 13221666949) (lf 13221666949)) (node (lf 1333122668064718856) (lf 138552156323916) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 7047028745) (lf 1130522267014070342) (lf 7047028745) (lf 7047028745)) (node (lf 130307900154029) (lf 140753058463776) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603750411) (lf 1080963977066709046) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 8265096202707324796972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 108860778528776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 135252279214136) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421443301523) (lf 1080943082922950672) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 1135023662652096584) (lf 3825639449) (lf 3825639449)) (node (lf 2056415) (lf 6051198666989325418510) (lf 2056415) (lf 2056415)) (node (lf 141304157438144) (lf 8560262136579375169606) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 86441664369572614550798358) (lf 100066161770526) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292335) (lf 138001057775648) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 1153056754470141972) (lf 7315693637) (lf 7315693637)) (lf 3293509))) (node (node (node (lf 11208417415) (lf 1597512) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125901) (lf 783713201413275678) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 1130538762775740532) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007367613317292) (lf 135250937036836) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 783713206178758790) (lf 5829855753602429288464) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 8265060175009817395246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 8560172030501967134728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 17181638744) (lf 16577880247) (lf 16577880247))) (node (node (lf 6715326495144419672198) (lf 138548666662936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499755) (lf 10402988040) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 129751902421006) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 1153051261475323992) (lf 3244301) (lf 3244301))) (node (node (lf 35736342700049) (lf 116559775957036) (lf 35736342700049) (lf 35736342700049)) (node (lf 140750441922744) (lf 1044925283906158628) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927719) (lf 1153030366324899862) (lf 7449927719) (lf 7449927719)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 123157382692916) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964839618) (lf 16846258284) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131957033582820) (lf 15838576672) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11476787339) (lf 819744752982736926) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 9298023791147809767454) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302198289) (lf 7305586267904576503816) (lf 5302198289) (lf 5302198289)) (node (lf 7584211053) (lf 129753513033766) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013707411) (lf 138548129792016) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 8855446060660679245876) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1153055654153191432) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 1153030368606601272) (lf 2056435) (lf 2056435))) (node (node (lf 48932092911641) (lf 6715425574329711493144) (lf 48932092911641) (lf 48932092911641)) (node (lf 9224227824150015983770) (lf 10403037198) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345474265) (lf 1098959680723746836) (lf 141302345474265) (lf 141302345474265)) (lf 3408175))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 131954281152576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899528713) (lf 1130512371275055172) (lf 4899528713) (lf 4899528713)) (node (lf 62129722466349) (lf 1071964470836232224) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552868493) (lf 1008901984982138926) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308936883) (lf 7084360466799689891884) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 90169080578056) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 8707908129171172032550) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283269) (lf 7822230214356251344912) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655861) (lf 8265060184905422045248) (lf 3825655861) (lf 3825655861)) (node (lf 761883) (lf 118756651761676) (lf 761883) (lf 761883)) (node (lf 9335178535360133824700) (lf 1153030369411907652) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 972861642219094152) (lf 1134990677303164952) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592303) (lf 140754333892628) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 1153022669609173012) (lf 1990887) (lf 1990887)) (lf 3522875))) (node (node (node (lf 2617319431) (lf 13087637548) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 16912449614) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 1130534361642156102) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 6789149506826970382372) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 87420906365067) (lf 1008913531800387648) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573477) (lf 7527091332868290822190) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771155) (lf 130851011411976) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461525) (lf 130855037943876) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100615985504407) (lf 86871619387416) (lf 100615985504407) (lf 100615985504407)) (node (lf 466969) (lf 1008918473160114252) (lf 466969) (lf 466969)) (node (lf 1728667) (lf 882783596853854222) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 9003056051943247773766) (lf 3260675) (lf 3260675))) (node (node (lf 122606218043535) (lf 10603839518) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806208975238779568160) (lf 138001997414432) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 90170020102166) (lf 16443580645) (lf 16443580645)) (lf 3227975))) (node (node (node (lf 1122313) (lf 639043) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 8855220868584682405918) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 6789032397843495747592) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856700463) (lf 9002839860469435924516) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 18143082831881) (lf 684626313432203280) (lf 18143082831881) (lf 18143082831881)) (node (lf 65424767508519) (lf 1135002771931119662) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967054535) (lf 7969885227341442498568) (lf 14967054535) (lf 14967054535)) (node (lf 7986913369) (lf 135255500439656) (lf 7986913369) (lf 7986913369))) (node (node (lf 31337759301653) (lf 7526983234382605828120) (lf 31337759301653) (lf 31337759301653)) (node (lf 11584834534455200006170) (lf 891797947497889800) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16980353229) (lf 8781478919489890746382) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 1153052362060709992) (lf 3424537) (lf 3424537))) (node (node (lf 10625612834976808763408) (lf 98967723868206) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 680003) (lf 16845684774) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1153055655092715542) (lf 16577798375) (lf 16577798375)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 12214403126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 16375832692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16108036324) (lf 2097184) (lf 16108036324) (lf 16108036324))) (node (node (lf 1155085) (lf 783720904101576748) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 918821190637289502) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510190665) (lf 1153003977105915912) (lf 6510190665) (lf 6510190665)) (node (lf 132507192107241) (lf 17181229094) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161436819) (lf 711647911196475408) (lf 14161436819) (lf 14161436819)) (node (lf 135802505322647) (lf 100060793208886) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972287513) (lf 1153002877862707212) (lf 48933972287513) (lf 48933972287513)) (node (lf 1711436585663037500) (lf 8707908139066776682552) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 84628054252200188107194376) (lf 819738700300075032) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389140541) (lf 1071941932995690510) (lf 8389140541) (lf 8389140541)) (node (lf 140752589668572) (lf 7969732111551181389844) (lf 140752589668572) (lf 140752589668572)) (lf 3375413))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 3825524745) (lf 14227767368) (lf 3825524745) (lf 3825524745)) (node (lf 5973286981) (lf 1130531062973005892) (lf 5973286981) (lf 5973286981)) (node (lf 110016824881924623630630956) (lf 1071965570347876384) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7527046280383705464964) (lf 954870335466537012) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 8264961094718503436332) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 9002749773083725561864) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 1153055656166457382) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230218758660702340) (lf 8264961079325340647440) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825655833) (lf 112155421147208) (lf 3825655833) (lf 3825655833)) (node (lf 12765570287955020955674) (lf 8781478918390379118604) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 210014103650366) (lf 1153040265016705092) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 972878684850651272) (lf 1008889885857792024) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4228309023) (lf 1130493676490096662) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 8560181044298291658772) (lf 1925315) (lf 1925315)) (lf 3440961))) (node (node (node (lf 4765048839) (lf 12080930868) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (node (lf 7315497029) (lf 1130531064315183192) (lf 7315497029) (lf 7315497029)) (node (lf 139104127590573) (lf 101166076067876) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938927759) (lf 112155421147171) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025317) (lf 7822284274044454305838) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 7231952413996934955016) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980596) (lf 127556637229126) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282175639) (lf 100065759117336) (lf 12282175639) (lf 12282175639)) (node (lf 106115288703129) (lf 1080987063388209230) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810525) (lf 7969732108252646506510) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 1153055658313941062) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552459918) (lf 138549069316126) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047669792) (lf 138005084799008) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906676933) (lf 127553416003606) (lf 15906676933) (lf 15906676933)) (lf 3211601))) (node (node (node (lf 4899151881) (lf 14228676692) (lf 4899151881) (lf 4899151881)) (node (lf 8707709974640019669132) (lf 7822230222052832739358) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097415308) (lf 1152999579059339272) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449927727) (lf 8560181053094384680996) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140957193) (lf 86871082516496) (lf 1140957193) (lf 1140957193)) (node (lf 65424633258007) (lf 7084369478396991160372) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564253847) (lf 1153030365385375752) (lf 14564253847) (lf 14564253847)) (node (lf 7986683961) (lf 135255903092846) (lf 7986683961) (lf 7986683961))) (node (node (lf 48930482233367) (lf 6420241640352802766872) (lf 48930482233367) (lf 48930482233367)) (node (lf 1548443) (lf 1044920334828765192) (lf 1548443) (lf 1548443)) (node (lf 794719) (lf 1153029266276384782) (lf 794719) (lf 794719)) (node (lf 3440927) (lf 1153052362329145452) (lf 3440927) (lf 3440927))) (node (node (lf 352291) (lf 112161863598126) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 1130537658029604902) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 828752495148040224) (lf 16040911047) (lf 16040911047)) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 3691372583) (lf 123157516910646) (lf 3691372583) (lf 3691372583)) (node (lf 15503777927) (lf 2097307) (lf 15503777927) (lf 15503777927)) (node (lf 16040943819) (lf 1044936275599491104) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797105876965343236) (lf 918828892922937388) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 954849988058923038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510190609) (lf 828737101985218568) (lf 6510190609) (lf 6510190609)) (node (lf 1153054011731837160) (lf 1153022670817132582) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46732801155093) (lf 8855211853688846254096) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 8265060179407863906358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973286937) (lf 882782497342226444) (lf 5973286937) (lf 5973286937)) (node (lf 141304224719085) (lf 8781713129760258621496) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715094462601) (lf 7527136356769936703512) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559221) (lf 1130493676355878932) (lf 12953559221) (lf 12953559221)) (node (lf 876645) (lf 8781397857995132813332) (lf 876645) (lf 876645)) (lf 3408183))) (node (node (node (lf 10000375941) (lf 10939990040) (lf 10000375941) (lf 10000375941)) (node (lf 7046897701) (lf 13690847308) (lf 7046897701) (lf 7046897701)) (node (lf 48933166948361) (lf 1130538759554515012) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057873101) (lf 1098997064119549984) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 100066497462326) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 918828887218683948) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158293) (lf 8707610875103090622472) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389566549) (lf 127555697705016) (lf 8389566549) (lf 8389566549))) (node (node (lf 17044108140563) (lf 7822338300747308433424) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953542169) (lf 123151745400904) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 9002983962463372509196) (lf 2056413) (lf 2056413)) (node (lf 141304224555201) (lf 1153049061109858372) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1269907) (lf 9298239960631389061144) (lf 1269907) (lf 1269907)) (node (lf 516127) (lf 137999715434528) (lf 516127) (lf 516127)) (node (lf 8929278100447367282850) (lf 9003056024455457079316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856059428) (lf 774706002561171486) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827939107644646129676) (lf 140751985139800) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167084) (lf 127554355527716) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 711647915559436422) (lf 123156241842254) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857885867424759972) (lf 1008901980485648430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 8707691939896383438856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 127557845188696) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488007) (lf 10201186328) (lf 100615985488007) (lf 100615985488007)) (node (lf 105565532897432) (lf 698140414741495816) (lf 105565532897432) (lf 105565532897432)) (node (lf 6241820749) (lf 91268994875406) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 9003056061838852423768) (lf 3178761) (lf 3178761))) (node (node (lf 53328528793625) (lf 105564659515436) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115624304824) (lf 747687708499165220) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 7305793441184017317910) (lf 15369543845) (lf 15369543845)) (lf 3342675))) (node (node (node (lf 684626317392527492) (lf 15033983072) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 61026049777679) (lf 819741998834958366) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 6789068426640514777096) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192058031) (lf 9003056033251550101540) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 79724123619464) (lf 100065222246416) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 9298023803242437673012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577618071) (lf 1153040260990173192) (lf 16577618071) (lf 16577618071)) (node (lf 7047159865) (lf 7969876246530466807864) (lf 7047159865) (lf 7047159865))) (node (node (lf 18143619751945) (lf 9297933715856727310360) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564827) (lf 1130538755527983112) (lf 1564827) (lf 1564827)) (node (lf 778271) (lf 8781695092272004923406) (lf 778271) (lf 778271)) (node (lf 3277089) (lf 1153056760912593012) (lf 3277089) (lf 3277089))) (node (node (lf 1400995) (lf 131953073193006) (lf 1400995) (lf 1400995)) (node (lf 46734412128261) (lf 16845930564) (lf 46734412128261) (lf 46734412128261)) (node (lf 15503777959) (lf 11140382752) (lf 15503777959) (lf 15503777959)) (lf 3244397))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 112162266251316) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 15570526312) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584161865) (lf 13153894432) (lf 7584161865) (lf 7584161865))) (node (node (lf 83572548509828) (lf 16912449603) (lf 83572548509828) (lf 83572548509828)) (node (lf 11142328850567594819598) (lf 864777994706092062) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302231057) (lf 675614713043927048) (lf 5302231057) (lf 5302231057)) (node (lf 131957436235950) (lf 101166210285606) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1543675923) (lf 116557896908816) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 8265060178308352278580) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108004269683425430) (lf 8781713103371979554824) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1693418338057388088) (lf 8560181064089500958776) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48932092846101) (lf 7822203197156533583896) (lf 48932092846101) (lf 48932092846101)) (node (lf 1400987) (lf 16845471756) (lf 1400987) (lf 1400987)) (node (lf 6510288929) (lf 828743699054985236) (lf 6510288929) (lf 6510288929)) (lf 3391789))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652258) (lf 12885540928) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 1130538758749208632) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930564993069) (lf 972885277557686304) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 112711552835723) (lf 1135014320024813612) (lf 112711552835723) (lf 112711552835723)) (node (lf 92487031301390908245950482) (lf 8855446048566051340318) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396644405983100600336) (lf 1062924286098145288) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 7986913395) (lf 8560181054193896308774) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190661) (lf 8264925050528321617936) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 8855446061760190873654) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866671256) (lf 91268860657676) (lf 123159866671256) (lf 123159866671256)) (node (lf 9445872513900345131196) (lf 8707755023276515573828) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 119309428007061) (lf 83568118792216) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091053) (lf 1130531059751780372) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 8560117993903508357140) (lf 1876163) (lf 1876163)) (lf 3391803))) (node (node (node (lf 13221798021) (lf 13087522846) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 14227767374) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 1044943975603830854) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091621) (lf 140753461166112) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43432789794827) (lf 1135007172595253302) (lf 43432789794827) (lf 43432789794827)) (node (lf 93091568025198314593222676) (lf 9298113870836938735660) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 118756383326216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 108864805060676) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615582834835) (lf 9298113855443775946768) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543129) (lf 1080987063388209224) (lf 4362543129) (lf 4362543129)) (node (lf 1826971) (lf 81373390077966) (lf 1826971) (lf 1826971)) (node (lf 1157563658807279808) (lf 8707836089169320017990) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 86441664369572614550798350) (lf 105563719991326) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292319) (lf 107762541953056) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 10066591766) (lf 7315693605) (lf 7315693605)) (lf 3342661))) (node (node (node (lf 13355901063) (lf 13690830915) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884133) (lf 7527055295275178770462) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 140753864188020) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 17181212708) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 6420151563962208682000) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 954858784151945262) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 8707745983091911983112) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781943) (lf 129757942218856) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 6420178589958019465240) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 16845438984) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 134149948997646) (lf 16980386013) (lf 16980386013)) (node (lf 3211543) (lf 9076897081329353392216) (lf 3211543) (lf 3211543))) (node (node (lf 53328528744465) (lf 123156845821996) (lf 53328528744465) (lf 53328528744465)) (node (lf 140750441906360) (lf 1130537657895387172) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798663) (lf 1153040261929697302) (lf 7986798663) (lf 7986798663)) (lf 3539291)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 131953475846196) (lf 125906229436549) (lf 125906229436549)) (node (lf 954875284410613892) (lf 15972810779) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131957033582820) (lf 15972810784) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624270987) (lf 89620801503262) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 86866653675550) (lf 131403384938639) (lf 131403384938639)) (node (lf 7584096335) (lf 7969669054559328321544) (lf 7584096335) (lf 7584096335)) (node (lf 7584211049) (lf 130853024677926) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161191059) (lf 6420178585559972954128) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 9298167918430513791028) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 1153056753664835592) (lf 6510288981) (lf 6510288981)) (node (lf 2056427) (lf 8560262128882793775160) (lf 2056427) (lf 2056427))) (node (node (lf 48932092846089) (lf 7084360455804573614104) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548349) (lf 16845488142) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942040) (lf 140747420729364) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457327))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 3825524773) (lf 138551351017536) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745223) (lf 972885282054144068) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792429613) (lf 140750642249760) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112711552835717) (lf 1008913530592428078) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 7822230229749414133804) (lf 12282388627) (lf 12282388627)) (node (lf 12470512450370236071954) (lf 6789140484234552836104) (lf 12470512450370236071954) (lf 12470512450370236071954)) (node (lf 16577880275) (lf 9003056034351061729318) (lf 16577880275) (lf 16577880275))) (node (node (lf 810731505810817156) (lf 8264952072126085890064) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543159) (lf 1008911876090347584) (lf 4362543159) (lf 4362543159)) (node (lf 778323) (lf 127552744914956) (lf 778323) (lf 778323)) (node (lf 210014640652382) (lf 8560262135479863541828) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 972878684850667668) (lf 918817892102406168) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362592287) (lf 85222217744406) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 7305793440084505690132) (lf 1892547) (lf 1892547)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 11678277678) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 123159530176596) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 140750777180230) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104396091565) (lf 8560036937906308562980) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96216999387275) (lf 1080969474624847936) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447589) (lf 819750794927980590) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 134149546344456) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461493) (lf 134153572876356) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671562903) (lf 94568200896536) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719541) (lf 1080976068271784012) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 891790796242812942) (lf 2056395) (lf 2056395)) (node (lf 3293443) (lf 9076843028238220197958) (lf 3293443) (lf 3293443))) (node (node (lf 855771350710796430) (lf 116558836432926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702584) (lf 127553751547936) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 8781388851895389683734) (lf 15638241477) (lf 15638241477)) (lf 3342663))) (node (node (node (lf 1677860873) (lf 1597518) (lf 1677860873) (lf 1677860873)) (node (lf 1062952877763674276) (lf 9297942726354516951070) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062962225558880396) (lf 78074452492296) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449960527) (lf 7305793448880598712356) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140973577) (lf 8264825971336519286800) (lf 1140973577) (lf 1140973577)) (node (lf 65424767508503) (lf 8265096203806836424750) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577716441) (lf 8560181037701221892104) (lf 16577716441) (lf 16577716441)) (node (lf 7986913337) (lf 17181769832) (lf 7986913337) (lf 7986913337))) (node (node (lf 48929945346069) (lf 711652309242986520) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 1130512367248523272) (lf 1564861) (lf 1564861)) (node (lf 1135030266232471756) (lf 7305793436785970806798) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3490073) (lf 9076897090125446414440) (lf 3490073) (lf 3490073))) (node (node (lf 10625756967207516176400) (lf 100067235512366) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1614019) (lf 1130512369261789222) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1153056754604359702) (lf 15638257863) (lf 15638257863)) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 1026919682161262724) (lf 112162400469046) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 16846323828) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 882806686598234144) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217674763) (lf 810742501865848876) (lf 42334217674763) (lf 42334217674763)) (node (lf 1071952929991475342) (lf 7822338308443889827870) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7583932489) (lf 738665108095631368) (lf 7583932489) (lf 7583932489)) (node (lf 141303419363565) (lf 7969822193439333613606) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7748434236364146507923) (lf 8264852992934283558928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1008906378532159542) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385241) (lf 7231799293808627335180) (lf 5973385241) (lf 5973385241)) (node (lf 1711436585662906428) (lf 9003056044246666379320) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 84122774184073) (lf 7822239225953552613400) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 1130534357884059662) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668568) (lf 1153011674492731412) (lf 140752589668568) (lf 140752589668568)) (lf 3391797))) (node (node (node (lf 10000343173) (lf 13087408144) (lf 10000343173) (lf 10000343173)) (node (lf 7046897703) (lf 15033172040) (lf 7046897703) (lf 7046897703)) (node (lf 7047028805) (lf 1130533261996294212) (lf 7047028805) (lf 7047028805)) (node (lf 110016824881924623630434348) (lf 140750776483872) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 918828891648401546) (lf 1008905283517022260) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 64324987412517) (lf 8265006130714777223212) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990867) (lf 91268592222216) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 107764488110136) (lf 2007157) (lf 2007157))) (node (node (lf 954862087049461892) (lf 7527136352371890192400) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 466999) (lf 954875276826345544) (lf 466999) (lf 466999)) (node (lf 1827037) (lf 8560172032700990390284) (lf 1827037) (lf 1827037)) (node (lf 1720439936224313406) (lf 8707908145663846449220) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 253979) (lf 1134990677303214104) (lf 253979) (lf 253979)) (node (lf 516151) (lf 10403102742) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 1153030366190682132) (lf 1925283) (lf 1925283)) (lf 3473729))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 138553498501216) (lf 59926403964965) (lf 59926403964965)) (node (lf 5167947789) (lf 1130533263338471512) (lf 5167947789) (lf 5167947789)) (node (lf 130307497500845) (lf 107763145932836) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911371) (lf 954875284275494988) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025301) (lf 8265006131814288850990) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 7305739390291907379208) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513849524) (lf 129755660517446) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615985488019) (lf 105563317338136) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897460) (lf 9298167936022699835476) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321749) (lf 8781388847497343172622) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 1153056757825585222) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140077751713934) (lf 95669054717996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187618913452064) (lf 138005219033120) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 15906676901) (lf 135249997512726) (lf 15906676901) (lf 15906676901)) (lf 3244369))) (node (node (node (lf 79791760533807327459983364) (lf 15033172003) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062952877763625100) (lf 8264952079822667284510) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731143) (lf 5534689829625983565832) (lf 7449731143) (lf 7449731143)) (node (lf 7449731119) (lf 9002902910864219226148) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731789) (lf 94567664025616) (lf 2214731789) (lf 2214731789)) (node (lf 65424633159703) (lf 8264961099116549947444) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577667223) (lf 8560262102494514708488) (lf 16577667223) (lf 16577667223)) (node (lf 7852597337) (lf 17181818990) (lf 7852597337) (lf 7852597337))) (node (node (lf 31337759301641) (lf 6641602569237720039448) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056381) (lf 1130531058946473992) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 7969885230639977381902) (lf 6510338079) (lf 6510338079)) (node (lf 3490079) (lf 1153055660864077932) (lf 3490079) (lf 3490079))) (node (node (lf 417827) (lf 11677581358) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 12349300792) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1044925280483049504) (lf 16040911015) (lf 16040911015)) (lf 3260771)))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 131953610063926) (lf 100617059360903) (lf 100617059360903)) (node (lf 126457193447558) (lf 2097403) (lf 126457193447558) (lf 126457193447558)) (node (lf 15772246187) (lf 1062950674377408544) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887797121270329483274) (lf 918841537910636588) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1466419) (lf 1008893184392675358) (lf 1466419) (lf 1466419)) (node (lf 7584096329) (lf 882780298318970888) (lf 7584096329) (lf 7584096329)) (node (lf 132507124990184) (lf 7305793449980110340134) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46732801122309) (lf 9297933711458680799248) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076626847213796245654) (lf 9298077847537477845046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 972854491231813644) (lf 15101272277) (lf 15101272277)) (node (lf 141304224719069) (lf 9076897063737167347768) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 119307280507017) (lf 864774696573861912) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559213) (lf 1130494775867523092) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 101165002326036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 11074117765) (lf 11074117765)) (node (lf 7046733833) (lf 116561923440716) (lf 7046733833) (lf 7046733833)) (node (lf 57729259970569) (lf 140750642962500) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057873069) (lf 140751984590880) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 25840603766799) (lf 954863187500105782) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 8265060173910305767468) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 9002758780282980319240) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566517) (lf 129754720993336) (lf 8389566517) (lf 8389566517))) (node (node (lf 17044108140551) (lf 8855355968876922372112) (lf 17044108140551) (lf 17044108140551)) (node (lf 4362543157) (lf 131948912164936) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 9003056020057410568204) (lf 1810587) (lf 1810587)) (node (lf 141303419248833) (lf 9003074065242245660740) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1269899) (lf 94568603549726) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 137999849668640) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 1153049057888632852) (lf 1876069) (lf 1876069)) (lf 3178821))) (node (node (node (lf 10134610055) (lf 12885450816) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856059404) (lf 7822194193255813709854) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886871749) (lf 1130533264412213352) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 129753378816036) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783705509597364358) (lf 138551552344142) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759956) (lf 1135002771931070510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 1153022668803866632) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974963) (lf 129756868477016) (lf 974963) (lf 974963))) (node (node (lf 10671546503) (lf 116558433779736) (lf 10671546503) (lf 10671546503)) (node (lf 105565532881048) (lf 85221278220296) (lf 105565532881048) (lf 105565532881048)) (node (lf 8389369941) (lf 107761669537806) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 9076843038133824847960) (lf 3211529) (lf 3211529))) (node (node (lf 35736342749201) (lf 11543314476) (lf 35736342749201) (lf 35736342749201)) (node (lf 1153027620231151800) (lf 11007123492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 8560172038198548529174) (lf 7047274567) (lf 7047274567)) (lf 3391829))) (node (node (node (lf 684626317392527492) (lf 16107462768) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11142112669538808283150) (lf 7822239229252087496734) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 61028197523471) (lf 7231790284410349322248) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436268774) (lf 1153049058962374692) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 79724123619464) (lf 105562780467216) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104703966975552176150) (lf 954862082686779444) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577519767) (lf 8707908112678497615880) (lf 16577519767) (lf 16577519767)) (node (lf 1693418338862825560) (lf 8560172056890246201400) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 31338296188949) (lf 6715398552731947221016) (lf 31338296188949) (lf 31338296188949)) (node (lf 2056383) (lf 140747891343368) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 675621310113693716) (lf 1843423) (lf 1843423)) (lf 3227941)) (node (node (lf 1466531) (lf 138550143057966) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 13288824902) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9076870068535266164902) (lf 828753594659684384) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211631))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 12080234548) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 16846225512) (lf 117111747289221) (lf 117111747289221)) (node (lf 860233) (lf 14496235552) (lf 860233) (lf 860233))) (node (node (lf 9597722763) (lf 16913031292) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 864777995108745246) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510207049) (lf 6789077433839769534472) (lf 6510207049) (lf 6510207049)) (node (lf 131407344877742) (lf 118758396592166) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3422740499) (lf 123154966773776) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 1008905279020580916) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568620961942) (lf 1153051256106614792) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1693417238545760312) (lf 8781541992974418231352) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 31338296188937) (lf 8264925054926368129048) (lf 31338296188937) (lf 31338296188937)) (node (lf 2056363) (lf 1130531059214909452) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517664) (lf 972858889278324756) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457325))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 116561118134336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286983) (lf 140754334187576) (lf 5973286983) (lf 5973286983)) (node (lf 68727060930637) (lf 1044942872669356064) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95117487743109) (lf 810743601377476654) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282405043) (lf 9298239963929923944478) (lf 12282405043) (lf 12282405043)) (node (lf 12396716463577138528272) (lf 140746615422984) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7986896979) (lf 8560262118987189125158) (lf 7986896979) (lf 7986896979))) (node (node (lf 117108257235077) (lf 8855220860888101011472) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655861) (lf 9298167919530025418806) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 101164465455116) (lf 778333) (lf 778333)) (node (lf 9445872513900345000124) (lf 9002902928456405270596) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119309428007049) (lf 954846689523990552) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564735) (lf 1130537656821645332) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 9002839851673342902292) (lf 1876131) (lf 1876131)) (lf 3440955))) (node (node (node (lf 1006706695) (lf 11543085091) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 15033172046) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 1130531063107223622) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823949) (lf 140753863868448) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 25840603750407) (lf 105564055650368) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716973740197) (lf 7527082325669036064814) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974708232082422267924) (lf 127552476479496) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664576181) (lf 118760409858116) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10268893331) (lf 9298167898639304491024) (lf 10268893331) (lf 10268893331)) (node (lf 532537) (lf 1135030259721961544) (lf 532537) (lf 532537)) (node (lf 1728715) (lf 738668406630514702) (lf 1728715) (lf 1728715)) (node (lf 141303352131776) (lf 9002983994349209714758) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 86441664369572064459407374) (lf 10603790366) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 138001863180320) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 828744798566613014) (lf 6778560549) (lf 6778560549)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 13691805772) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 783713201815928862) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 140754334679156) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 7969822192339821985828) (lf 7584211023) (lf 7584211023))) (node (node (lf 18143082831885) (lf 7084234350616960499728) (lf 18143082831885) (lf 18143082831885)) (node (lf 31339772796967) (lf 1008901980485697582) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564352199) (lf 9002893888271801679880) (lf 14564352199) (lf 14564352199)) (node (lf 135805928259766) (lf 130857453863016) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18143619768341) (lf 7084261376612771282968) (lf 18143619768341) (lf 18143619768341)) (node (lf 516139) (lf 882790748243132424) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 17181032462) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 1153055659521900632) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293657) (lf 131952938975276) (lf 53330676293657) (lf 53330676293657)) (node (lf 565315) (lf 140754334023716) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 8781695096670051434518) (lf 6912794663) (lf 6912794663)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 138550545711156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1026932878448541828) (lf 15973179502) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638249700) (lf 16375513120) (lf 15638249700) (lf 15638249700))) (node (node (lf 13624500363) (lf 1008895937332641822) (lf 13624500363) (lf 13624500363)) (node (lf 131404458745999) (lf 1080950779504295966) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510206993) (lf 8559964864919107715080) (lf 6510206993) (lf 6510206993)) (node (lf 7584194665) (lf 134151559610406) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013723795) (lf 6715326490739862650896) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 8265006136212335362102) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 78074720927756) (lf 53332287332377) (lf 53332287332377)) (node (lf 2072701) (lf 9002983986652628320312) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210772) (lf 8264952076524132401176) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4362575925) (lf 891797947900542990) (lf 4362575925) (lf 4362575925)) (node (lf 123709958095064) (lf 90169885884436) (lf 123709958095064) (lf 123709958095064)) (lf 3506479))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 2617548809) (lf 13690830920) (lf 2617548809) (lf 2617548809)) (node (lf 48933166964745) (lf 1130522266879852612) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930162339885) (lf 972886377069330464) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 774698310208405636) (lf 1135002774548742190) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308953267) (lf 8264952087519248678956) (lf 16308953267) (lf 16308953267)) (node (lf 1745107) (lf 8560027915313891016712) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 1153049059096592422) (lf 16577880243) (lf 16577880243))) (node (node (lf 954846693886673028) (lf 9297969740255699828752) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558553) (lf 8265096213702441074752) (lf 35737953558553) (lf 35737953558553)) (node (lf 778267) (lf 130851279847436) (lf 778267) (lf 778267)) (node (lf 210014640652350) (lf 9002983993249698086980) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7969822186296669536392) (lf 9298077831044803428376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 532543) (lf 137998775877654) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 8560172037099036901396) (lf 1892515) (lf 1892515)) (lf 3375425))) (node (node (node (lf 4764852231) (lf 13087653934) (lf 4764852231) (lf 4764852231)) (node (lf 11745452171) (lf 131955623329876) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 140754334302278) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 8707610890496253411364) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 87420906365063) (lf 1135012670153392192) (lf 87420906365063) (lf 87420906365063)) (node (lf 103916265447573) (lf 8264961095818015064110) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007239381) (lf 135249057988616) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664330421) (lf 17181474884) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615582834823) (lf 95667712540696) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107974297) (lf 1135019264605536332) (lf 101717107974297) (lf 101717107974297)) (node (lf 1663131) (lf 1044913185855111182) (lf 1663131) (lf 1663131)) (node (lf 3326211) (lf 1153049061244076102) (lf 3326211) (lf 3326211))) (node (node (lf 999886538786652302) (lf 123155906297886) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806208975238779568160) (lf 138004279394336) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241445) (lf 1153011674626949142) (lf 15638241445) (lf 15638241445)) (lf 3457357))) (node (node (node (lf 40133852274697) (lf 14228414548) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062944631225090188) (lf 6715425577628246376478) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464460) (lf 8559928836122088685576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449960495) (lf 8707745998485074772004) (lf 7449960495) (lf 7449960495))) (node (node (lf 2214731791) (lf 8855121781696298680336) (lf 2214731791) (lf 2214731791)) (node (lf 30239992635415) (lf 8855392014166615818286) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967054487) (lf 8707754990291166740488) (lf 14967054487) (lf 14967054487)) (node (lf 7986815065) (lf 130857722298476) (lf 7986815065) (lf 7986815065))) (node (node (lf 18143619768329) (lf 7822131139562495524888) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548467) (lf 972862740790706184) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 7969876223440722624526) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 1153055660595642472) (lf 3359007) (lf 3359007))) (node (node (lf 303139) (lf 105564793733166) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1130522264866586662) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 747687700647411744) (lf 15638257831) (lf 15638257831)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 12214452278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 16510050422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 891813885987192864) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217707533) (lf 819749701120606252) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 8265060166213724373022) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5167980561) (lf 747672307484590088) (lf 5167980561) (lf 5167980561)) (node (lf 141303419363561) (lf 8560118003799113007142) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 9297870661063897497616) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1135007169977581622) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 7305586270103599759372) (lf 6510288969) (lf 6510288969)) (node (lf 1711436585126035516) (lf 9076843020541638803512) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 101715094462613) (lf 8264961083723387158552) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107765) (lf 698140415546802196) (lf 8389107765) (lf 8389107765)) (node (lf 140752589652184) (lf 6789149498030877360148) (lf 140752589652184) (lf 140752589652184)) (lf 3424565))) (node (node (node (lf 11074084997) (lf 878301992559493136) (lf 11074084997) (lf 11074084997)) (node (lf 7046750217) (lf 16107044936) (lf 7046750217) (lf 7046750217)) (node (lf 4899512329) (lf 1130534361507938372) (lf 4899512329) (lf 4899512329)) (node (lf 110016824881924623227781164) (lf 1044953867785797664) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 918828891447050372) (lf 1080962877555081268) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638464533) (lf 1080958476085690412) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 6789149491433807593480) (lf 1728659) (lf 1728659)) (node (lf 7852679221) (lf 108863999754296) (lf 7852679221) (lf 7852679221))) (node (node (lf 954862087250813060) (lf 7822284257551779889168) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825655833) (lf 1008918473160097864) (lf 3825655833) (lf 3825655833)) (node (lf 1810643) (lf 9002893890470824935436) (lf 1810643) (lf 1810643)) (node (lf 141304224686305) (lf 9003056050843736145988) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 221203) (lf 8265096191712208519192) (lf 221203) (lf 221203)) (node (lf 4228243487) (lf 16845553686) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 8560262109091584475156) (lf 1990851) (lf 1990851)) (lf 3506497))) (node (node (node (lf 10134560903) (lf 12215148598) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 138554572243056) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315496973) (lf 1130537661385048152) (lf 7315496973) (lf 7315496973)) (node (lf 139104127393965) (lf 108862657576996) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911367) (lf 1080976073842098252) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322458773) (lf 8855301942174068244526) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 7969822176946659196936) (lf 121510330671253) (lf 121510330671253)) (node (lf 1103514964915290292) (lf 130855172161606) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671546515) (lf 10201137176) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495992472) (lf 9298239993616737894484) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321741) (lf 9002749776382260445198) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 8707908156658962727000) (lf 3547567) (lf 3547567))) (node (node (lf 18144022437905) (lf 98967589650476) (lf 18144022437905) (lf 18144022437905)) (node (lf 141300197744825) (lf 17181138976) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 8560117995003019984918) (lf 16443547845) (lf 16443547845)) (lf 3260753))) (node (node (node (lf 84122371432583) (lf 15033720928) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 9297969747952281223198) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 666607513789169672) (lf 5302181903) (lf 5302181903)) (node (lf 110620845065368920025317422) (lf 8560262117887677497380) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731785) (lf 95667175669776) (lf 2214731785) (lf 2214731785)) (node (lf 93694038668630720082395158) (lf 7822284277342989189172) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16577618119) (lf 8707836055084459556872) (lf 16577618119) (lf 16577618119)) (node (lf 7852597305) (lf 17181884534) (lf 7852597305) (lf 7852597305))) (node (node (lf 48929945346057) (lf 7527046284777389129752) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564851) (lf 1130534357481406472) (lf 1564851) (lf 1564851)) (node (lf 778319) (lf 8560181040999756775438) (lf 778319) (lf 778319)) (node (lf 3522847) (lf 1153055660998295662) (lf 3522847) (lf 3522847))) (node (node (lf 1351843) (lf 116559910174766) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 16845832248) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 1071946878649925664) (lf 16577781959) (lf 16577781959)) (lf 3309923)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 138550679928886) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899528773) (lf 1130511270958104632) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023324234301610) (lf 1098979471933243424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797121270329483268) (lf 1008900885470511148) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3691421747) (lf 1080950779504345118) (lf 3691421747) (lf 3691421747)) (node (lf 6510157841) (lf 891787497707929608) (lf 6510157841) (lf 6510157841)) (node (lf 140753663541484) (lf 8707745999584586399782) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 99516071190675) (lf 6715398548333900709904) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 954863182198456374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368537) (lf 1062926485121400844) (lf 14564368537) (lf 14564368537)) (node (lf 141304224653533) (lf 1153056756886061112) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 119309428007063) (lf 8265006119719660945432) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980123837) (lf 10403086356) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 127553281785876) (lf 1892581) (lf 1892581)) (lf 3473719))) (node (node (node (lf 13221601413) (lf 783715955561054232) (lf 13221601413) (lf 13221601413)) (node (lf 7046897673) (lf 123158993305676) (lf 7046897673) (lf 7046897673)) (node (lf 7047159881) (lf 140754334285892) (lf 7047159881) (lf 7047159881)) (node (lf 139104127639757) (lf 1071984262045827104) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43432789811215) (lf 1008906383028650038) (lf 43432789811215) (lf 43432789811215)) (node (lf 93089501971846011145191444) (lf 1008900880974069804) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 101164197019656) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 130854232637496) (lf 7852564533) (lf 7852564533))) (node (node (lf 30238650343447) (lf 9298077826646756917264) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639449) (lf 138546787237960) (lf 3825639449) (lf 3825639449)) (node (lf 1827027) (lf 1153051256375050252) (lf 1827027) (lf 1827027)) (node (lf 141304157569248) (lf 1153051260133146692) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1302559) (lf 95668115193886) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1269792) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 1153051256911921172) (lf 7047258181) (lf 7047258181)) (lf 3195205))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 8264916051025648255006) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 1130534363923857512) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368015970476) (lf 130852890460196) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 783713206245908618) (lf 1135039060579942512) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002839869819446395028) (lf 918829986730311726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 7305793433487435923464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974951) (lf 134154915053656) (lf 974951) (lf 974951))) (node (node (lf 12282224791) (lf 123155503644696) (lf 12282224791) (lf 12282224791)) (node (lf 516157) (lf 738675560167014408) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 108861181181966) (lf 8389369933) (lf 8389369933)) (node (lf 3326217) (lf 1153049062452035672) (lf 3326217) (lf 3326217))) (node (node (lf 53328528793617) (lf 112161729380396) (lf 53328528793617) (lf 53328528793617)) (node (lf 1153027620231151800) (lf 16845668388) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 1153029266813255702) (lf 7986864231) (lf 7986864231)) (lf 3424597))) (node (node (node (lf 79174032212100) (lf 16107044931) (lf 79174032212100) (lf 79174032212100)) (node (lf 11142328850567594852390) (lf 8264961087021922041886) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5302231113) (lf 7305577260705321746440) (lf 5302231113) (lf 5302231113)) (node (lf 1080995317913796782) (lf 1153052357497307172) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731948684) (lf 9664266256) (lf 9731948684) (lf 9731948684)) (node (lf 93696104730989123407757334) (lf 1008905279020531764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568621060294) (lf 8781695088973470040072) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1693418338862825528) (lf 8781532985775163473976) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 48930482233365) (lf 7084333434206809341976) (lf 48930482233365) (lf 48930482233365)) (node (lf 1466539) (lf 140754333794312) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 6789077440436839301140) (lf 15101321375) (lf 15101321375)) (lf 3309861)) (node (node (lf 1351717) (lf 100067638165556) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 16845946950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1044926379994693664) (lf 1908841) (lf 1908841)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p30393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134483a4fa987da3ea22f2c5e5083143360ce831f80ae020218ec31d06ee0c7a059c03301f202ca865c5cb0c1d4326005800702c51d9e3ff876685c7018420e42df85c60dbc16f50c78ac243162be858ea00f019c80350c3829a16042814e199c322bec1cc8aaa9c330e4c1c78391156106360c08d85030638620c0c181031a361a860c3390db142fe85f90c11bea08e470d50c1847a08fc6f950bf9946326c11d8c94a17b07dc01e820ea1770eb42ba90568db30d2c1a3898c8dab042409646638db2168c36a465f8cc6168432f50b98aca1cdc2c94787900a1e1a598c6bd0d822cc285bc7410b29085e2ed8216899b13342a850b5810e02ba859c6a90bae1b4a858c6870d3942be2b28740a15b0f0c18b50ab8b3e42a62d0867ea14f14344ae4d3d812e28fa69dcd3d1a761bdc69c4d3d8df61be469e50a58d523f9a059c0870165428e3848742a143195c39f4111837204442a85099877e40722cbc729213116562cb85350b29427e39e86828f5720cc1b587bb0f55427617d909b905a1e76407879ca133257c84bc1d7139d425684a909703d2077c4b35097a12a25c40ee899ea12b075c0f281e31511424e1368275049602c2848c6e7062a1402847c30f0a0142361df867e87cb0f940f481e512a9422e2bf858ea11342240f181dd129542264aa81d71389421e04380b0896312c43595085810e036a825c0ef01ea343a770cee12095420e0fd824b004542061df83da9ecb179c20bc3e9082d3c467b286f70dea3c427b2cf1d0df63d9283fc3e900a6106283ec2a7071531be0778c6ea0f71bb43758f0c9a63010c097494583f217d42dd492f8106015407f492b928a24bc35d892a928b1af436089448ebb205c3ae481581ea34c23e3d0710fa11d6e3e388150eb541e660a86e91831308e221842916d92e9e1248290856f308c15b8ba6a0ef130c40f87df901e1f7a83ac3ed00721042356c5bb0e161ab42a8481b87560f323a8c81b0ea21fac2c35073903e203638087538ea620321ffc3e707fd41c640a87c6a0df37c470482311bf541b64df81db129d41ae51089c703b2255a6bfc05700f92e5e0bd816f030e35fa5adc2910d012d665cb8b5b02ce2d625cbc17b02de2e5a834c3970e25419e2f48608a0cb07e42fa85bb002e08a2830c70b20c1418e1f385bf086a0ffa830c6ab0aa10366124808b01b1417e36787268173042409740b5816a002405c4fab878a3eaa82bd0570b0d41760da83b3027e070a82dc1b5076e03240e2503f875640fa362c6cb0d8a16ea82cc3990c621c5a82bc3d120ab1fb43f787b683a306e40e8505392c2075c4e8472983ca077c4a543e592be078c51441378ad61ca2098c131001604da1f1c1f7006e17641698214810b0f941b683e2810702140038082a0a3010c206504f8e6641367c487e88ed7203c3b5504b9db63aec3798eea9dc3412c75c86f11dc1412e37d86ef1d8541262e6840aa08f07e41858228a08b17bc1145043855e0e2a820c56708dd40fe1c983d0a07b0e8c1d28216a0770fb40fb8045004540e62e98463081540de2e98463082540d6124826a97272e545c98550a067176c022840e8f871f9c3e150318bda40ba085c10b071502460de8090a007023406d476fa0061dba817c3ef083940b62f985fb0525409e1f79026a04340843b7502b8cca0a5a814c6170cf9409e2fd841ca04b17e4114422b83f208aa811c10902c5408641487e8a03f04840938022a03b092414b501b8ace137280cc1f90bf608aa80bc4af09c51d8e4038762a02b0e7c1f047fb900e1fea809c5651485404635486d0a01f158c235500d8aca0e8c805c7090e51402640b87bea00f17ec1144785903a1e12802cf930fd5400e4148818a0030e747e94fff837206f406d4ffd8c063b9a7fdc6bd072e1c527fcc6030402396a7fbc60300da331a7fac797101e207a7f9c5f10cf9209e41388290f253fc612482929fdf167c37346138c261bd437b8e188c27386c37c8e368c2318442cf86129c3f387c71d86fb1c813fb62d585b10cf93fae2cf85a10cf93fa62bb8f989fcf17c43734fe58bd21842401c06d19311d563aa88029fc73e2440c472d8aee199c3964fe1873a0f6a7efc3531f0d3f761b082fa9fb70cf41e64fd986420dfc14d4fd783f607f41c54fd59fa20f3a7e9c24904e13f461ea87329f07199c7c14fcf889615427e6c709074a195c3954fcb8dd61ba471b4fc980aa01fc00480da9f8f017406d47598eb21e6417d4fc59f660f3a7e1cfb307993f061ab8e02822304440e84795903a1e527dfc3f107e615427dec0ad041209ca7ddc2c71f693ee61538fb49f6f0e4c51c4fb584920e841c54fb39f261ec27d8c95703c623fa7d7c21b1bf53eb609481b29f5706e40a581d09f53175c20846858e620f541e946838d0616a434240e1817e3e3206fc0df002203823dcc833079a1d5e3ab87b89f4f19a4370872e9f4b199c2bb86e10e593e8e3998fa185063e7e417878d900a1e327cec6691f3715ec3994f998cce1cca3c4c8290f113e5e084802283a706e40e94f95895e137a7c9c81d10353e463d78f8f90521dba7c6c579036a199c1dd8733038a3e2e41887758fde1dd27c4c829104d3e1e1cd83da9f0b0e841364f83875e15dc3998f8187a20f5641388290f5d0f4e1ea835f07a53dfe0da8575075a070a7bec44908d1) (ReplayFast.packedGroup 6 0x2922047c08f0c3a11328e4c2e1238f0dfc13651c58aba1aec38a51c38dc23de28e0c67513f546fe7f18714a37b1c048ddc753105946e61df83e0a36f0efc14b44cb899615428dac7931f1246c28d9c57723630ed48d7c6e10e6146b62be91ac8feb034c3fa51ad8a3a16428d5c0d3052d46a63a9881ea34f00dc04051a58bee10728d1c5d90421468640f87530e0d467e2268550a33b09ac1268658a337137c26d919980861ffa8cbc5b10cb13e1e1de834d1f0d465626a8662a3270104107519182721b6c18d518f8b9e08428c6c211041e167c0038226a3170ef41a883de91c723ac47280c911c546262e79187806e084a8c2c15301013e5e02e8f96a2070a9c881512980be44a28c1c58103a14606894828d02be038a8bfc06122291f9e02f87e6880300a421d8400a1b34364029516b8bb645aa8bec58103a545ee0038214a2f300ec09a504780c6411a8bbc013025945d602085d905ae08528b9c03f081945c62ed8045082545be1de8fdea2db16c42d086d6a2d7011420847d589d6139c2a844a78faa129c22790329053010c414516985a208528b3c0652061171e2e383fe8893112430f5165854e0c6a8b1c5ed219545861728354a2bf17b4307515d8bde183a2f0c5e1009a009c23a80f3082e1d6e3ad8074a2b7069c0404d7f833a35fa8acc0f900fd455e01b807ea2ab176410a5153854e0f0c18d51518a6a140a8a7c59f042545361d08fd2a29702ac236514982523e528a3c147022945160a29082a287066c28251418b9e084a89fc53f0b1d44f60cd831e880312fc200513b80ae01fa89cc05500fd44de2ed8214a26b0e741ed913386f209c2898c581039d44be2ed8212a25b015c0cd807aa25700dc107447380b601fa236c46d0a7211ca894c28d0bea08aa3f3c28d0fcd1f4e1a883da8fa30ef41ee45998056115425387d30fa240248388598a24f0a9c16c51258bf2089a891c2510b75136626c8412a24316a432c50e78bd2439a3e3c0530f8e129288fc3bf07bd44762b084dca18f158c234412382460452402c02b100943061b68320a17700e484bc5cd081d42462a08592a0f7016404050638bd6183a82fc3c103991fb63f68e529fb3130459a4e1f8a82163a6aac57f039d20a626c8fa8903b17a4875481787863f622ccc3ff0b32105a407c1d912b512a62548052900f177420b44a98f8e12a2402c45520c51ffe2e9840e8ff31a5c30847f78e7a02123fac57f03a51fbe23b84751aa91fb672d82351c911f9e2fa82268fcb03bc6a847e38bf242423f0c1e12175184e3098e1e8f770f2486044198dd241ea0c3c1e5212d06060c38180840f1c2482f41c5836a07120f7c1ef040d0ff61f383fc88070f9c20141c7836a071a0e1c1b503850fa61f484188eef1eec3bb47ad8fde1fb23b6c7ef0ed91d3e3d6874e8ebf1eb43af47a58fce1e923a6c7e70e991f3e40287ce8f0720143c14797901e1e5a3d3c81d0f4d1d2e40e874a8f5320a43d4479990521e62152c7ff05491dee3ff877a8fab201c3ea4761902e1d822cec7f90b391f6e3fb859c8fb31fd42ce45338fca14ca3d4c7e10a651e9e3f18532895b1f6c25647a58fb212b21b5c7a906d51e463d3836a8e971e941b542a58f220a92002c74b00091d363a680048e9f1d3c0024f658a3a431a171c3ef05c5085e0fb821689631c2c258405380a63d9209bc709026d416e2bc905aa0a30fb48284fe1877e3f8281ec1f7207940e61f69038a06f0fb481b504987da4122809c563202504560dd81148d671c2c359422783f2089a112c1f9044911361f8844c9eff07847bf421583ee0852108c1f70421084e0fb8212844707e4111440d87da1032209c3ed0825187e386861e8e4f1c2439347258e121c92391c7090e450ac60fe82b0841f07dc10741cf8372073a0eac1b903a907360dc81cc8e571c24395440f87da103a205c3ed08150c560318314a1c3018c870501980ce4062819c3ed20653f362b58fcca2370dfc1bc8318a2330d641cd835aa22f12bc27f42758286008a137c26f06e209d288ac5f3205d444e30b8658859f174c1674fb987863ee2888c0590fb9443e225846ea21b0c041c5510b80724332874c08d01b9409603d800901b90c560fc831520491f760fc90e889af20743ee44cd89ae1332200c3e70801440e1d1838aa1cb1744872500783f20c2c80350e98bf243a23fec04301711fce0d091028cef19dc2ce87fd102e1fca884c56709bd441e2f6841d87de016c20e51058346440e01a8080a1c7173426990e28f4720a43d1836aa20317ac30785a30dcd1da63d6876889cb068c27250ff8d521b9a87ec1f9200d43ee0ca8080a08b07e482244e5806a01ea270c4e10a6e139287cc69720cd10461f68410a1ef0dfc14850f586e20a42878c5ef21d50b3e1f690f085930b3c164838a820b04140a050f38b5a16bc011430386060e2a878c03f08ce103a232c46508be1542877c8170fe61672114c1f9045143b62f690eb8b9a183a3aec75d00e943a618682288d031a4c2f48680a1cf1a4c81450e387da438a872c6a90e361b423dfc25107151d763ae87bea1c7010c20850e18bde411a86fc5e90d0d17961f485e4a1bb001c00b85d709a2104286dc4d3025d436680487c8a1af1504234450789de13a42a845058a0a14fc28350d580ce409a869c51f21a312bc28150cf8bae)) (q (ReplayFast.packedGroup 6 0x495e34486030682495a932c7390109498e7349261842217642ea872aa4bf1b9c775525d86a602128d7c573235d496e2af9058a4b315f42c944c58fbe131292bc6111d75495610e90aca4a70ebc1e652518cc63d9a927c6490c7a16ea926c0790205492e1d7873085d30ba44e347d3877a1f4a924c79b0f3a1e647c9882d10121c5c39787050c4219942ff869a90231eb440852479f12487e2b991b0a18b1b8438042e985d2431451051d7874a475a906c5630b1d482e053920aa2c33e247ccc57907763e62862d16105d241ac90390c50a42487c50186bd241a28e290fd2070a421ad490f8a330d7628e42be92458aca163a90fc3470742481c09482dd054e487a862c2e9240e41ac29090c4a4871d5c920c3470799486e3348732a417028401150c5875a0ba4835920703ba23fc90d8a03248228c41d0920b23ae3edc862520b8b2a28dc3a08565213e120c51750c58742475c51c920b1466157438a88191f12431439991b10a7614f433a8a131f7227c2920c5791461486e174920720d6486c91e509f8156195c84f523f8a8211ba91ed20b1465486e174920720d61484174920720d60eb491e85370a6a159451c91e110323e242bd91b10e62486c509523d85d24314903520d86720e3c906523b8ba6104290fd21f142545861749161240d48d614f86c305ed4586174916120d548be40c8f89243315ec8d851a98aba1c048d48714a2c348bc90c832305d245841d0921f8a4248d490f5239879a48de7d98716a43f28dc0ee88ff216e1594919858f145e150432b921ea46b0ecc8eb8fb70af61ee48d85161a4320ba48b05233890628c2918c0ab020548be1748a20a45b086417c42f7872e0bda915c5210b29475e2b291d6a453175c20752278bea0892912c57b24471b843989221a3761bfa905c5612415487e055846ea43b3d94519521b8db6054c281521985d2481c191906b2432154c2b0856514420eb47db8a13146628e41a78a030d863f0e7e18714a4330ba4903920920d5485e2598114a42b08bc7445213843a034414852118eae204a8ebc73723ad48361d68a310af24834907c7370b29483651b83cd0f5e3e247cc520b8a464312904c5212189481e51081e1146947ae40c8ffa8f4309ac2ea821485ef0b0c3cb881f0e290ba61ce82f705d20f6c1de8a130d1218448f542f78f420d4450987a106a60d4419182f705d148161ce91b885ef1a242bd83bb14060a7c30186e123fa1cc44f8882d04920efc3ce875305f20bec382821902720a4c148917f05ed47fe257850085ef142c7f68fe70a090ba62bd83bb0f420e74174918b07c202141df832306a647fc50942e9a40a0ba43d082f706a20d4c50992031471481639c8a3685ef28e417b839d07b60ef450992038af646c44158f93146a47ce2ac8ffb14050bde1ce83db077a284c51c839d07b60ddc2bd83bb23621b84415882d1f261e743a982f723e628d42ac8a3302520b7435a871506c20cd4900c21b05f10bde35d8a350a1a0cd438042e98af60eec3d0839d05d2462c17b8a3714261fdc1f0832306a60efc8ffca0313e247f614f86e104360be43ce882d23610bde1ce87a105d2462c0428a1306460d4c8dc8a0313e20a7c17b51fb8afa14842c851f98dc2142c38042e98af60eec3d0873d05d20d4451b91f90e661cc433386e1162547e639d873d0f420ba41a88353146e0c8c41687531472284c50186e10d7a47ba8fbc603105a1d4c3ce882b077606d4370829f0e960bdc17d82f90e0a1bfc1228add0272086428586c105260a445a1857d095e45fc28051f580ee038a174c73d146e3f842bd83bb05d247a439942e9a3e619a417451f39fc227c2174c73b05d228e28f5c603066a3aea84fce1f08dd0ba6174882f0f1a20ac7c983bb073a427c1ed837706f20ef41388a130c4247cc07f83630176086c143509f905e1e344158f9307760e748f588ff017a0a0c12283db04e20ddc31091f285d320ac7c98fe1073a0f6c1bb83bd23ea28bc05588310eea20bc3c6857b077623fc50980bd038e0a14174909f1d7d47ce38b87130aba1ad435e91f2a3d70d8c8f588fea3eb157c3138ffb0e221ad435d91f39466280c8f8c12905b90bde2bd83bb0cd2086c399882d105e1e743c682f703820a128f7c6030dfd47b602f8022a3d702f414151e98cd2199c56c4afd8d761af457e51e780aa038a3cfc78d0f3d1e863d08956a3af193480551d58d763f7637091bd23611e860b281db23aa475c8358fdd0f4228d28efc3370dc246c435d851523791e8639e83e123720ef43fb857b077627c4509813f23ca1e843ba91dea3cb086c19186e105fd469e02a91a6a3c7193c8edc0ab04e13f767ee80ab146e28d42b183bb0af6476c07f80bb0e6620ac4188f930eea071c09f8a130afa3d947c385931466280c39d8a3923c315747fd4fdd945e28d451b91db0af60eec399882b105a20c47c9879d0eea478404283db0e760ef451c8a130abe189c09f83370dc23f7438b51e187760c8c8f0873b1472157c3138ffb0e2e280c1b08f87142604fc37082faa3c315ec1dd83e123720ef44f88a13027e477e0e391dd819228c28edc6671461476616a86629677032459d51d783ae23fa8eac39d20d5474e2bf8faaa3a30e7c8dc47f5878e1fd28e7c3bb0e623e2c0e251cd8cea1cca8e5c82b23833e4c7fd461da382) (ReplayFast.packedGroup 6 0x3c42f2c75b0bc9026e02680250372026c9498bb50bca05a43ad475d841a00940018c051706409c5b1823d0eba2f740208b9ea04f08340018c05006e2f74118902717d11d760dd81bd047a08fc11b8bdd17ea2fa481d900700962fe45da843d02d22014079875ca2bb0824135404b809a012c0248bfd17d2401c5da50f3847e08f45fa916917b908360018c05037606f4106802303ee07e4468cbdd04622fa2106cb830a9e14f41f683ef17f22ff42358455083e2342001c20d18361d8c0014c1b837606f487947c184f62fa23b1c5c90ec50836001820d17f217240dc915f17fa107c3e04c138b52198244dc5c90c1d083600185c9008a00e45ee820d16c51f160dc87c183da2efa3b1c60d0d32306a106c22f22ba2fa2001c89b00062fe4022803917ba2d8c11e822f180a43c45f440039706302444d8373070a09c42a7853d07ea170c22c8471252e095c5ee8041173e0fd429e854b000608442ec8c1309c6130451e4003806e2d8c1068003087a1094602915f17f9000e01b8b63004a0ffc3e087c50ec61d7c94c8003013703c45df400380ea000c04d529980822e7c01b8b6302f62efa94bc53d0a9e0fd42388b83181211641b9838504e2277a94ac41f16d54a4e18590c8a52315d48d74105809205a4082528f8bde089a44dc373070a09c42a7853d18122e0c947846f17ba095c22b889aa51f2e0c604854f037614f40de81f72076008c2388bf908b2219a946c1bb037a084c0fb85a5004541ae1d683ce913706ec0de889b113a008a103c5690746081a323c1e920d518ee31d86470b754a2e0f388e0a513055c0ae8022a50f141428484af0a494a161278296a4fb0fb41f884688c8b191431c85baa4e71b1c36685baa4df15cc90f904d0b0d49a612380c123ed495e1e2858102be0742921c5ab0b3e1b5a91ec3c502960732903c581029a073a901c581029a07428fbc3b90cea3e8a8f9c3c502b607328d7c1c5204340842c3506b83be2712174c41f086e33520f6c1ed05d241aa73cc6190899393e1dd927285d307b44e382e9240d32c66588e79046e393a14cc0610a110a5614c8379052941662ab90588ef7192c23442e983da271c174877a9ed7446c149477b944227743bd852107220eb4518920f146e3e645a3d24310651dee51083ad168e15ec7b588191f121cc436d857d0a42054c3bd858e9ed7288451c89dd0722471491e4b4793ba284c90c8a2114260cc41c883ad0f712d0e33a8282966f1af41cc86290e26207c41087970f0e49a256dc6bd0d822d0a4d3cec12346394a0f6c2e9138e269c0f68adb146e1cf49154b158aca49ba57fc6751f421cd256dcb3715b60dbc1b6839b1472480c5098351146a15d48f988191f120eec7b54adb966e27743e98b47010a0f841918353074e0efc8d78b1515b62bfc2bd91fca35f46bc5014b478fa62d1c19a8a12968f1f4c5a383bf07ae284c3e986e113e2086c7618e85236b17e41124b478fa60f6c7ef832314060e548d78b47162a1af42bd829f040246d416051af942647dc1ca83b3053e46bc10082c0a35f46bc3c952258ab23fea8fbc6bd14712cde4ee8a37073e1f4c0da8739010a46e41f08353074e280c4f88a13072a15ec59b51e9a25204028eec4b702293dae39886db24ad2cde12387aa962f00d403f41ed83da23fc2488a3095bb0e7c80547d7873e1cec1f0477b8a6e140a0f6c9a7138e0ba40f689dc87bf0e6c1a983de894b017c11141eda3ba07b48dc91e923721a2434186890c22180c7b541eda3ba2cdc93e873b105e1d544158f930b0603940b283c915ba18a41cc871703da157c3bd87d70c061a4433384a495bb2c5c9128adc962f1f4c58b83bf24ee42045808323072a47da93ed27d06a215ec7cc91b1162549f68ee908123d23e6a262c4c5103d495e0a9831a9f370eec7cd52258af60eec12386690e6620bc3c6828301922cfa8eed1dd0736495c50151dd87b21a249124b378d122cdc8ee83d9244b18443018eeca3bb0e7c3448b3b8e7e021259bc9dd24fa1884314862b16760c8c1a88a1307662cdc2ba8a2f1472180c2b5872b0d6a488a59bc3b3166e2d1c2b586030e561ad49124b3ba102477456d83b7048e15ec3348733105e1e3459d8282a3bb15d484089f1076e091c3348733105e1e348ee8282a4fb49f48408a350aea27c41db86690e6620bc3aa92838c061a4293ed28306a60d443448611064628bc5018a13072a0a7c1009285147249f435e8ff4a50b180c7728ff90ca208428d7cf89235d4a0e24c8a34a5031a2439f4f9d876e3e7293fc39504020d04162527d8c521c5c2ac8a34a4f717541095277877e3f7a937c73b201549262af87168f571b8414f87ab0e61475610e8358934f269c4e382e9077649bc4ee91d514720e7c39d91b9146247a44f88fe9048e03247d051d5a4de0e648ea882b1f26471490e51e59f1247567cc8a30934f28dc4e3857b05d249bc39e85950fee142c19192770aa615942b0927b07360d348dc8a1323ca26ac8ea89a6a3cb0c8c1dd813f13ba28e44f886e1073249248f2527b940604c43318957147228cc35e92798236370293bc9c724de49d639e9258a4e73e2c0e3502b817640aa936d26d050549c62ea8210a4df255c0ed8a348f231e743c8526d8eea1e3a935c21b04f93fd67fa82c0a35b15848d652698402096c933c3690581))) (q (q (ReplayFast.packedGroup 6 0xb6c16e804104251db63b687b6a5cf157c51f52e58552008a971c3a11f6a3f5c15585baa4db416c1db926c982f016460b52e185264b6414b52df8a7a153c953846ea2473f5c891838aa5bb2c8405f8a7ea5b70eb41d48a7ea28300f48a052d587564b5296cc05f04514b5e68c80e91a914b561d48acea5a703cc68c52d185560e2a967c0bd038909ce13982e0a59b0e2c7eb824d0b754ade1d092b6a59735249658ae7017e29a2105c20b04dd4b2e05e80c115394b260e881d3258f017406e52c5807e104a961cc991bf64b0602c82229f7709241d080751f7609aa95fc36904fd4af605f857903894aee104826ea5732f5c7dc52b784da4ad6163838aa5671d5c1e752b1875a0712946c3c507154a2e09c81ac8c3f093430f52698a8e11a2924c627249109ce1bf8272a4cf0e841059223849209b290dc6790cf616ea8f6c3b52445166620f8598a303018c8c0509f8aca427a8e7c3b924352d860eb8b6096d74a345b551c78aee49a259bc1e9251524be1a08b3687d324bc1f4512f8af6473a2f0c42b0bc11e961f587a4895b0fac25642a583ea0a92622c57b1889171e01885c69e23173c10a4f0f9e221ba437886ef1e1d13662eb84d8a1e701148974b15873e2c5210bc045042d41361dd8f8f1f12413286dc3c1240541362bd8c4503861b6c09c8502a04f499c12c50158afe148c2c84d61a0660b3c1354d5b904a1d5c81f4c4587761cc2620c3a302521b3c16e4c3187220f2a176c57b1f1e3e240e182ed0e6130a62b98586982f015414a4c0f8fd2161a5fec34907a50bc67c487330e5e14bc17887a297eb1ce480a4bf18afe1cf42c94be98b0e41343984be3888e156c2994bdd82960f1418b4bdb83a607b25dac293052e021c8f64b9f8742471c16d4b8f87264712231c657026d0b9e1d4824707960dac173827c85ff1174231855085fb0bfc1b282fc89b3010c26c4b8b98da358411b8d5a970735446ad822f18d917760dd81bd0bb92d860ed8906925f10c421e8c2891b7001c81747cd80ba038a3e0c05525691d8e0f0894a8ebf10dc2158c288d0323e408d88e08bbb07dc01e8022882f16fc1ff40759812012e3b1804b253601d4446800300ce009e3b1804b253601d4446800300be018c5fe8b8b08ee009a03acc05047a2f72025c68116c5009e3b187c111b62ed45fe8c05009608f42ee8bdd082e175444687cd000603c45c1875f000e009c03a90f302d22e7a3e0cc05047e2fd23b1c7630d0224bc446800300ca01748738c0f17162ff4001805d06f6018c1c2829101e211f43e080fb12451d8e497888d00061a041c2837b03721d8c2f685ef0bd201a41498b8e911b00f4446492f8d0224bc4884b5f8b92305a497c5ef0ec524465f48bdd045e2d8a077c0ef08f20704489490f8086436a407c68d16791f7640787dd16e523460ed8a46918f181c0f6480f901e2fc41178be2901f08dc11e8bda8fbb2d841188b5e8f8b31142128c308eb7054c0d646818eb62fd43e2868100ee1d6c1c0837b0fba016418b8055177e0dcc1ed8bb5171606e40e080ef12220cb4487468186f61f1402a838500b20a4402d8007177e1d6c1b983db101e020c07f888d11a21a04463488d8baa099c10947c5800600cc040800300664a5c60d9027177e0dec3ad837307b606ec2a2853d037a06e43e2802303f2234403f860d256a1a6434985932062231c44647c5977e0dec3ad837307b614f43e2920910be078443d47dd977e06ec0de8057000600cc81387dd11a207e45fc802307de0c7c0dc819d18811f7602b800300664a5c60d860e8f8b06e4422475b8a8a152c49781a703364ac43ee892f0336069c2a2854b0f8a17243ad47c5a5624acc1f787c511a14ad607c8002a56724bc0cd85450a96069c28052b1925e069c0cd805b0a8a152c280492f925e4ac402b8bb4a563000c957c0330101409e133902696d72dac622492f925e4ab6003803300054aae84488e0a52f06ec0de9296925f24bc09c837306f60e04040805911a21724831861106421a641f0835a91a32344602492f8baa084c133892f00054aa61c28373037a02c405a803d04d94a9e2a7853d037a02d4057803f08d11f160dd81bd0f89203e0dc8a25101e272a952c57b03894a8e00380e2a543017c07144a988ea12a2624cf91079d2e3e08180de91b730142188bfc918f2e3c23c84771891223644688c703c2236a94fc85b1076079c43b529d8f620f2a5c9c7870f691f763ee8502971f153c2a2853d0a962e4c23a8b8ea1b706ec86d529b97d208dc60252998af648647c5905ca5270fa45b940f1977e000c5c180f101ce2d8c02a8b8a988307b4616cc2d2526108c21c8c40985b30a4618842d18594a4e9498c44a52f16942d38022a5271084628528d885210d46145027806e4a3260bc6990c153006433887b090221b2340c6170d012fe60dd81bd07da00e40114b6b883e30c2402c5d30072103a3e2c1f7006e008a3aec4e3098221ca3add0630a051b562f7860a87d32dac2118b66841b1a542f890288137010c36a404d8c2e2512001c003180a013421f87c480a30c34373404d800630145c181b9180208343ae8bfd0bba01345b18039006e2fe45ee8423047608c45fa8be9034e201494987bd176a41c402883e8809b009411e823f086208dc0268bdd17ea2fa402087dd173e305c04d8165177e) (ReplayFast.packedGroup 6 0x4d0464c806d132e1b847084d5d8e120e8495b826d0a7a0b4c395498787623e9a228c3dd069a0d4c9328987244e11424c3c3dd1fee2efc843834d06a6036438483a125924bfc96e871b039600d499c8d5c88a3086411292c1258617bc0368451130d4bfe1ee9087069a0d4c96492dd041200cc13752dd87ba0d341a980e5225a01ec9af93769fef421c9ac4987930e3fdc57852cf8742118c39282d321250b1e6688e93045e39920e5c3a1058e072a965ccab046232d2932d08717ea0362843c3dd07ae384a7fec41322e200fc13543dd9fc20f727c6c5ad0b6619f26b1d12f0dc23e326aec3a104124d6a6a2c3350696265a228c9b90cd23ff21eec3a126aa03641ee8a6924ca2a94334845114d20b9410d936f044a489c96085ef19963afc11f8ee687bb19e41ee84519f0e4d921eec1b501b20e8407287390c9a081c09b83dd0e4a0de41d383bd04da09c4567820905ae45c405e92cf210e35143bb8d6308a23572401c5eb26c61b9a06cd34b01b2200c1df83c715120f0c58786e1260e44ba823c06d027e0ccc6e3933b19353c7e3708f1e90074c8c06c83bd0782200c25292ca900703641de83c110060d4c96e904725fd4b7696e8acea08f200c1a980d907820ef41eb837901ca4df402a90471f5e4b765349299130d411e5678a7f017a359a401c0d9077a286c33cc3351c0508863338b2c81b34d2c514904726f20d341a9937b01b2092407286790bea088484c937d0176200c96e89708cf30e8406c937907c20d349bd81f9049208a497080170cf21cfa823c0d926f64de41a6835304920394823822126fa3264036895ea6fb0e849a0937ca08f411c96c81cca5bb0eec95287751062486450d4f8d94fe2c9459092dd1f194dee1d083e126f6036412482911fe20e84072873f0d2a4534136908503ee005c33ccbbf0cf14d361dd934ca6fb457403d537ba6f203640dc8ff107420f8439f82490d2a2f0495b53799fc20362987c2a7062d036698780d9264208641a9834d2582088c252806326a24dec9618d49017a01b44b840d981b24c8a0e5c26107150366987834d06a6072c06c9377a6ee4de4567898714d204fc6e25379a5fe01546a480bd1f5e29fa9bbc057259103661d0834d06a603949bc937726fa09ac06c92d6a6fb03949a092ff26f72b3c4c38a6900da04fc642537786a60d34072820926ed4de607290c926ef01ec964d2ff2591072e0e5858111594bfe7d78803132d22b60e8805d03a5072e0e5930f06a622b4460cdfb193208bc6f848ad874203949a0826b0b024bfa0e5c8c103724c3c1a688ad074208241688bc10716420c0e581150a7e07420e5c8c1074206e45e0838b04be072c96b53019bf6352413d8e0ca593200c4c341cb8396039446081b907422f0498048c1a61e0e841bf82c704d603942c092c8915b22b47d788c0a68300cc03d4d0f87724d023b7c76f0e2131b663680f31a1d4dd65b28bf7047e301a9b9cc6d01d231a29b8c6d105b54dbe19a8e84a61f4d2c8a2d30f07420f6c56a88cb01ca2f047018bbf26da0a9c1c59145063617e4113805f23e6352405e8a88a28b380c9b682a700c6089c2f78e09047608fc6f88c990412451499d536d8432089496185ef047e3822987c3a107b62b541d083db119603947d78bc11c062efc6fd8b0f04660a9c18b8c9900ae4cec0a2930ea6d717e402f8226a6d301b41998c9aa6cf17ac3735365959e2c949a78a7ea6c7168c30553618cea2d4a9afc1cd204b0154812533b8742015c99d807aa68319d42bb93411f3e1cd29aec23b1bdd4cee104933aa69f0edc9a7535b806609aa9acc3a107c14d5e0728fb9261206f403a80f10046188405692a8a61f0e841c5930f024a420a9a6c24905223fc405d8665269a4a929aac3c107b54d4e14b82910bea4b8e02c82288cf3499c33c867b25c6486a9a8c223094a018c0e652e38e164b8a9a7c669259e4d367c58f9aa6970f24991534999a24b047495347a19244b2933c64924cd4d0633a9340a68b04fc17d53438af641729a0c0c105094cfe1d4832f079d3e0e4dc8f8313654cf60ae81cea67700d416c533986fe0b82299c3930e2912e68518bd888a32c8c58d8a7f0ab612e4228857b0a654cde36d8c44a66b0e444f2533393ca471c52353319fd2291a997c6831c1918d6995834f0c6918de3a38e128c6b0d1c1d783d30f5e3e2450d86e10e6215dc523459b8c6e166c31a427984f21cba991d32314a91d6e1a7875aa65b193c137532b868e380a994c7471c414c9e3018e08826f192c09b53258c9e09b28e6c57723994c8e38793218e86384a98fc19f03a14af61d692bca5674acc419531da1fa141298dc7430d454646622919103854c660fe92e4a0573e6c81592a4a62f2f0498b523f8a6a48fa98bcbbf1f714c56386824d07154b3e2bd92ce85e30bc413f531385da4aca13ac14904e94c4605e89f8a61f0e841c582d90412420a986c0df1a9144ee0d9913b035909e61b4827905f14c2e1db81c4a61306ec1548fb4a5df035c97751a98d7614548d45307817e2cb213ec36904f94c1610d89f8a607082484352c983a6021c964530187164bfe0e9808b25914bf636882dca5f7273c95e8a46a5f30d241988996a5ef3e440e252f5a5120742979c21b065a3a12978c37f06e20e1489152ef81aa008a976c11f00454bae15586b2a5d3)) (q (ReplayFast.packedGroup 6 0x1e143a582b504b5118e1d28462a74b1afc1a4898ea7470e941c553a18bae1b5a9cfc5d50cb14e7629391c0a72f18849cb539b86520bea5aac6c116a91ac635884b705614e6632693979a7a1c929cac57715394e4e1ea9218a6d74e4c9b58af8a7270cf41958b0ea6cb0eec9b25391853e0b027eac3af1fa94e3e00c800b01614e3600c80b0a7173e3c7c4902a85ef1b0c2ae811b05ed4e2639f9204a70f0e3c9164279853e09e29c2c11b149949261cb9248a6c34d8457893838cce2b9a9b0c66926c14e0601980b0a6ff0f049bec39d07c109e63708278a45b0ebc99846b78dc21ada35fc33d0686267a35bc3b506560a7c0da857b188a44bc3d5882d017609143ce922d0521167635b86bf0b394dee2f685baa6ef0dbc18d536b86622bd2654c3c519514da635492430dcd4d6e1e08bf4a6af02ec1485331867a0f3a5eec37107b5171691e814b0b8a2f72986c21d05214c1e156838aa5f709247e992cf84da00f47884367847a3aea142cf8f1f1246441bf902a85030a141b38280a597172c30585ab0da544de3ca82c0a10f0ea41e7502b877640aa832c29f105620b43ca879d0ea60b0c17d816d0e013fde2cf86d29f07011489b4e1b8b961b4a69ec27104da26de01e91548c6b424c3a340e18c6a386a06cc0e1136e03641a6863681b303640708f8714524cd44db935b26520d247c14d21807a00ec16c49b7a0ca038498683df136e0c8c51483af07a61ebc7c7925725f526de9868d2120ca0f7c4db4d21a0ca4c341ef8ff6958702d469040e1a10e4d6c6a280e114520f4c1ea92ca81c3038498683a301b22b0c8498d3d1a312b0e843935b26d64b3c6a280e1261a036435a86cf0e360b4c9bb83d31a32382c6f887b304ae1d4c56152cf81c24b3c98652cb875e4cc45295087a61a41941ef89b994a6124452340e181c226e41ad936913733fdc070c0e120ca4c341ef80e501b24b2c64c89b909224d5a070d06501c237161e39202986303b464c40e181c2351406c93071b8a4b6c61889cf25f2421c3d74dc59b8a28a21efc3bf17e903867fb930d20ca0efc1ef873901c14de61d78fe895872acc4bc86e115854dde4cf9373965e2cb4587851523661b848de468587521b842bb8684a44f001c0974d638746489c39540e1939e03845a980bf1ac54dbe2bd83bb03854db61d186cf0ad21caa176c3bb05d94a961dd92a4a6c7101c095901aa61b4c84986835301ca257c036808319314d662b384710a8e138a986d36326412d06986803705b126de7d38e02935326a428d8515168126a64db851113514d1e3019359238937169b58a1b06a6273c4af80e5027e01b46e2934719314dae9ad93699a8a380a9b2c3cf1f224d0a9b1d06526bf0e6c840535b9fee3f7c83283bf1fed4d6628a86bb23414d5e03689b2937301b44dc53558b9e172c16f534ba3120b7a070c0e1148d411602c9044a6770ebc2bb83cf07aa46c299cc66501760a52999c1fb03f20a4a991c7550d214c5e75e8e5304ae349a986c2d924ca084a983c97914be4a6455947bf8e1a1efa856c2892159056e0ad815500454bfe974806305210bce1da857b188a0bcc0e152d18e164b4297cc6e114354ba614b8291192f17d41144c959946325c1188c94a5bb001c06e52cf8746036409b8d211a7b34f44f252cba68200cc00880ae98db4dcc0768c6ca59312bc16784e2a58712dc2a84ac38d6a1b3c380851515854a361c883d0831f1dcc3b5818ea32315ec1dd9190a4db1b848d451919f1e3e248c8526585b2176416e5255854e4a32406c2471019489e16d85d525d12bfe2bb8afea42b0e648e2473590621cd28a2c035025d424e2b5864b0e55421e7c48c4485e30ee43c482f0a0cb27e406c9332a08f057c9874fb5875e0f423ccc05d02c509e61d88f890f3209e43d14259848e0962703cfb307a12d0e1dc80c11685171e22985c69c0b0ee4141c669050532e62b38468995316040af81d4901b19ac93647fb8bf21b9a3bfc3c11fbd1df611d8e888b8b4dac18d459b996e32a411d8cb888a314d426e44018a9214ec26e43dd8dc220343d941ef8e8e402a06cc0d903de19341ee863683df419406c83a103de1cac2b48a4d12be145431941ef87ba11448328e0b01b21c3c1d082530566039416a86c70d9a0b4c6c18df104de00b42e281ef0efa1dfc3fd87c30b361a242008747259d10063678033007e326470284010c671494703459b9c1637c42e2826d049a09bc129859b0c66113c30a90931c1a003c0198945193208bc6fd48cb9196396c90a8cc691974b2c11b823d1c912326896934100b20c8231ac2311bf91146228931701ca1144823863511920f74843899f26d22c3a464c24926fa19e602a8059052118d6823845107ba03643848635119623247da863507ba19e2823c45106ee0f1c1e19065208e421e97c8e02a08f0f74072899f161e411c544506587ba3fde31a8a288cf319e45874fb5854e4d5c0a7c14f24a91146228932b22890b2e1bf82cb04d911461ee8e0308a23e9e1a3834b133d11461ee8e0308a20f14072863515aa2a2405e930c88a3114431a92f888a32b54587936d1f5d0f7606c83dd08a20efc1248d5d0c82194c31092050e720d3438480751f6a072c1558fa720ce41948374fa781b20f7422883bf0492357431087091f760d341a980e505264264970805f0bf2) (q (ReplayFast.packedGroup 6 0x1c342a683890d5a2dec9bd8b7522d610fc5b884d10dd22de2a39c43528dd51c688281a705b951be603937b83ee173c9bd54258e1a1c2c1f79424a74b1c2c38482d32749393e2bd8e4ea6f71c3438583ef26f530ee386854d0712150c29d8c3b18560fbc356546d97b62f1a1ffc45907fd10c6218843d185551ae61f842516fd51a61ba837d0e120f6c3a053678e164d9aa33c43f086a30ba26ac4d50da1519661d86f1183d518e9f793c9120d51863b1895f28bf273c0ec8a28a8bb30946105455885210d46154c21a8aa3082a2dc58f214551663468c10a8af1c3438581f707da176c2dd4c258df61bbc61254558de23162a24cc47186610945ba4949873e512249fc05922ad24f649f89490c6224f249fc62b0c5224fa6f7cc95047a08dc6f747358af60ee482d86750eea1cd2376c3af0ab21bb2a29c64f0d3d2036064880ca8a307440f650878662421a87dc57f078207424dbc2d3136d41fe02b803521f5179e2f3907e8f8715f48ff44038f86100aa27c56709b5489e0099226a89b02ac13752f587824bd2a25c13f076632baa24c73b0e4d3e562b0851d1f292cee1a98b3a8ddb0e4c6148be90fd61fc47c987570a661bb41e751f1854e0d3c8f85447a0e614caa22c39d0fa5510e1c98629246e4a32a20c39f0e7204daa1fc325079950f6484848d120518fe481848711fd112631f8448a8771944365872aa6630e3c99854398b061b0e3a38462898b478436184c4a86f017c94753338776071a8bdc3b917d1089611282230b3e45ea96bc20f0422001c2cf8228a097412c96b52e78ab24b9a8e6c3b9239940562b090148f1f0e1403a862106e609c2173c78f05cd2ed69998bb4a04f0e5481347ab876a1eaaa1ac84503b620f2827c573209e161aa19cce1086a33d2a18c2db10520b62a17c3990e294fde9fb885aa85b14344e65147823e451aa0ac5cd282950ae43986bb110d32e62698cb8a853175c209530b817a4c2aa13c011000e02baa12c5fb0b7540862339020a8470c5427f427384e61032a08d40f19c2504467a542187461caaa0fc57324955076086812ea82707dca095303874209b49818270a837232c1668c0716ca506611b8bea9bf7156451c4c9989362d8624f8a2e8967160c5b041238966048a258cc991c1208dc6fd42ab855612c292ac1b924a9505e326936ca82b00fc208540fa81e3cb42128f42a82707ec1365411884633aaa07c431087a3c82570c5570aaa2b827dac3931f6950362ea8660a81745ac2365147896e451aa04c517145d501e819840b20a2175c16f49a38a32268aa02c5cd0821500e2ab8555147909ce022827296c3165c5b085830b2e23ca5b0cb6111c10b2e1d082caa5a70e8c939872a97d315cc5f44c69a5a603dc07a8c68a8034b4436853ff8ad611a29fece4d20d54fee1db8caea7f302a401141238552048a8a3c2a9228d304e2cf8c12a7d70eb41e846c985a24faa267c5590aae290a258c6c9096103860708df28997133c26552cd87424b329fbc1e110854bde2ac855514a14bb601d92eca58b288c0f089c8a3930e848e447638ec64b144e2876383ce1d8a962c1db12a94ad62e9840aa043174c9624e9786ee0db41704a79868e29e2726c391072627a2725c05b22ad30c66188d48995f15d481081c2995b0eb497b42cd859a4ad22cdccaf1c9632b4118823d0b35392e657823f046a166a656ccad046e392a657ccaf1c9a08b411c859a9c9b3a5c1178cd8995f39a47268233195d2cde2c18b3707ca23f2139c3a1007e010c13953f586fe0dc417052d3a5a632629f9d3f31d0a3a2411f8cb4a7e74fcc6638235197d4fce11b82331d754fc602e805f261d4fbe32388fd03c223ca9f6c5590aae2a629f5d03305a61382972cfd725ca0e2a9f4c05b02014f9e2d5859f0da14dc60fb81fd26e125be28c850d12dd381e1c98e070a654f963038706a6e316e42d393709f8b2e3c1c98fc4a7c73e4c92d4d2b9a56095c72c53e19892071253cc33514f148061d89200a5fb143454a51af8aea0eb48d746a985ba1aa493292fca7bf17fc34e502b9f123e3c12483c320554f76009800702694d960ec9364a7b73e6c3159323a64620ba13fc24704fd47f619391fca7b343cc93890bd08d942a636d84ab0a111b162b486c50e4d419e83385e921514f5e17d909b130d4f56257904ca79b3f8c38b53ad853e4eb29ddc2011cd54ebe1d993aea74b17643694b55a74a2d5458653a58d7a4eea188c31127991afe35f93a515f131ae07a80f718d54b7600492dca7a7066c0e853d18012001c06d4d97842a004c2d182b09b23365c6d282311b2134b66928c69046e34b29e7c603068239a29e6c10f0d5f1abc15852bf84360cd495f9200a79706d44e7452f8a5e47aa9e4ca2903ba273a9e3c60323754f164c391bba3761c12140cf9f05014f0e0a8805503614f0619383b923f94bd62c092f4a77f08dc74953bd8b024342142c3c305094d668d19271217a085c8c99358a7771aec58453b99bf24ede8d192710e494ed61008df0a75318a49d453b384f63a4a9d2c3c927490b0e1c782c28a5f0e5c13ccf8904f214bc8d853b1a1fe1aa47fb46ad8bee1ab29d5c6e30a114d0e9d59342a75f1dcc3ce9344a7571dcc3ce93aaa75b091c1ca874aa7571b849a253a98d7a1c4a9a2c29f06524d1238cc3970e314e9e7c98713056b) (ReplayFast.packedGroup 6 0xb748678599180d014e015916b206600bc2ed90f3070e0dd42a483e3187244240d3808323c61844603402f805e01ec0178bff00563e0c02981f70bb650942ff838880a700ac7c1805305a600bc5b68b7926f60ffc5ba4053805e014c03dd46f17fd014e2ff9374805f00aca2b80530bde4dd401585db18723e0c1698b650e1a0fb43858053128a515c2fc85ef20f200bc62e8c5f174a2f3c446817b0bc22e1a029cb6500f6014c344802f0056515c7c18c2f18164e7c227838917d61a2438485e9182211d460e87c70b061cfa029c02b28ae30bc0528b6500f6301c5f585e9182211d402984a70f9502965b285ff00560e247c1407b805e03cc605888d170900be0178b650056515c05285f121e618841c3837504e217ec2e18045185e01ec2f3837d0a862f6c14d912d01d10a6e2a185490a11029601590f30c420e1c1ba82710b86029434e829b00f616fc524407b80563e0c02283ed070615240fb807a853700ac8798621070e0dd413885fb0536312a2fdc02b21e6392c2f3c0ab20650a6e310802b21e60e1c1ba829b04e101ee02a80f9010e421403d903b04ea4bb408a429b805643cc81980ab1c960a6a2e1c02b21e618841c3837504e200bca2b80450a8617ac5b290bb22d602ac03f808300ae434a2dfc47708ea2e5220bc5430a76516a200c5430a9213fa017c02f00d618840159457082e51bc20085430a9216662f584fe882f00bc03586210bfe100601585db0a9a14ec2a4903322d611bc9ba89b7187244221fecc3909bd0e26035838707120df4a0d937481d32f0c5ea86f1179d0296347868b18bd00be03586210056515c879804507da30bc2a6854306fa14ec2a481f7206611bc05580a522d6100401785e90bea03a45ed84b0805f00ac81990f30a9a14ec310846f014a45ac1ba84d11f060e0c65c82dd1f2a147c055806b28ae0e1c1c4837d005e17ac028941a805f00aca2b8c2f070e150c1be802f05260ff45ed8bc0880300aca2b8f83083613cc091903a87fb0ff420d80dc87fb150c9639286805f00aca2b804507da150c0fb85fb005e017c943928901b503a62f8850925120174842402f8056515c2ed83ed0e1a0e1c385854306fa15244a285f9052e1424031903b02b2088a015c0e921aa00ac074937b2832301a015c02b005e4dec5ff402f805e03a60158bfe805f0ff46038b65005607dc074841707de4e9438581f70802166437a86ef18c2318c9cf802f0bee493a2ccc3ef0e1a15341c485430a7607dc62a8c570baa1ba43568c58882f00dc9d28c2f0a860df41c184f10b86105c866945121fa11545d78b11177a0bd45ea4417806e30bc2a1837d219a51445e8888d17010ff661783fd082e166462f854306fa45fc5ed8bce8b3330bc2a1837d0b3230dc8bf946c8b3300dc1be83830b3243f42df85c380b613c404090cd034e0c6a2dfc1f70b3250942ec8c150dea300a2ccc453006e0fbc9d28c2f0e1a1c2c0fb8c110be616ec2ec859917e616fc37a8bee8b7f2fcc02d853b0a9244145ce84e31fb1166602d8235182a2fdc37a915b1805105e1fe83ef0e1a1c2c0fb8b7516ee17cc2dd85d916f20ffe37486f516f613c45b843fd985e4e9434586650c422fec34e845316710a6e01b8665185e0e1c2a1837d127e44e403f8bed17220a6c02b827b15b224840ea80bf14c503a661a85d5183e30ea017c70d0e125032015c70d100e00ac2f4867d0d2e3072015c80717f600ac2298455005e03a44468695171103a65fd802b08a6302a017d3a5273e3174074802e8057301c9d2802b273e30bc4078c0a805f1c341c3837d0cfa1a0c2fa82908057301c403802b17f64e9461787090b7e03a45c6847707fe2d3c3e49009082e0ff401786bb174103a63f38b8517d600f411b8b6500aa4562015c80717f603a4015404f8bea1a1a015c689009e30bc6058b8d0b8600ac3f387bd17d641c42f340e9900e1a5460e404f809e11dc0748598900f201c608480f8d1e2ce2403d3a517f6201c23a9473185e51c49cf880f18b94d0607c9340a73f1c34384939ea8e751cc5fd888d28ea11545c2547588ea4e946178b32a8e74e945fd869d100f173c23a870d0e12201c32c8c0b28e3114c3458b4c900f30bc599845308aa302c446947087ff013c23b8806805700ac1ff54718d322e22a33d45117b15196a288bc080a31c2c2fc80508803176420051698e121cfa61cc04122d12e865d0917518291006385870922ea10043684b698856107c5b44c2b96da10dc6154c2f985e30e45ff842b16c94e962a6853b08d62234234443188622db42118b6898a7165c259890698670f9459b8906985f30e45ff8c2f18724e94a2a8057002e1c3438585430a9207dc6298c32a74b30bc61c945700ae2ffc2148c478a8615246238c0698a7173c2dd8c478bd61422621cc471867107c6194c2f806e02041ba8383188630bca388f82988730e45fd841f17fd30be01b807f18720e1c1ba8c2f21e640cc8f18611188610fc2138c469887310c2148c52985f30bc219841f188530be6158427185d30e6a398c3928ea51bc01b805b01024e94a3381a709e251929d2cc3928ea51bc01b805b01020dd41c181f70bb63e0ca129471087e4e945f75471a19e51c29d2c23517ee10fc0d38c029873110ca374c1f8de21ba460f93a5187151d60fb947316d2176c2a183ef0a76))))) (q (q (q (ReplayFast.packedGroup 6 0x842d685a507de005c2db829b0f8a1fd42bf85930ac21b4492b87210456342c7bb8f531d6610ac25448dd8206228600b800f0101211645087c4907300840dc87c5053520de0108ba510bd19661de86588fdb15cc8e7477d9ace4ecc77a475d877e3fc23a8ce9104f63bca330c50d24dd19661a691648bcf1fb45e3822d0ef916ce0d391428043008446c887a88631d4438b43f38a32161a03ec519107900862d985a514c6008439e873b0b16162403e865b111a21146048c0b1f7d01f61f9839d14c600842c4858b0e7a179c31080751f7e51a45318017001e01f42d685a507de0fb4304843110c5179e5e7888d2552179c7df43f3873a298c01085890b161cec39e85b30b4a2f3c05586590bce1ef40dc837b07e60f6a2f3c38717550fce01083d70e7a1cec2d985a514c6162c2c48bcf015619645e283ef07da0fcc5d48ff10f7a1b545b5886287e7298c00b800f003a038c8ad81008043298c2d683ef0042005c2db83f3003a496429a875d0bce0e74902937f07c2038c04283bd02021b9c0d381630a11179e92c85650ac216942db86d1178a0fbc2b185b3001e0fb400e8661016e1a7c4228f511a7e3dcc79f8f7508ea11542f388dc8ebb49642b1801d001e02c42b285610b4a16dc3688535106e2e043ae48378b5a005c2db801d073a48141f080dd077a412c3738839106e1b845e4475d978a16cc2d286610d3e21143ae8f74979710a42218cde80fb069c03e4bc9978a0fbc7bc84751ea92d9e23c8e328ebf0fbc1f6875f252a2d9a5b4cb6918552e062908a62834b06945c04bc591b221ec5e285631f1a223434a9258978b2f145e88bc917952f4646c887b0b6616b43fa8686979f005c0018fbf06ea0e1c015826a9797236414d887a979307b4436847f10cd2f1e74282311d752f1641a8867090a21b25e1c0d319512ef624981ec89ab135416c47d187361f425d7c2011a452de606988d491bf4f347cd48d990da121c43148a588aa114c68f489d875a4a32422c89d11be229431588d88f8b2de442243e987d21f125d5c02b04d91f163e29292886310c4a244ba980560e1c1ba826c974f0e4c82b4b9da0aa0f3a3bdc5530ef62e725d2c1e710792e868e087ea973b155c433481190221c1a392c3a50c9a1c925cac2011ca52e462ff8706971b15ac3bd4add8ad21ce43268adc971308049e74ab78c9a488a459c3c10e7e0f82439c739040d21667d9906a8fa30d343e848558d76212a427c3412775212e1c98fc28ebb069439085610ace3002390c1a50eba22cc4258021001e04bc439883d109e2adc43d81e710be0f04a15872107c1213e1f68db10b6616942b285630cc236fc22986bb11b1212e45985b30b4a0fb4439883d109613040be811b1e022154427885f03ce21ec2b28563110e198443386311e7d213e2d6801707da0e6c8dc834d109e08a442c821b1d4122ce41e88b3156e21ec9bf81e710bd22ce2b2942a8e4315ac2d2800f003a40f41d287210746212c05b8855023636546df82571a251d761f68e2d0042003c097887309823632212c3b9209d06960d28fbf0eba10945eb81b90b262ada3aec3ed187a0fcc26d8c5b097a21ca212c3ed034a3efc61e83ef189a06e43ae81a316fa2f5c21281ec8ebb0fb461e83f30eba2ea20d2c38306ea00ac5318b87034a2e240158be707da30fc1f98bab09c622ca5c4c3ef189e0df41f681a3033251aca3341a585c2069416d4b8790c60fbc62783ed002e003c040946a97030fc41f98c6518ce15425bdc1390db614123bdc3f107da1dea5bcc85f03b220f2450c5650e120fc41f988a095b315f427f48a183722b6244ec89d11ae18c4450489d8c4e18a444e4b778afa14025bac3b32685298e531886296e30f048be4b6d8e121d025a6ced51cae095c6944b4586f209aa588c3bf174d298e5a28a63101e2c425a2c43314c52c461f783ed084e10fc7914ad98afe154255bd43510f5298e2d685a507de298c55b860f1e852ade1f78a6307da10d47904a638b5a169430783ed0852107c7964949a81e10bc222843b1e4524fe210842d19c522ce26082bd1165248621c8cec91ab0f1c0e9488d8ac649f214dc86307de223446a829b083e2f2246ac3ef1796108c4078bce85371f2c1f883f3053616242c5855085370fbc407829a911b0fbc1f68bc71c5a388c5e284270f7a3892407c5ad0b4a183a403c3ef07da201c71184291c4d201e20f84351c611f2e1f783ed1c5a107c71a41f383e607d43a547c99f1247323e3c3c703a11ef62c585891f7d1bc61cd83e08d5b0ebc1e745fb88ae38a22f3c6bb11a901ee23a807a8bcb076c4b04307860e44322f0c59f0b5219722e3c0590fe51146257845123fd012602485e48b871b3c8f845bf8d3a09bc55b429b853638dc2148e2e8b33137491484de894f12642468b3287ff40cc05590f287fb124c24e848716990e2624992c4853710fc2138e3081d315842c740a5810a0f6c1cf873e80f7107c86c85c680a7180c3038b44805f15944a4402b80563e0c879804506ea0e0c017807b00a6433c269903305ba069c040808300aa02ac07f405380a600aca2b80a501d217e4079cbeb046a2fda074c053014a30940298c21014b01ec017802b0bb614ec2a483e307f901ee01585db20ea00ba029c02f28de00aca2b8f8300a601ec83f8c4680f70dd42a183830a92) (ReplayFast.packedGroup 6 0x37c2580c29f2735250e3679148927b127c24e8487128524763708932923724f448c891b0c4e2472026c297009a0a4257ec93f19bd02c6008800701612b6e1e087d6956331240e14aad82523e52555c2a7069e0b72224c2510891298e1e380d3039925d631888d6928b0d2483548dd8b96404246cd0550b0d235e1c9923707a1177612485dc8edb092480e85dd85223f4c2ee826a8137137c04d84da84cb064c3b683ce831f063c0e1426184c209941c548a18d9e4b249b6488d87264faa443c5550b0d22062be911690f7158c2c9486d807e408420985d70e55022630c80890899003e0078f9690cf003c97a4863801e4b3241ec00f25a520de00793188fc7003c97246c5801e1b120adc00f02b509d600782748c8b003c977463b801e448a2f1c00f25e116fe0078bb4809b003c02645bb801e493a2a6c00f24351396007928888d7003c80f4431801e1912201c00f0c750e0e007927286eb003c9054227801e420a0f8c00f1289067600785ba8047003c01140f3a05e16a4226407b8ab215cc218404f9f622882018c03100f603cc3f18059033a1394018807b03e20df41c184e3009e016411390cd221600cc1c38375005609ac2ff854d0a761c242358c130bc651642df419d89ca00c403d81f1106e17fc86a8403007201641be8383010201640ce84e2809f1c34027483780f6435461144e589ca1f8e03d85ff00624dd2272cc1d006207c403d802b06ea150c1be838300b21f8c1ed90a3107a139416c80830a460674a288836907b1fd40f68bc08fc743541be837507b6428c2ff8403007201642908080898b1574262461580721032271d1250636088a26ac02b1775105e3e4881883e307c403d8031082e1c2c2a185490fc6517220bd0d503e10ae67f18c4483e307c403d42b7a34a1402059c6632166137203dc03100f600ac5fb8bdf04722d9203dcc0700623074015837506fa0e0c1ed807b05b6135420b407b983a00c460382b706fa0dd41ed802b070e01ec15c8b6d0d3209b486680330bc6275a03dcc1d00620df41ba83db082e0df4384870b183a386c018837507b61d0c30a807b0b9a00e47ca841080f730741be803106ea0f6c5b69107016617bc03d40b3983a00c415b837d06ea0f6c5b686990a7615342348697220e1854384870b1c361524271802b070e09b470c8743070620f418b831b00b24a3c36d82970a4202cc2f1897515622ab4555885f869246a241ed2e300f520e619793648c2b0df41ba83db16da438c200910700f71a5c34c807b10bd0ade38587090566386c15b80350572068c8bb9105056d0ae61be837507b6105a15bc02b056e2f845f282bb17350ade15b82b9057a2e8a2f1c02b17be2e1412b8c0a80f701ec5ff440180b24412028c3f113c900c6018805103e100c60188c0683e300ac033cbdf04622faa028c0310802150c1be8c0700a22f042f18bdb03e210d4221806717f62d9401c915a8bc7150c1be917f225207c4185945080a3300c37780511831100601884008b7b4f8c3d84401880200ac2a1837d180e2f7c60885bd17fe11d411e8b65222230645e094510dc20c2c58945bd8802150c1be900728c9100ea2a8c42880343540f8cc0708522ffa018c03121aa20e2018cc1d0e1a0e1c1be8401006217b48bf869716b500c62f6854d0a76152401890ed16be432c26d84691806302c5fd8c1508a610cc25e8b34806313c427985ed21da2d7c865860f0b7a14ec2a6846907060df4190802b0e122fac6058bdf182230645fd8bb7182a07c42f1861508a600c41f382f50d4a2c743ed86bb0805100660e883d17fe100430886970d32211442f886300f72fac6058c1100f62fea431c1a700560dd41be838321c6433c88582e106420d6242fc02b17bd21160158beb17be08bc5b24401880220f65ff9367061e17ac41e90eb083e2fea41ec54306fa519241cc5430a924384028850889ab00ac38583750e120e0c2e584d51c3520de384866317a62b6c57e8b00906b003c1e18249054e3ee498481bd0f1e348401193f12619203e1bf837105b1201e0b780488e431c844f247cb801e028c9fc47c58f8a371c64d81691b091f165cb8c7b02ce321a3deccd5085233622eec00f0baa0132253c00f0bba000a1fec3fd094e2ce23bdc44f092612042538b3c8ebf4b1451f4721937a07844ed43f1937a076c4a643ed86c20f3a057d1cd1f16416a03ec34f22a500861a383d2801f236443d8a630a42003a00ec0d32479005e1539190801f1c84010887b002e003c1f883ed003a21b4248848510ce403c44680af0c9e2202010c07d0042217c41b8721107a0d243af84a311011d7e37688870ebe1fc43ab83d28ebf1dec6144721802e20d2304c559174d16de06983c7203916961c785a48b5b3e3c7c48f7f16f6492a2d2c33b079d12a623c904e87df0f1c8d5429b87261f82115c58116f1069621b841f193d005e43185ad0b4a005c3048807045621ec0108845002e1694115887b07de16dc14d86d10afa06921f7c0210e8106960d2856310da12241f7429b845621ec00b80210e820a6c2bf87c487df11fc46b429b907215845c38fbe8457005c2c18863106e00843a387ca802f218c00b887b106e203c403401794c6005c43188a104561d7c3de422b87de0fb45b4401791421a24007801d11ba005c5c691d7016d005e5e2858301ca)) (q (ReplayFast.packedGroup 6 0x156435e90731ff51c8e2e585c90e452f3e1699154979306ec1ba878e978f3e0c236476d87860924148821d0e120e943b68375178306ec983476d874a1c241e182490f1e410c3b64bb7867a227a130c02b04c1250e28f8942914315a4450493f8ef60ff2217c42f127d2ed61ce911e8b870e8c2e14bb38ad650ea5d1c57b2665178e1bc85e2811311840444b9d80562eca5cdc32b20c9232601988c885cf1edc1734b8187624afa139d2b504e52ce60f091ae95ff0e549d4468586621a120e5c02b03952ade1dc8afe859b00ac16646478c8e4f22556c3b32689178e1c385e2918b0ef45fa46b3855e1aca461c2850f5d227e5ce858680970e9432b91da802b227c1d2804b0029227e1d288c283fb02ac996401583f607f400a884c90af21bc42d484d8e124e8a421c89f20d519fe33a8e448c1b07e45d18e9304623bb200ac60d177619fc0fc81f71196069c0cd88430b5e00542dc86e71099210e0d3819b0b5e0054184884c8cff183433f85af0b4e07e40fb860b06b641bc1e2883b90b6210c0ec883a909b40bc282467f8b5e169c0fc81f70cfe182c42683d70bcd213638481898312003233fc39f07c247441de85b90b5e1b9c2da867f109a470c42b48c38c9a504a45cc3a5156d21f61e18320833f067c1ad484d909a19a443e48b1a6463e6a457d41316be006a445d2470f5d220e1e290469103057c9de404b8096504a43bc57f03a121be43b8f65075e220c440883b06920e4c437888b23520764370884324ae215a43bc883110220ec1e4929f02c621da44fc7af1f1e3e2445148819162215c44f86e11101227e45885af0b721b9a440c89f1162215c1988883075207dc45c88af0a3e04a416f86b51102156442548818b5e005443b902f110122be44185a70b7221bc36888ae9173169c2dc86d310a62e0478e48b58a461584845489f91060e4c458885707520cc444f8139029a210c45a88771eca21bc45bd22f171d22d61e493f70aea2ac244fc883116222d443b88b710ae22e435d886f0252147c2d7889f083a06aa45cc55906620ea442548b5916a15f445888570662220c1d485af0b4e16e445b88b90da21b9c86948b9955a215443748b791620f241aa48b19106054c92b8843075a22c4429833d1702216443b884b116b154c90448b183f207f40fb834f261e0db416c812926e121662ac81e107260cf442c8ffa915f1aec78e42579626347c12b8d18915715d482e48a98ab214ca453c51924dd228e95293391f35227e2d785b90dce141244bc50d110d22567c99224912715d428c88918ab2161a445c86f1f8a220a444c5730e650bc6123866905e120fe28788868507156470341638a321bb2033c3af1fa248b200fc3cf24221c12006c5b9001a0ef42d786e70506019c1df83c1002a007c445835302c61b840fc8e911baa086c444813f107d222e2dc800d077a16bc37382830dc20cd47614283801a0ef442b4067801a0ef42d385b903ee019c141870f0da6222c44b88b1111f0804730488b8b4e16e4141870f0da600341de85af0dce019c1df81f71116224c45382010dc23a02445c5a70b721c3c36981f904361b8475847518ab250ba141c00d0782210c0068283077e2132141c8530af600341de83a7050647f40fb8897056b08047324283801a0ef41d383d723fa231439c860c825b19943be40678d6a00341df83bd074e04b40178067112a225c449889f0ae647f2033c6b5025a00341b6806705061caa033c12d0b7200341de85af0dce188435a836d00ce1c9c141c56910a61b04437406787820ef41df86b5005e019c1d385b50b5e1ce41eb908d0ae60a0c46188b1111622a48e78395036a091c15a882a85071b8490f882f0f1a223c0fc88a7116e091c3a88282911f1b841958ec280cf223c45f88ab00ce22d2096c00d11460f041de83bf025a1af4429412d9172224446288af00cf0e540da857b048e1eaa006cb87001a006e0fc81f700ce301a006c00d03f600540fe812d073e0e2c00d8bb7178e0f6a00dc12d001a006c00a81fb03fa0e7c1c58003016e07e40fb891100ea0e7c1ed853d0c421cac2d385b90dae00542a785450b5e4ffc867902f179e066c8ff412d97362f0409683d90b5e169c30786210d462ce443e412d97822ed45cd86210b4e00340fd80150b7207f400d838b0a9614f42a78003016e11a45e4812d0da62f3c0d3910908212f3e006801501012f260068015178f0d4c040412d801a007c0d0812c97832f044244bc58d161cca5e0c3db073607e42dc81f70bce386c429820103ee0d045c08e6a977716bc2d3860a976b2ed40fc81f7058d2ed60fd81fd176a0e2c5dbc1f703f224425dac3d9172d2eae7308e8f045e33325d2c0d305212e6e03a8fd7172e0f645cd8ba510912e9e0fb8e60974b08045d1c1f71cc92e6e1cd8852972f07e40fb8b8d8bce2e1e2d785a70c1d2e167298cbf045e3a125c0c6bd110506260fd81fd073a504c025838a83034fdc43b417b82f605fc0c4818b18f505ee0bd8cd702fa32020bdc18102f6368a5bdcb7b170205bc0bd8d8097032dec640816719192dee0bf818902e631d25b6c7af0afa4f525b5d1cd16d30f5440d4b5b9bde32546ff822f1be92ce64418629109118362d785a703f207dc30685e691b31d2c94e43d391b20f4a451c8950d7a228a59accad07a52c4e705825784ae) (ReplayFast.packedGroup 6 0x136e7c1915509b5347e07985509a371014a274d19a1aa45fc7f84d13803212dc8cf4cb982a601f2658c7f10eae4cc2632c15118c932b63268fd2976f0e3c5db4c958a3214344d84b49855a2132235c50d1691074e2c083c703a607440ab846a952b15542ab8a94991b242448084831205321e3708b8099030cd49004c7b8d8a23ea63ac1530cb1319e24289ca98cb051c011490d8d760cdc7ee48e5921a076c4724c638d82318690f86e1065646f262fc21b05013176370909d243d0a0633a8281239916c62d185b098b715ec9e04c59860e30ec20182928267004c003813298af05a46d5487da3221fa23b3c2a7043e21f2102c5110d821c1a0dbc1b7054220f2101c203040a311a002c1410ece001262ac6530c820602161c6c102360b0a627cfed0561313610d8d0e9897024c8134c498f7246ca623c74d0fb5310e30183410e0d30fe1cc857317f130f6041859a98771c2c8214bff822a008a2cecbff207d0f9e1f3859c800b0f9c002474f87ce1d3a3edc3e70fb530de1f390ee8fb30f9c3ec474d87ce1d325dac0bb02723552352c51b0c021c12181c3bf073a09241818fe08cef188403a85c9073a2ed412490990eba18f42f792d903021c2c18345c187ce0e643f487eb1f123e4c7cd8c45285e1c5c35285df0b82188c33b4c0f8a32303a61ac2850fd1212e35e884a8b8b0a9c2e24c2f894a088c031905e98573e2499b4c258862208a611c0bb162130868e28c1f9fc6487a60ed3af20b930662b18bf0982b0d2444f4bfb875e0e447c091cc97f34714802889697db1ebc3f48819079e224437c88a897cb1ad488442f3877606d47c78f8905e61e8a107c20f23462f925f5c39323620f548434bc984920f0c7dc934d25a22ea410f84308c1b18347da4bc586f246425ddc771105631149b786db0272196200bc3bd069a005a5d3c5d708152e861698f84972f0e7c2724b8d869a4d7a5c3c4b525d52636375871490f316041ba81d490d72e842c34861917a073a1f3c3e710f221ac2438860917b033c065802290ff033c8f9486584360bf2132c11b04c90f9e1f3857d117a2194430887b0e7a21fc244886a917b218423f886a90bb3e6c23c92a487cf0f9c42e48858e7a1652438c5650e7616421f3c57d117a158c4c68861170e147443f887107ce164c39b8884970f483445ec8bd10c92636435848910c1099636084c680df01bc13243e78a220f9a46cc57d17d50bd617a8023080e1372467c6cf1f99233601f8fa8917b3d9445e48c18a0217dc17148bf8aca22fa45ec8bd10e2144443048bf8e6e164245ec8710afa22f443f90b907ce221245ec48310d522ee1988fc4915f1aec83b48a58e7a4df244cc34910df0e4c835486786923f121f5c6bb1c0d0f9e1f383eb0a531aec2ae9077171d13262c091fe898f131c29484c890b7216c06080bd153d216e57480bf14d5215e35a942e909311ac0ea483f8a32267241ec3af048e0e4446c482384920dbc156826d1fa600f4011452d876249aa262c50f23c21314411852d0f5a20fa41dc331066e0cac4c648358aca1caa2fdc5fb11490e261c481ec8f9700ec9c6812e8edb15fc0ad81d08d8b15648e5921e8cb70ebc1c986ed0ab20f3c37986f9237e507a322c64f200118363d78f89075e15cc5e28bec8b77280c4ab811b14650036006876c8b7300345e445b5801a20d22d7c00d0f95003e006800e8b4f0034433454d801a20f2272c00d0d89056e006815a84eb003413a446b801a1912218c00d0b75100e006854c870700345fc4375801a139217ac00d08d507ee006843083f3003420141f7801a0e0a0cec00d06e90606006819c80470034011401b83b6512a00ac045179d00365c38b97001a18342dc80150e6e215a00ac01b172e0054006835d0b5e07ec17a925503ee07e40c042f5972e0054006835d0b6a169c1d083a310de196c44c88cd119e18a417a45b983ee07e48378b97001a005494f45af972e003400a835a85eb07e40fb8ee51cba08c47454181907641ba00ac1f903ee2e342d785a70c1e07dc0fc88cb0336069c00a834f115e060472c82311d0d060600a834f03ee07e446581a710b6066c45785af0b7206043738848830316bc2dc81f70462372c17a86e7030122be0fc85af0b723a2476d8dd310b60bd492f485b9176145c28888bf1eca22f2424c1f903ee232c7488e89034e1bbc743418183ee398a00ac015001b18342d7800d073a22bc0c04015802a216a0c4ce611d1e08c477441818c1a0f5c0c4401583ee07e400a88cb177621241e483550c1a21bc39b8bfb030121260fc81f71181005643783c90c1a0d5400a873717f6060460a4015834e2eec00a83c90c1a169c2dc87471eca1b5c42481f71cb2396c37a8ba6982b16bc2d381f903ee183c837460d970e1832608c3b91f4509960f182649817148c0744c098afe42e2429c2470756214a601ccb118063aac1178cfc980708f41188cba980308041624bff8f921eba5fdc3c52405214e8e686751f412126429820110912fde0648bf3848e3812452c8a51a3517ee45285fa97df045c26f4855868e2152425c33d10952fb62ac88d697d712bc28e850297cf0f1c4264be5a1e601042704be1a1fa508a5efc56b0e55185e35086170d452f6e1d787b91fd1197615691dc8b6316c432e4bd58bb630e25e9c1a720f511ce01c847297a3))) (q (q (ReplayFast.packedGroup 6 0xf6c0ab88bd033a0d649a8820904d609bc1c390110d2a1a642a884b509f213ec2fe8430921b270c4e989cd12de15cc48644cb9b5604b42ab8acb1c160e7456f81b90782160445681d116e20f6c0ab88bd033a14641ac9351041204ac135826f06fe0e1c808869905c2132c6fa4adf83b64162565c1db24ae3e1c4e089d31ff62b1e5cb881889bb43cc8c984dc94c3086c6924333866621924d7c3b92759268e1bc8bf492d72d8448046598d061cfc722412d927e04b44f98659025a36ac4b5935b24ae26bc58e8519099e49ba4b5ca3b015e272232cc12d1b5625ac4c08adf0ae2156438785190b0e49bc3f487eb15963e3c7c48f9314c24dbc622922502721b6c32c8ac692d704b44b59257077215645818675090e268c8274b03935a229c58c496b9b5604b41dc8559160625ac5498675207d2c0e1dc8559015e26b428c9299112645ec6578b190fd61b6c09c8f930cb24894581412d825a18e624089f4825b04b46d58481149618e42b984810aae161c3f48f8921c2495c90f8a16a1c3155c2b985870fd63e4c3f48f89243e489487089c31f0e2702870d17b0db64fec09c90d9942e196450350d78a322532866c51912b529867c992571f0e2982861c51912d9082e324820a92d3145c28c89689dc71fa45cbcf89239a272a4d2c397138104b609686398926120428c89a4825b36ac3bd849313e24d6c39c85570b060ee482786650d3e1a8431c8ee30a4a2e5c2f7812d01764a444e3426185b6188403a8260a14f1fa47c489bf1f3227d2850c519214d3ec6286898482c7058c5214829808620a262ec0071f6119de1da8c5c85870d2416141858d3219da0bdc17b030924f649e943c84cb1454132476d878a1db2449c1db112534a60f38d28a13b077495e4cad874a32b284cc05526813e5e0728f96859b3f8412483bf0f1e0e7416642e787220b9a558c3ad156116b62b985aca11b2ea495b45b5874216d2841c3a50c9a1caa83fc0a7020541c62ac9070a0f70d240648b34a0ef12042ab851920cb15d42c387f10eae226452550598902272a6d5d03d20b241946d59059207a0ebc267907920ee26b42b98c14a0ef41e426783af0ae2305483b50798726290a83bc571075e26044d783930f922fb2838c393182b146460a4daba0b240f46d5906583ce2562474c9ad091e23a26d5d059147640f4246895914820ebc2b889f30cea2fec1a4903f13be3f54a0194171b554166240903d20b2079c4ad5059a08640f42ab851918521fc43ab8bfca08f120452450438902256a60fcc1f24b540f681e8a22a07f1464827503d8902289281dca2b091a2892568c48d15a1311e2ab89c887f709941fd83f9188d4086360811b24fd407e2b88a66a023092c126844ca0130eac9465007a6f227ea802ca2d20b2276a7fac331243e0f547ec4fef86ea07427f1c39316d53f661c8881a9f7b09247de4fd78b4616ac7d9c2491f664b826cbcd9725d1309603a8c250f1d3f4647b80af12053f0e7878f5a9bb308f47324d618072104a493c6690849248e493848d1245190e8198d6104d90c1e124821f0c860c1a62bcc571bb13b5637186e51da93dce7b98504844f089c1354fbfa43e264a7dec21d055e129c1c54fb3842a1a5413647bfa1322c4418087be9eeb087c7ba4fb1801636127d1c71f0c82467a3dfc3bf049221343df867b0e7d1efe1df8249073a1efc1c5867d0d2a2ea27d0c64f21413e5e03a80f1184b188495442af855e087c6124f8d8d822a8a166c2cd04d53b561828ed49f1714d486b4f8186fe04541134f7f8a6e14d42804f7986b20f6a7bbc5a31fdd2b369378acc9eeb1b9418e4f73896a1b9a414c7ff10521caa7aac039006a1372530ca6d244a2982359c4b50d653d4e86a91a506393a1e15b8d3e8cbb056432e46b38dc61aca059c0b309bd37fe28284b51fcd143e4b0850f149d37d672c8e8704623b6a357d2cf04e115261c585490d5e140a321c70b0c862ea2070c0e11bea08d49ae4df59bea08b46ff4f51807250a23d0c39714190636124839d0f4240020c2c18d18ee326c0c28ca09e7f123c2518a489e3b167c890454b8a961522085c1bb02153bce8ce826e8c2f1a8430b8686989f02f4060896c83e30efc1ce90991622313c7f68feb0f7e07c2627c3bf04924ba484c8013189d175613885d504d515262a486b107153b5698a81808e333fd438c4eb38a1a289a4a1c56912853ac61d08fbc9d4314dc93442738816175c1394065895e13fc03290d09d232a6c5c78aa0963f487c58f4e8f8bda1412745c48d14ad3a262868a509d0b495c50b4e8193ee19844f64e6b8ad6153272ec50d148938ce28b850d146538a628b8a38913f0cf41d7889e9c37143444f4e199a7a1caa705cbe70c7d37be2478a24951b145c5464dd58ab228b26e3c555144d2f9e247849f893e28c2460c14d0b0223048614b3d84922f9a49ec48f127a128c59e4d679ace03b46684dbf86ae20ec7104dab871e2812579c1bb2585262e1ab883b26511a0634089048c37186c046844c9077262c41d8af29b47143454d498b9076262a598c16102b2008a57dc3571c41262e1a4833d13152bce4c8834315e52bde5988afb0d762bda6c2c2b10b5608a26c0c3af0fd24c4c3f84d3f8a6e454232ac2a70641190e32a8643030134a61d785a49a4312d42844849878e2122262c11b0989) (ReplayFast.packedGroup 6 0xa16142896c91d315ec5f5479f86661e7c13f48e7940a046c51e43d38a320d241e948998ad21b3c6b148579f26215a3ecc51910d5196e127802287973e441c883ab079518de3ce88648b830d3489345438b524b8224dc24f0d4d0a9615287d887ab1234503430381a64bfc53142ed94c62de42a180d3078e06e4588901d0606018c33d8228825b04b4472416b87260ebc2b986ed0cb62fb43d88f891f262634a0f41639116421a096c12d004a25aa0aec48d147504b609680250c6e0bb40b58163078e034c0e6815d02ae32a42c188e911ce0f520b5c6370b060bb4096802511d21d1c4e4816302d6262c1039403113105ae0b1863705da160c3a3812d004a23a425c890d09361ebc3f485c12806288c103816a893704b431b8583004a23a425c82ed0e8e058c48683c3077615cc7c781c50176126c4a2c24f12dd24361e182490935058e31b8583025a00944748163144517062ba83f285db04b42c180250c6e23a417685c101a632a41eaca23142a277c1a48391243e0f5435648998a3249bc50a45c185da1a242c1812d004a18dc474827713922aec2e083f90f5e288c4ef8391128917064e484cf0b810bb62c1812d004a18dc47482ed195a111c05380a1121a2aea176c12d05da0f1c0698ca9039a057444c42ed899e15cc2c1812d004a18dc47482ed07e524361e380d310f123a6115875e85db18dc09685830e862f5c25c836b1f720bb40bc48e5804a256231bc637004a0ff231bc025025a18dc47488e48c6f04b431b802511ca08ac48648e58c6e009447248e9845623a231bc0250c6e256256fc8950fd512a61dd84a9252118de0968637159708ac7054abb804a272494c8a148c6f009451d86371392133c1dd8519207e11e494845c18776146481f929108f2170253ed3b71cc9234e1cc8c208b832d3c54988d3157615642e0889291cf40740ce83a51fda1772451c99d090a239a44cc24925d100960128e0a908f0d0c1ca8c00804b00942c08b79025920fe2b983af18291eb62c193888f4f17845af4763890a26d2012c02520851d3e7c48f8f26de228c09c931c8d4f0f0c83e463787be04b224dcbd722060daa012c0250902126c481454d8ae22a82256c0cd01a2008a200c02b1f790fe6256828485db15d43f487f11f1e1d5c82e8a111132287a0b5c3ad0b4a22744eb4025804a1d8c0b585830c6d05e61ad82ec82d700940b5854d02d60fe401287630a324a6450883490d4d05ae3a783f9025a160c012876302d60bb43a18cad0c9a029c2009267282e29e42098178880300943b183f902d6155c2b98b190fd21fc47c48757160634a44e242ed94f238820b5c12d004a1d8c1fc874f02d632b4053864d0aea155c2009267282e104c0bc82ed0b0e120464a42ed8fd20bb41a48a1082f305e470e4401825a22e4326883b1c3a3e0c0bcc4531c2905ae09685830e8638840bc816b0fd105e62ba85570b0e120483b883e82d73e3c7c4936f114605e40b581751c7a36342008ca68e9f0fe4012835a8d4f15d42ab801b0b0e1fc43ab8a110d5a0e444ec43f987f241622a6c54d069227122a6c7630a3215cc2ab85870fe21d5c4e283af079e13961c889bc87f304b401283f90aea1d8c2ab8c3507e50fe61fc80250ec6146409685750aae160c2c387e9095b0d747c48f8f07864e2c9b78c451146094409c86db043e07dc5c381fb0a9a4db42928d3e888f1c241e18249074a32b400680a7014203445e0802287f730d42c343f9825a00943b183f90a32160c2ab85750b0e1fac7c987e91f123e3c3a188a31f364a9486a8e3508fa419480243f98b061d0c5eb8bd91f720dae1ae8e21067f0cfc36c41f5a4de29f2012c0250ef504f650e848d142d031624689e0809b4c246ae86210ca601d47dd92d1033a03440264025959604b401281db018900960968acb004a03161ef89d2804b15d4565855707e604b42ba83bf0b061fa47c78f89271641749b788a3188a0dc409c86db004a287c39c911f06b221cc87e85250a09009609683bf0fd24e2c7c48f8f114609441278371048a2b7c142834d043e08743f48f8f26de04ec09e81391f1231147cd92a50aea41743f587ad0aae2c7439c84e502621974011802503ea146406241f58db6120486c40c58bbe135c3ca83bb036a2d8422380c50cda1e9c35383fb072a0dac0fa874d0e9e1f6c25683f904c90fee42383fb13c52d864f0902114892c762408a4a95bf15d41df824927162b7a58cc5870902430a581d21f14dd2b7e2ab8c0e959704b45658adf0a32155c2b9926f0b0e1fac7c9925b244a27647c389d695972b7c1df82490a322b2c3f484812716272a565c557185126de9c591ea92df03fc0808033016d175612490350f1e17540158c5891cb23944ac43878cd62a8213fc3b104fd04b61c3812d13e524360f28900825b0e1c4ac812d1b560f042c081d10272495c1c38a1514764734416879d121909fe10d827e921b0cdc3708864825b04b41c38958825b0e1c09688e583b6272231cc8e503be07944b244cb83b626fa1c3c77b0c7236ac1c3935b0996410a27cc739073e1c943268271136e09b2265cadf02590e1e1c3812d2086132c2408a4b13c2307c50b44cb83b6495c82c4387825a36ac1c3937f15be410a1c3d043025a076c7058dab073a155c2c18acb099615b448681b90782160445681d116e2)) (q (ReplayFast.packedGroup 6 0x203472f425b84b608ac110805104b608ac110895f147e18ac3018a97157f199c4688a9c952f22c42418a9c84b7096c92b879f04b60f041cf8f78935b303450d8987105626bc400cb0509062c1a12dc9ad14be29d45348a97072a091c31586690402096c3c28801250526b64d68abd09062afa4cad30514351ee610d8ae6844308841158683101a3832178cbb514bd08864f28221183e26541788a8924ee29a43349277265d088660f89950f7249dc178898b0c0615ac0f786210441307e5058603276a463c7044c0f9d76463c729499593ca273c4ca895f17eb4a6450d4b4786862bd24cac79f1f0e26524d6c9f9147e19a430193da932b1e7c505895f073e26542b492612769265609893851b05203633493828f3f0bc4514475986c21d62317ca1b13f204fc3cf42f194a60bc44f2425184a23fca1e5c9f90796273a178c2f1045620320f7c3a303dd0bc64ca9335068e494c3d78f890c5e3e2417893791641265692b880d901a4cd44ca87af075e4902461c6db197121d6236846f080e112c011480da66a0eb45a389ac8d971b2c68d47b993f22034523476587160a2c19046518ca239aa3a6c22b13f11b7e87b83208c5f4de457346258f7247322e2c0af160d13761a783c50b890da6523847f146904764609206820b27940028bf5023a263450d83a907221b8408242418dc20ebc1c787b9188904760028bf5008f007499a83af139e011c505811999721b6c082cb471889025646183ce808f00744e7887513ca4cd41d783c305660cf40a9820124821ebc3d887b51f1e3e243c287950f06311436d86df0dba011c5268569095e147c26e85051cb21bac3778e6122c6396a023c20105ca1b0493f90270582047408c809506d20a7412d83210c5e189410c8c370fb609043b2874d020a011c5d14bf597ea27e2600cfd90f5e3e248e68b2097eb27945e4c347178b3f645e0c7af1f1247345234bb5815e2afa5c8c84b148d0f2e523833d0796416a58cc7451631262e4c58a3e930309244c04b698142067463280770361088611088b09363080472f49ada6f2291a4d0c9f91436266e334899983f6261a4c5c98b14a526567c49379153926366e289ce8e9f30ac3a7498b8906291a4c4c37f1789260600e8303878e0c0a4bec0770045047e08f8125004506be03b81ae92f7147c88b496d8c062f02297c32b0a5d25666278983017e2592002c41712be00144b6873d010a25641e0925722320f824acc1ed12f6256230bd3e72196185a4bdc47f12b525de2b2873b0b2525d61cb8950882f25544b6895f000a105c7b292ab12ea25745c788191f12495c4a991b312b525d64b18c092555105e20b89589147091c8fb441792be3d944af800512da105c4ba925711460e4c3fa8977130a26c44ca91cd06622da24bbc97524ae228c3fa8b8f10323e244bb8983236625f24bbcb8f104a1d5c40c8f89072647344c9881a92eb3d944ba894f075e475c4b1895d0d762e3c40c881f1f121d4c4ad857723661cc439989530db619941e18ff1068e25dc28588c7918e1c1a4bbc57d0b1e14dc86a84fe92eb3d948eb896312ba2e3c4b3c81911e33e244c6441792da257c00288f10fea253c4788c0912b6258c4a6841724b523c64ad847f03d9212e123857b109523be198898710661d5c417878d105a1e74370881b06c60d847028bb505f5235e82988ee909719d40648c108f770e3c19e8b6885df0bbc5d1427d866a086c4328c81038209f23c3c5811fdd07ee417878d105a1e746434005800a257c4b6873d1c2500164af896d000a1e1c4aa8959114607ec1e187bb1146157c1d783930492256c2bb83471faa235c42586650c42254498182969147475c4b147bb8fea252c8eb89630af6228c1e1902b269a1ebc10e886f0b721eec1d08bc887db15ec1d686e1066244bc92580bb105a20cc14a879d0eae08641f682f891472fac4a947878f0e2552420c32d13311e1e5fa894b068e380c3b1d25706b507ee4ad878712a500164af896d000a25643b181fb11451d8e3b1894c8f0f15dc5f547638f0e07ec1d7928d0f623e4c92d876311e11e1e39b898b03f725644aa81fb1299097695a90490d4507ee1d7825d0fea252c2b28787075e15ec42081fb01764a94486cf8f0f5e4a32420c787072225449c3833d0f663f543a9857d235a19942c6895d0d42142c3608b908f0f0ebc39b825d92c6157c4ba41fb87461c9c80586cd0d8e100c0fd86a1013317bc14a4005800a266c4bb898117f626b2002c97b000a157c04c897f12e60e4c3188717104a1d5c843925712f9026604c894c820f09e43d74099921a496c40c8f89239a2672002c94f129a0e643188247121a21044b381b5076e496c40c88211f1e0bcc3d1878726de4a9412e8107018e030c04c800492f7257c4b68c01181226844bd898917f626d2600c94b17eb253c057895a921b157c48642e7a0b603243ba82e697b34e4c9c34bd7a566492a561cfed1fce38424c5c98b15852f0622b8690970f38447e58e3b0dde39025a4c3a516912de61658d3c96c340bc17193e8969f0d74353835a96934db470c4b1d84920f0c5a44afda822252457e45f38be6435414a46d986821b624c9c9930662267258cc683160719a477a4abb9d6a11546934991866a26424c6d1cd12b5262e4708097129925b64ac89610906256a486c3ab12e9) (q (ReplayFast.packedGroup 6 0x886144880d1f3a20bc3aa822112da34ba144c99914fd0a1e02386c31315083639c8085020f268c27c410584920efc0c6884d001631741588fed0eb9024e90391471179011e4f2810702ca083402383a3020a424c35a864b26da51040498d4526e6011c082820d0c96041c0b280931a8a0e8c84986b526da0a1c50d8a4d0a2a431440987571fb21d32143c391041a0414a2081070126517c14384170976273a143c20d020a5104083816501263514a2f82888127083408294411452495c082820d2882041ca2f83910126041c1a489cf075e083408283cf0f5e041c0b2944107f227e2049c093020f27941068105288228a40838047041a0e8c08290930d8e1b3435a8391075e257c2d88287029a451c90380cb019e22f408f807903560d1c28585c507ba0f32143c0d3078e298c2018101250a01e413a4107820a0834a208107145104661dd82470cea03243a582ef050d041e10681052882011c1d18107075e0e44a3090930d8e1b3435a864b139e291c42589f90232100c1a38a1b0d3a1b842ff92211889041e0238105041a0e8ca2083030c56267c2d88b2d020e2c3c3708dc5240e2b5405d8ab68c5718ac18140a9a28e481c45e80790152040a315c1bf12be26345e489f88977011c10683a3020a424c36386cd0c96100c224869d1cd617bc1a388428607083408294411452011c10683a3020a424c36386cd0606286c5e489cf13f2100c1f64303875e0e44023895f139e04640c8c9f9015e291a082c10513c9063e39c925c820b011c106810510e64d6c39c925d0fa200149e589cf147e286c52686e1031e474431789f90cea23420c7c5150fa2286c370813f066e0eec2bd936f031e1dcc3bb876b0f3a1d4c0c882fd148e2f8c11b84bb0e0504160828a28820f0914123830315a904160828165020e495c6a2822b178a27e22d8c2a7247a052c43f834f0196047c2d8427d905e1e34416879d076609f2083c107145116c65a081a8820f041c0b28104882f29a494c8ace851309dc5fd83910b8a20e454e4107820e518402383a30e1227e47d385b11c062efc5a7824f051225ba083c41701272f041c88349103501467cf827e808f27945058051041a011c9ad8739073e46e43e98106808f014402380930483147c257811c808f28a40238240864317cc81742f1819a4a12156c6e91cc508461568121242d011e0288047003a48f47d589f9148e02ec2b788a2808f01440498a29139e2e444fc8047147e054c28f84af0d9628d430382110402396c8318e8f0c1d024e028820d01264d6c39c839f23721f4c0838a0a857f3a4c8da8ef6820f286c4e78c5b13f1024e5058a29057e024c083936b13f2034c1aa854b1729041e049936b020e300215fca29012609069b58a1b0482273a049ca0b00a20bc4049801d13f1024e1788051041a0afc3258a29067a0ebc1ca89cf149a27e436083c302a6080492087af0f623e243c287951f36311416090270cca1b6c14e80930d3a0c84878846c85e3495c5c889ce857f05945148105820a28fa028c20d0c564d6c15f8a5f05e22acc5579441000a01445ba42bf8d2208343159441073e1ce49ad8a0b076a00141ca91b90dc227e412382bf139d1e465ba89ce8d230bc450d462b93ca282c514862b05e2286c6a2874d020f0e540838fd88c570bc4a308d451f8117165678b6b16410bc610688c5145227942e282f11f4e0d74a3080d30a962e5450545c585e22f0c1ae8fa707220ebc04a89ce842f024c10b8b128b634cd442189ce85e30bc492b9460879716bc43a4155878a21fc0aa81cc85e328a492b89f905e2171453a42f187960bc210bc21708d908361068a52857f0a7c0da8791155908364f2879f057e0e7c10687d323a249dc2d88667160e2c8410086e10d2218ac8c788031cc518ae58386031ff23b948d1862b17be2d2a348c20124e23fe473185eb16bd16c63cf82bf073e08343e992770c22180c7738feb1fda08447f38ff91dd61b8457a454ba17a44ac07d42bf8f3e083415f916f13410afe106879f0b620d442a5879f041a16c41a88323073e1a4456483950402180c86d8a69057e0f5c53e42bf959e1b8415f8ac88d231e7c10685b106a21a444cd8af48d231e7c10685b106a20e7c341880d1362468c9388bdf135916c6106879f073e1f4c2a58979159216c434849798cd21e9c5da49718c060d0460747a786821a461008603181d152e554899b15650afe14f81b50af647b462287ab0d6a1b04415824515da1e542a5851f0ad22fbc15f45b195920cac567420d841a08ac341880d04b7180c3088ee684432b8c4cc8b1a841b096c3cf839f044225e484091d11f0e0c8c2d8856b0c061a443088a1b0dc23bac1068bdf0d6a47b42bd9394841b083455f8ee68d23180c4b88997077615ec37091ed0e621ad441794210eaa18843488667136516c60288a3f143618ac30186e10b621e9c4018ef08b633b9477585e10b621b9a4bcc9a10f3e3e1c12dc22104b62a5c028425b8f3e25e41cf908106b225e453180d304b621fc0aac155181b16bc07f4a9784421e7c12d8a0b0ad60e7c9308a971ff23f9455f89b0952f3fe44d986671fca26c24bcc79f04422a5c4bc8aaf155201441e083b924ae2acc14f83290b02074409c86e127ad2ed64cc8af4968f0ca45a34a978f3e096c2b5839f24c2282c1008ff920ce) (ReplayFast.packedGroup 6 0x124c51845a792b614fe246896089f312042438a2e81270e840499203014e08245a2426381560e84327826289db0e841e485830c9e478c12684ed0d0e17a498d44ed8e86514a106c3a10c9e478c0ea83790419138e04981250126053403c81aa8947128c2478ae8897b155441f44bb891e27d2223c48f15d5105e18189fc87f3123c50343dd8ab2283a0f7c56b0cae07ba1b5c48f13c10da62478a44862f0e8c3678635040d0c0e2ac816a85eb256c8388a4a85df393497b905685b702ac3278bc703f90b562b382f4858701e40d08bfe855349c48c7869a846f0e5c9d34233846632cc73d82371ca10a1e110943284f30dbc8604233846608c411e8cbc84673ab41178d0083e307c41198235047e32ea119ceab046633f2130cbcd16ba08f45dc4221886610fc2208ce283ef38e465281831b1107c67898cdb046e3a620adcd871afa05dc63b41138086103a082c04b06f20e941ed4047808e0414089815a832302ac32b826f1f06452a0adc047020a118c3a38107874a195c7e681fd23c60dfc1bc914b008a2f3c7c1826122d5041602383a50e12041c0c881b9020a09241f780d3078e2cf496885dd05224c24053819d0bea018c62a884916f214d4a104105832206e40838105008e0e940ad83c126b60f6c7c3832303ee07c4367936d03960b841bf88a104d507c661793610d0607c40b28d9b1c0205fc2928ea883ef011c1d2815b03220f041ed81071f0e04149ad81b90e120b2412581f70256169a0fbc165244e088c0fb41f1a6c207c43dc83b50aee1ccc416875304362bc457686030dc2145438241f7a6c21a0c746930503e32c6c0f88b2483ab029c95d415b820e056c103810502ca3e9c0c881d506b6265474d8581203246d411192c100c614240038cdd283a315a0ead2570321056e0828165008e041c3a3864d282e056c1ad81d50e3a0b2c0fb820922ea06442c08107008e0b2c1d2822106f209c4050837523ba2182110c1910372011c426820d84961e1a0fbc047032206e4083810502ca0e94384826d04de0b6480880a7283a16042a841d5820a011c0c88165020e1d1c0ad835b0c9a0e945cf820903aa0b741bb837f055209c445e80a110f107560838047020a05943a381911f4e505c0ad835b0c9a2e7c10490830a6a286c1d2812f0172004c11181d506f209c49828dd103ee05bc0e780f9196d07de08281651f4e37f20eac047210614d40e8819082b706440dc8107020a059402383a50e120a9c1e29255262a092c0ea81f7041a08245e7815b22ca17e418b420d820e06441e2804703720e941539315020a05940ea81f70d9a1c2492a824b282e193413780a702b6083411091271daa1952110c5ef0bea1a72106c2a705aa04bc8b28221062d075638483a524aa092c1e282a7282e193484185370a6a0834104815b03aa033c7c082d109c60c5a106c26f2392029c05c81d08323041c02383a50e1209e40c8824926be0efc0264191832209e4023820d1342294a13cc9cf020a06440b2946117e906460838047001a3e1c0c84261874a1b3c130936c8443004c892400d8e1200347dc80d10b710646082816528c206444e74107844209e44c58a0b0e72011c3928add020a05949b48131168e04140238add270a286c37081071b5109e60238221077a262c39c937c8443011c110810502ca09e42238a1b050e51843c88a0a850f32b445c803d088e09240dc80d3078e365c59e4279844204140b286bf04f20d5c3a38a1b050e51846df4287808e09241f78fed1fce3c7a13cc047020a059400680d30e8e51841b5422194520884505427582ca3f02110c047020a088496a8275071e27e413c856921061ad450d8a470dc22e6c8e64279820a08844fc833b071e286c526829f058609e43c94275820a0cec1c7822114a627e440d87af1f12261c50d422194520414110925728bd088650589f9075e04145e085a4820b011c082864d044207f48a58275282e45aa13ac105008e08840fe864d229601148aa8fcc84c709bc138820906f2092c13a81d1039a14fc067811f1f0108861b48a3e820b0a1c1108104814b0b4c0524221808e044e32b80ab04de3f3489a83e3020504160238287074a00143e9810526fe48141f0808506f20d4c9cb83dc820b011c1d28287000a1f4c082927706a63f7c1bb8379074e0f04620868304423e148b8811304c62d4c5788b510cea0cd478d84531dfd098e370880d0e5e20b43a986e1066a180c13191ef1dfe1c1425e8aec84430e9431086530e363ff416d82670d06044c1108b5315e22d4433a83351a66115477f422184420bbc534411382262c92131c82f0f1a20b43ce8b8082272c6c53f8acf0cd2180c45884531d92419c7654105808e0e9414380050fa60414053811304c609241df826d042a0ac62cf8feb25c1098e02383a50fa6436c1588263060627e42bd93c11001098e58d81f189062c82089c04701420e943e987090c42098c38f808900ea0fe44c083bf109a07c406880f9033a044c085810f1f4606ac27687d500a6184432192f91c223d3479c841f03d90fe686d83dd85620bbc53f8303953a29d4534857727810bbe406860311610a262b48b48820b011c1d28287000a1f4c3c7810505110886406822085130a1c00290db008e0e943e9828905632a945788b2518b62c2a144c9f9101a1a0c02383a50fa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d459c858701921fc43ab900913c1153628c895489db0de41b683eba3c6382a00ac29b035e024c00a42838d22382a00ac5830f72271400a946113a618bc14184af0252147c88486b5158e14ca141c9cd158e2e3a00ac3eb095e27143dc84ed0252147c88486b50506005470542838c5e0eac2a68a8d0506121c548462f8ab2274a2a6c3ab0506153440144ed938a1ee44b484ec8c13040c07f8055010113b61d5860887d71ee44e28e0b07d613b42b890090f623e4c5fd8e908ae3143452e43eb8d2218bc406862f075615c454d83eb154120fe125883981fe479c08147b98f72204e4e58811890e07b23dcc7b90c964db4400864b26da382c2b98691101a143452e8bfb153520361d5880389ca415a400c55513991ee6543848715091e468238a408c5f15642aa8aa28537024c14d903b03c2274481d81e103850a6e0d7862f0f2240ec14d862b8606295a14dc29b091a0edc285857505ea292c72e85591c0e12bc0948be50c550a6e246829b14951e4631781af207618e43c8879f8a3214344b08943149d1e465248791019229042ab8b388f23292482d80c91f1e2ce43d785552012293c46789e68ee739744a190cc8c73123424e8a308c13272c4e985710c1118be04982ca882f121c54f42cb93a2070e24689ca835f27ac1658093082e06bc0e1835307361c3c2c1862f0c7202147ef83790e7e478c5de89f28edf143435d90c48c7326fc1a9839b0ab218e409489d522de3f7c4f6837724320b7442b882a8c7345bc4fb89d511a627b20e1c2cb035e0d4c1cd84170ab2024c4df85751c1618e4094872f1fbe0ddc1d382d905ba082435a91470a3e2da40d69135027218843b781c28e5f0d4c094839b1fbe0ddc28f872596823eb231cc39b0ab21f4c74044a38b062cea0d7c093094618e200ac4af228e04a41d091e303fa193c2b3901b2212092c10483cb002a31940d74639882e15640b589ee882f0b2c20b89fd031e1c92317c9bf03be23da25ec49d03d9105e0498417094726fc0f089ee882f0b2c20b84a313f9105e20b8093137e27f416589430aea27bc25e85870fd2382c937862f074627b41a7898923c627cc4fa847f13e118be16583ad128612f42ba85870fe21d5c4ea8391248112f62aa89f68977160c0f74447a0aa008220bc093137e27f41658943088e105a251c943088d105e4fd82cb082e250c57080930aea429c2c344178b0607bc4fd8ad10aea1dcc20b44478a1a27da1e9d44102590b2e4f5809307a60b2c4a784cb025a51044df84a313fa0ef4153834d10fa224a165c09307a6253c26584470b0626fc165873f0fa2128a165c519025a12f446786571f9a012ca2682cb06f20b4c25d84a2897b12f425182a7069a226225ec51909460ef4153834d097715d44fb887d110d128e94c89ec888f04b44a784a3137e18e422388930fd2005c31c84470a32156400d891f091e2b32223d441088d0f4e04984bb025a27bc2c1946107a6160ca30862f13de041c325936d0e5e12f44b2898512e61dde2aa875587221f8225ec64b26da27544fb8391097918be2c1862f28c227bc1e9c94f07a615d41d6907113f90f4e536901f0ab20f4a317c12d0b06518431788cf1f9a1ad43aa894f137e15d44fb855507a51d56397897f15ae2b4c2b988870696180c408462f8b060c5c4f7872f0eaa18bc2ba88870ee71fc43ab889d13a91d56535848d14cd12ee25d88f68e9b0e8c09b429b8ab20a6a223c44712511cbe28c8fb08e4b27ec24689f48947128c4914093812618d234dc5ab1fed024e049869a87f30fe431f40a592a2079447c4093812602943bf871e8d8716bc081453fa39a1b0a106c485144907ee8e38a24814b024c705871f014a256c8e6882f0f1a239429f895b0cea3e1c4a9827f041a2532052c12d0e3e0f042c18725288202947c3944103f619d48e6882f0f1a1cbc13f848d14391cbe24689e683f7292433487ed03f63a12392c39b0b0622cc2b9812d07823e1c3928675239a20bc3c6820d0e5e27a413f8a1e8e5f47344158f930cea04b42b98559078216045b881d1115a02ec065815706ea16bc081803908da188438b836318211c963658a17105a1b843ce83330272460a38fca25090e288238ec33721891c0e6f788fc8d9b2384247895a8d9746c450b46c38fda2922052cfcd0cae0294a2646bf940e1234506409381261a6e503848714051a46055864f0d21024e049863593ea121c4f844178792160c20b8897062e27da317caef091a2b92049c0931c1518ae3bd815c8b8b293c2468a4483ab15ac2e240a987920d244c9409383aa1374054809289f3277c24089e088c728542408a168127024c27c89e11fea285a054c0a903ab04b431583c90b0607543a3820708c618d42d341d5825a18bc0ea862a8d23502c0fe462f825a18ac325936d0ae618d44a6895b048e3fd433a8c110c5e254a31ac57303ce18d42aa89e317f6291231ac1e70756305481f83910cea2782315c62b0c6a258c4b083930ae6473c329c8330eae0d1c40d46358c560eac0f3857305ea41c4745462b8792160c3a1862b025a0e84126c64f28a6478c351824d21bd18be05d81548c57393431581e724ae25347fa89528c5715cc1d583d10f5e3e248e682f48b8b1b3c9b684af05fe405a105c48d1495075632681d5282e02ac8a5820b082109661c882588b63) (ReplayFast.packedGroup 6 0xa942c180a303aa07cc09583fb0e860acc0348015062e15d42c387e91f1e0eec8278be926de4a9433286db027202ec40b90d51c6a11f44da86ed13390fee1528583014607540f9812b07fa01a41a682b3002a15d41fd43fd8b0607cc0348317a4de254a152c5b70256252a0f9d441062d07562c18632825714640f982a502561bb494c82b3002a28441e189db0566075400a42f588f22892152c1f325320a940f983bb0aea04ac05182b3002a160c1fe8407062e0bd4224c4871bf5101e2aa83490aea278c1c88fd5148a11e459a43fda5320eec2ba9291209e305405d86651c9a0e44224864b13b20a5410f8e6a85930f0c10e8654854b04ac2c182a5062e28b2152c1f3077604ac05182b3002a28b46e3864b195e413c5f481390cca1b6c2248a110ece39aa0fac21f0ca907ce0f9812b0b6e1bb44e241f3825616dc0fa8583062e2a2c31781f283eb20044e281f3875e15cc2728c1483ab15642ba85870fd23e2462286dd0fd63e4c00d8399285e01ec35c862303e504ae28c8f87056600541df812b03aa15d42ac85870fd23e246228f9b0fd63e4c00d86dd142e276433683990ea21ae40f9cf891f1e06d41dd938b26de3e6c62282450276177c0f982a50f4507567c3812b0ab216dc45389c282573e1c09580a328824a6450f412b814651042db862f0a3249bc24740a3825a384c2c183fd0255024612780cd0896028c048412b856600542c1916903ea24f42db85dd0e7e0e6c1df935f26da2ecc310861100ea0754091840702560b24127802301a204042e38772880f1b3c2b388a1202e101c87993f5020619e404041d5a6da188403a90c9227a075481180d10201075636784af03aa13bc88441f583ea3254246850e8b8b17e428243fd9f0e1d1a0fac5830e8e3e1c2db81f50aea0ff42aa85c487fb161c1fe848d24de28720fac573100207d444383fd091a49bc5404773a0de461c25841f5900207d2328c59f0b42194233ecf7d0cf910bea088afd129210bc490476f88563d0a392c3c725fe0732365ceed1bb23342330ccd1277e3bb232dc21305c1196632d92e88bbb0c5c3a145b785662b2c00a44ed9fd643e2251cf730a010ff63f48f89163e15541fe446b81a60f1c0dc8249074216dc05592d10bb9105e12483a122b9082e25793628387256447140698ab2258a012c4f100d1005e1058a56802b00540d78017089e00941a9877b082e15d40c7916f09021b2c5258a17105a1b843ce8753066a086c3b782fd0386291220bc09320b109f690f86e104f90ff650b8e5d24dd070e28f8129251504164ec866113c5005e00a81af0126005c0e1810507fa204451d43fda8820d4c1cd8e0b22de3f7c1bb837903da478c32c848713c2292c50b88d3148904161fe84a31c160d4c20b8105018a279a20bc53f105e1e3420b88111491105e8a38bf3053702ec24e41c3802a005c0d781c3082e11ac14d8fdf06ee0d4c0c79147076e0e6c276865925ee127405d8e332521127608080ff00ee16ba235c017035e070c00a85751fa24c2c3ba8831239a311436586db18e9105e00a8017038606bc2518417015e292220bc943101a249c72e848d0f3d005e0e18093002e076c173c1ed090e256a126c1db0bca0326246895a802f06bc00a81c3025a11aca208417076e15d4173824d0ab24a442c380c9002e1fa2173c3b70aea0b9c2ac92910b0e006c064849d0fd1005e7c480171f7d127600b8a1688d70ee40d74417815e43321dcc3b9019228c424e8a48877315d41db81c50eea20c429f42e7815e292a0e1c015035e024c23582e71c1627241a9839b0386063c7c383db06ee0de40f691e30cb2105c1dc46598a3e04a43924417890e296c53d88d315350ee62438aa080a30ee40288888838707b40e184168a6701e44be42e785ce063c31785731dc6161c267ca8d070f121c4e342e78b060e1c38782e70cb10e1e2c184cf154e0e1c32c44cf899e2a342468487151d133e4a188010ae6161c3f48f890a7d11ae00a81af0126204c235448f9f0e2a0a235c2cb12d204b4a20862f0ae63b8c2c343d1891e272a173c6750cd22a7a14dc0af1475005614d8533002a0f440f0855709020b9c0b5887887a3155c240877305cf07842ba82e6802b0a6c29981af002a11ac1db81e120f20f447c787b9099d0f463d783d08f73078482d85171665133e26787b888d704b44a1940303c21ee4057846a8f7307841db9291019228ea299c01520790bbe28b8a20853700540498533002a024c14d87b905de4fb40b547b993a60bbe1778533a0b24b12177c12d12860bbc97e84811b450bbe0968943152a15cc173c4470b0d0a6e04989c48507091c9354119836a4734415882f10621e343ba8118849b02bc4da4015802a024c12681e110222892126c71f002a0a6c0d7858305061d0c126853305ce0bbc3adc1290a3e1d6a177c84905dd09361d0824d1c1514ce1db857510ae1ee4430905b05e90b9e1db82e710e6142c43a84af0ace04a426f86b50a66381c43cc517167d14ce82d87711f1e121c7c987af0a66402455c487590ea416c72e48759c9a0edc2ba8f8f0f5e40245f6850d15890b9e0da85591496287c17389e890e739343f042ef876e15d417748619f1e1ebc80490d690af15d42ac896320f6292a141c583062e20341418849815e3972406c555015e2912141c2830f73)) (q (ReplayFast.packedGroup 6 0x280c1c882d887130da41c3838f05b3147c9c3833d05b10e1e00a8487140d0b663d782d910850da600d89cb00360e1a192c1e1102507ee0de81fa85eb216452b42a18c7228dc2438a4880a30144513850d00a20a8419285751b8e161c3f48f891f1e0bd2192c01b13890a861c48015003609342c1872106d24f6410085851cb10146028832505420eb42ba89e30aaa0fac1fe858687d7005465889d685430fac1d683ed09ca0eb42ba8f8f1f12126c0e24141836a0bcc3d182a102810fb62ba889707d60eb465843eb802a28242ba8897075a1fc43ab928c864b0144192801b28590c96212801b064901461c4801b03c250b400a801b049a160c390836927b201421b4c3eb06d240f21f5c3692806142c1f684b90aea0eb42c387f10eae4cc428583ea89730fb41b4801b064a500c285840687db0da41c4c01b07110da6285801b06d2371c2b983ed0b0e1fa47c78f89138a0bd67cd82f525490fb61b4801b002a160c390824d072a080451386c106820fb450884b90f2a49fc08b865d093912e6285880b118d0fb690f882727210da6285836907da10941d6848f0aaa12e4272c7af266112e67c78f89254a126e7cd84791489123e1d68575176d109600d8801080f0e3c2b9889e87db142c00d832507d70054504877713ad0da6285801b002a160c390824d03c20e544e683af06720f343d987530d82231a192c01513810c0e30389c6849b28040f089c083f7159c2a8844b05a907ce4608ca883d304e40a7c32b053e19da00dc241003504ae44a882a8037006c0a78dc503d207cc86d812a83e7436c47e414f9b8a0ebc0a741e983d2006e6e289f713c6006c5228bfb21b6289a0f4d0db0606155400d81e913de289433a8eb3084907a690183a70606053e049801b071e15cc2aa833d1c3504ae4ed81fb13dd006e095801b12d6120464c89028257436c92b801b06060054095846309f2222c1ca81e9090228944fa814f142d07a61ca89f3144628540a7c325103504ae5028481140d006e00d812b06d22412095d0db0255052663d890a8257006c095850d24060db492b8015029e07cc0f486c5029107a684986b518c104ae6e2812a829f23e40f48a00829328b40f4890a8037436c92b801a80a3080472c401b803605244ed8a25142227bc33a80508293006c1d78093071e05244f68a17067218920a4c093071e0c9444583cc828708044ea412ba076024c1d780fd10661d5c1c78fda81fb14fc80389f4803704ac53180d30292050c07e4015820a00540a78b3700350056159814f002a041400d85830456518207ec5af01f9053e159814f01260934181c0d302560402177c487139509668a38090849b006c159810527de371404941f3942207a447d410585660054082822b029d041600d81050d9a079431f414f8036053c4094179a0e650ba048c091093a03442d7924d0045053e0bc801b03b606fc173814f0566160c0f98014840f0acc00a41f386a607cc042414f829e05e600d81e10e3d053e00d8105056600541ef824c820b0d4c159935f002901f68048b9304b1006e1598015020a01f400d814f137a0e440bc862f02d6274a0bcc00d0b86058c4e1414f820a003400d9277138904160a78105001a0d3c9954105829e04140bc83030722058c50f4179801a250c03e4105829e0414006807d02f20fec0b589e882f3081c9b685c30d2a0fb44ec414f801a01f43ad800d00fa49dc2ba851f128637540a782ef0b0d053e3a787e8820b003403e85750252147c4a18105075a053c00b8559288605e44488517146d05e63f88757068e4ff20a7c9e913ce12bc24c848d111a1ec47c988a90d6a442451d4105801a49dc81d407d80fa041400d8407100215c4937814f14b1041603e83fd00fa278c2aa800d07762fa44618104829f00341d1834f0e1205e455586c7054e4994893814f0786054c7ba84a70c7501f600d807d10020fac4e2942d0036126a03ec07d075a0034247928d0f5e3e2490f8c451186286203ec07d07d6289a03ec555001a49dc0068eb307762fa49378caf0db6284409c807c891f15542868754880f101c97b800d091e49dc0b589da891f27a4203c01b091e101a24dc573075e200a247c48f25ee003424d9277073215d425c8bf9144d12e61cc87e08937003493b87551459123e97b800d1d1249dc0b58eb285b343542d6411f823e0b62203c9d3187e27321fec50d13c50fee2ac89e887d749dc00643d18d76286218bc6bb144d0a961e888f283e74d7c3a141efa1fa17141144179854e053c08f81bd093504ae53181490286007406983c700f21962051c6070df9013669086d080370f1c901800d81460acc00a8e0b0b06006c0068b8d0e862e3425c92b88037382c05182b3002a006c12483a10255006e0bc804d0b061d2400d835b00d238844c8816b108105e605182b3002a382c124804b0259013605182b3002a382c1d08249009a04ae8f1812c809b028c70582b3002a1eb49af83bf07420924384804c803704b405183a10566005412483eb1c1605e42c182b3002a028c096812b0e7e48141d0824901561e3c135802b0d4e2d3c71083490a32375400d8a1082f3160c1598015014604b4095873f1c160acc00a85b7014648141d0824901561e3c135802b0d4e05e2095c24903de3f3432b8ba126bd028e096812b0146075628b89568147) (ReplayFast.packedGroup 6 0x1f67058001040e02bc1dc895b14960bd40578575036a51043258107140e21a451289e1071e0cec16a8fd5036e20f406380c30ce619bc1518203042e01f225ec0af097700044ad44b993a60e1c4a5449f8ab215cc3ec449b92a2076c4e0449993962b7c449449386b2021207ed37d06f203f2247c3c12305120692190ca880f101c4b1446b848e1d2a231c9e90402283a227c6572295111e17a846b002910960558657074a3f4a20bc0d302a9041617a80010b0651844e08105040d101e0ed89d2820b041405582cc87fb081c4a84389819e417c02b810085eb000409642d58aea0eb419e81e127c1098e31093de841f1b8450941fb869e16d2000c01b000207f40fd801b000207f4249838883fb193c0fe836b0d2202ac0a0904104c603fc081844b23e907ee5188481145d05762cf85a12161050632781fd06d602ac8a6400180360004a228639143a050452b85830e7e02143628353141905060a0801b000224fc0558fcd0cae51340ae82d3226905060a0801a82bb02ac7e68657289a012c89a824b07c6455407d800721b6038a051c6b50d821cac2b48a26800340ec0518639000227440ae82f48003057431c801b130227ec00085830e8a2924341867e82bb18e4107879082830924025893e8147028c000862b141a006c3c883a10156195c7e982068147028c000848d0c1a292a051c0010146126400d815d0aea123450388cf148a111c44b40a38036028c1654001800224fa062c1fb05a9000681d8583089e03143878745000207844e889cb075e3fa44158f9302821a0c58189be82830e4c2ac87170c42006c055914d1ff60502000c44f00010fb62f289d08797159c1e5415b96f6056a1f5c3c31ed50f9e2ae9234855f087415743d383c23602177c38f05dd0e1e0b283d285070ec4141436b85b64f621b4c1e317f908261048c5c830b1a4c0c24309a14226a215ac0a7082d09f600e84dc849b06ec58e421183b622aa0d7c1af159107ae0b2812c81fb0e949cc409f86123b5204ec1bb1a25000600d8981037e02ac062870f01ca094c0b285830e8a1a0c07e8a2b03d628944f787790cd61d846a0809f0002027207ec0c50036028c4c083970ab21af438a88191f1203f2062c01b0b0603140a082110ebe288c520898113e61fb400d89810f7627ca108c01b041e28b40f089d3130227f452b85831631083ea1c801a8283028c12640c580360acc05192c5097628b40f089d281472604049401b8036277424389e080a3053c4ec401b80a20f9c051801b002a03140f68a0304020d040a08a390d7a489440f851f0f2e083c1088df306a2284a0a0c39f0e724ee2062c51702820e1c06286bd244a207c3a982be818b0da402880a3002a38a41b586e1143e0d4428f820f0189050602883e7003600541cf873928820f7c3e993b7056a0504502855704f90f9e051801507ce147c10743e7802a028c35f861104023fe451b86070a2e147c73b4327a17a44ac08140c584020d0473340a38146278c06283270146014400a89d713d2478440c8f89243231144ec86db06a20ef43e9815326ed03161f38051073e031439c918b07be0c9c2ba80a313aa4f044ec43e781460f9a062c0a313ce028c06243e7802a275a193c01b014626f215fc34127c9077e4e981df12150ae66958edc814738cc05141438cce281a051c14300a2006c15f835102a60ef43e9836f071a0c6c36d80a3064e0dac15c922486d728e462283410c0e46ea193c01b0286014415f83bd02a60d443e9838d06de0c6c36d80a3002a283c152ca0905724712051c0150146274c1a08bd0814729dc5398a71054a1aec40f875301450afe0a18327057e0dac362846286d7050c19382bf002a198c9ec86bd111d0b061ca8201068249fc1608117053a4772193c143002a283c1cc8a09184227fa15fca5118c6287a0a1c051003600541cf814328820f7c39c87d3276e500c15a827d835e0afc4ff827d24dd0afe53786e104360afa0a1c3270286014400a8a4f0d82318450e8351146e184410083410c0e39a48d18f14828712641938051073e00540a18a3d0ad60dac50c835124c218445c4436b8656487c37093c6828701441cf801b002a15541f3835121020dac30889f3028627c42b586010682498a1f3c6c118c2014400a8a150ad60e7c93086111ff10dae25e8926864f005435f4211872a080410842ef875250fa152d1c514ed0846193939080a3014438f4145828a0842028c05105de0da42ba80bb075a07147c787af002a0a9499889d6854b15d41d6890d03890146028870300a20a941b588f4854b006c02893ef054a0f9c44e87b70eea427424f43e780a218fa152c01b05490ce67c78f8910b90146028871e864b02bc518405180a20bbc19283390aae28bc1c4c48714750ce619c848f281212042d84339875a15d400a89d7140a05041c8855720ad0c9600d8c47003600544e084cf080d0bbe0f0836885b30bbc4e341418a2e280a028c339064a0b6415080510c6a00542ba81b5075e059405789e1140e21a41c882472012216419e87af0f622cd45258ab1036e3f5441e87850f2a031c061864b0a3e12bc0a086730cde0a8c826876907ce080c625923e86730b64192801b137a26fc5fd89ca864b0b6400d80150b061c8412681e1137e0ce47ec8b970f5d0b66028801500360c941b4838913ba))) (q (q (ReplayFast.packedGroup 6 0x455e43d580022ad21e9c00113c90ee60008a348713000451f438780022932194c001120d0c1e0008a4685eb000459042f3800223b2177c001128d0b9e0008ae285b3000457342d580022b52165c00115390a8e0008b06846336dc6cc82311b250a8678682311d290a5e603823d16c90a1e24a84891475091651581d913a1084612288ff04222402122c221145e122c51d4221892e12145184217810e03e49c04211892e11fc4814207945a07644e940c38c42192403a80c284071b8430093c483d7002400382b501c507a62f1829683cf1c2c386818083cb0db489941e18002286a0efc00114a9076e0008a52839b4b9c38841b7800227e20c8c00113f2286c52a852f141505ae0008a2882c71eec8e64091828a02420a7ca3303da3f120a4cffb05b64b9a09ec001141504ee81587ae825b067408141058af64ac207ecaf71256077407dc0fb14e61aec53b40fb8d7a3e32075cccd1aca03ac70740c981923f0c7878f150de63db2064c6b508323c3c7ae86f91e2d031e1438221088610dc79640a58d321aba051cde71af6070471f40939c06382437b8e0e80f7000456a8b0f189a2cb2034c001124a245439a894080cf019c75d86f91db5019e37b86f51d71012e36986491a79006e33389b0802f00044dc401580024c42006cb2d0003003400081e103ce031c705894b0456253c00a88f10f5d0056006800103ce031c0f0894b1c16019c4a8925705de254a000c001018e1c7c00d80150456003400b81db05b1005e00a801b04560b9c006401580360efc0068583096606e400b80a5002a09247f09205211a3e840964017801a12cc15980170d99006e006801b03b6012c0348093020901a6034807b24ae1b144f6407b8d8a489440c8f89239a3a12034c00d0036132c00681db158e4892025c00d0036081c2598017801a07943879257002d006e4a781b707f9005e0a488f88003003400080e503ca005c4b18a2d21b6077a00bc001002e00342c1801b07ca4d6c394401b802e006c02580518e7201a2025cdef0001005e79f8001801a005c4858a2d0002101c0339257091e01445074017802e012ca20873903d60bd4470801b00d3063c07e404b802e00342c188fd00020bd42a694610c96019c92b858114022844630814f014604e41b681d0802f012c00b405183d2287a025d03b287a012ca1e800105ea109400a839f21020d64028841705e90146006800107da01ec064404b809601a4049805101f62872028c04b00d2024c103805113da03ee0f4848e80a303ec3f6882f0f1a2dc424780bb02722fcc02840fb83220bd2034c04b0002081c00683ed093601a43f6882d0ea603ec0ed89c30652003437085190e0a18040f640fb8002003410183ec80d341b4006404ba4ae0034000820705ea012c1f8806900f7076c16540698002252c4a7884b0975012e1de839f0156195c7e683db009651341f1824b22aa4a8c07d4067888e081a006c067018e0032033c13d00ce01a403d822b138101ee0348067039a04f417a8a0702c6283c1ee800112a221440b58a0103aa275c1cc83bb036a15cc28c8893207e2fe45f48caf252201ec3f486710cda1b7409d847b0c5a1f6c3d287a883ab02ac322416b80d2058c0b541cd80d21afa0b1c069027a00044a882f500ce10944eb81cd141a510450083490722281c35681630f5e0ce44ff8bc31381073603483d482d70f740b58a0e827b01a41fc40958c420e1a034c0691c16146400081d480d301a404a8e0b00ce04f4183822b05a904f617a8067027a510411582ca827b0c1c033813d053e0ca410883c701a6073409c86768423019c17a8425137a27141ca8162827b285c2438a1280d30254705813d00d24a6424f8a1e80d30eec2ba800100ce254c03489630b0e413c94883970fd20f4c33280bb05e6255412291b6827b382c17a809505460844a2092990279084670582a3012a08443d78d290e3d08467c783390422285a04ace0b012a085c150438781564002183c00100ce08ac4a542a18ae60bd400080670542105c16ac49f13a5085e70580950ae6000415082170892382c0008573012a0a842548216854301a44358962812b382c17a809528820a8204ace0b00ce2f0c16a8e0b0002019c38f838f06760b641d7835d01290b5670582a38002256c243895682570e741838fe0818709241e18c3b080601f612483c318763fc410f8401086209b2033c63517ce019c0f5857300fa024c15982a102560e1c31f82db0712030c2b382a305aa473441583f30b0e142c24784af16e2055c1dc43f38a5615641fd89af24ae287a1dcc8bd0b5e3d5408142d580fa024c03382a102560e1c10b42a380ce01f404982a102560e1c3f48f89239a085a061c3870ae64bdc1f987e91f1247340618a4a8257019c2b9807d01261c7c1c7833b1faa19d40954217893e292a095c1631d09041e818869c80cf01f404980c700ce04ac8e692571f7d019e033807d018e041c06385a68407123425d41b78ab20e5c35e89670e29041e9ad896280cf01f40498107018e15cc1c7895b0cea019a083c955018f0004705407d80fa26fc03e82071382041c24f80c6820f01f410389c1018e15cc03e8107138a0e3c19d8fd50cea272a083c07d1c16000425c82ca818f01f47058001129501f631a80af00fa382c10384bd0932281a061c4c51489) (ReplayFast.packedGroup 6 0x36422bac2e1054e0d6a269c4d30ff915c67b284108307433c7e6416d8ae210d45e5416983b2288a0adcb7b02b605b40b481831b9105b6650816d190915ce2ae88548ae315c421b841f19d915c6671842b1e4515ae45e8d548ad30c3c5c345398a7242422acc5391c3d124e69f920880a71d240298e4303b6124c0f64555949e1aec52b42b38a2a0aca29fca0d0236293a276c3af17ad12c636d80c8895315f42908870894f1ebc257851d2099127e39f86f0892b371434144938912125424f420384060ee2248c32f142511a62ca90af0b1d096e30887491dd9080e34487f50d06080c334868904b50f9e3788492870b00fc08142b3866e13b2101c7f513ea12244f8406f88d20f4c0378385137a15fc15989db10e227a41cb90fb0272080c4a686bd24ae27641da86e116022e6c398939d0f350ace101894d08d20ebc1c7833b0566279c1e687af1f123fa44f042b3875e080c4a6806f08d20f4c1c289bd0afe22fc90689e913be157c7fd88250eae16940f1925711ea27643fa852f13a9080e037846907a60e144de857f23a627646e289d5040627a490689df0abe14ba101c385137a436c4ed8dc513aa0f4c8e989d9076a01bc2bf88bf11de279a037c3d30922129c4f182b308d20e144de83d3023601bc4f3873d0e6e276c4f4833b07ce1552037c469094e278c08d82b30a160e144de83d324ae27644ee83b50656080c25889d513b61fd41c7806f11e9129e7b283d285670f4c8d6846905660e144de83d313c6495c29089d9129a04c437086c10236370c9b48dc0892314844a64469895212444f489e113b60f4c1c289bd08d223d43fa89d5239a20ac7c98b8f094d11a623489e08923278429f83d3070a26f439b89e70ab21fd424888f48ab3275429f84a913b60ebc1e98385137a1cdc4f388ef0aab495c4ec45458d761574a23453f93c215544f483d3070a26f42a288f50fea275425489db0afe47344158f93171e14fa2aac385137a0f4c2bf854f8aca164a2a2c4a913b6275c1e98385137a15fc4f085770a8a078c4a691d3202a27644f183310dc2492c415882d1f261d4c5c789e90aca0e8c39385910d6a47e22a2c9e10aee12a44ed83af070a26f41e9854513d239345f589d923a625341a483cf1f8a1ebc4f18f8924961b6c28e88808a8b278424889e713ae1d3424289de8a7f278c2b085928953275c1c289bd07a615fc86d894d13ba14fc4f191ad0a3a1cf4254453f870a26f492b89d921b625341e084b10de113b637083b50d761c748d48759101112c61e9873b13d2477c2bb89e0870b0f4c1c284a79eca278a1c2c3d309da12c44f3873713d20e144ed84a7129a22dc5c789d91032054c7c485212412311436d8d3e89db0f4c253922b1299129e25389db070a279c258c4b113b912a628d84a8896312244f044a993ce277430083d310e248344f4865f13be189c7ab8f6313c2199c2768f60894f076425389e717fa1ebc7c4937913c1129e0ec8349075a0f4c25484a70a3a1cdc4f18fc513d112a625889e3070a276c0ec83ad07a60d242548e4d16da0f3a254c16507a61cdc25444b1870a276c0ec83ad07a615f41a48fc5117e27a2254c94d094f0e144ed81d9075a0f4c2be91ad2172278c43389e8870b0f4c39e91ad070911a624589dc870b0e144a689dd08d227a4a2089df08fe2782234c9e307a61cf44ee851108d20d4c3fb446993c61aec38783d30cc614847b3438587a61cf40b2846913d215ec1c2446987a615f485c438593c6253438786bb23be0e121f4c57d0e7a21ea1c2c9d90fa2275c098866324f10b460ed892f02790986100813c83e34634938918f225607c2078d0290cf9017e13081bb06e606e41df805f095a03443e0800307b600ec2d78005015a1e641a6830b070502b65ac8b9916ba05a45d6405f86e60efc1ed80750c4209841c281bb06e60efc0788c250f1e09b40569099094e16fc02e805f07060b4403a862103720fa440e84690d461cf462984b088d33014258807503722d6434788d687d301d4310854f0a7a11a2078c1bd0372036c13080750c420dcca1383e9162a155c07880750c424b7c48d43e98372314c5df4383922212a400384a684c314fc1a8838503720efc1c1829325c2017c87e8c1b0bde129c00192ad007e0fa40f68260870715141c1861100a630121c1c1b90a7e0efc1b983e106a244a48bf8bbf03da0d4c34b83e9070615521f4cc2d034e0fa22a2c5210a89155e39e91b88aab1f747c183e88a8b151429e858e870701541c1454d8006129c1c2837300ea188413692a68a7f0efc1b983da89532444788929b16c50bce84a84a903b20bca295d1a10e2114661ce93248a2f1d0c33184c51c8d143e1a3816a8a1b17342e986a289f34f9c86544ef85aa086c24642c383360b0a272c393247107d61e186e503e900060009384808f0004023400580020012267c0011239014e0008052899700049b544c580022d5225ec0012795036600080d88977000496d44b9800224ca259c00114d112a60008938893f00045a5449b80022bd224cc001163512360008b0e890f0004593447b80022c8a224c001165d111e00089ce8863000453f4425800229d220cc0011511101e0008b2a8803000455743fd80022c121fdc00112590fe6000898e87e7000458443f180022be21f6c00116190f8e000895e87bb)) (q (ReplayFast.packedGroup 6 0x94636a875c846301dc161421d854208c42c18cea83170ae412b818b262d081612b806e82f302141df81330b2a069c08086f1240a0c9c00d817925b217bc3654179877e1bc41454143a05a40ba099c01b013f0efc1f340958d7a00763608a5080370efc00e80951fc2006c09987d71f0e0c9c3fb8f650cc6027a061c6bd0d822d5a04fc06f0aaa213a04ac01d012a0efc18680c3073a22947f88b111fd6017c04f40c380de030c1a8801d00363e1c131813301861af4191801d012a1b6c39e85950a1605e42a98204818704cc7c3801d00360c9c04a830f06a20efc3eb82010286295c39e80c31bf2373c09881671b29081693a801c82870d4400e83bf0fae00141f489ba803704cc00e83bf0fae02547c38689028609442b18265061a0c14102805f043a1d7419389e90036292a132c01d028604cc1df87d71f0e0992128cf87077e00743eb813302860944132cfe108c625c2128c14306a2001419183bf003a1f5c3fa80950db6180c4e98c45105a1d4c382851b147108761df85f11fd63fb492c81e707b218ea102c29104a20a520a1c689012a0efc0a1839d04923f842e2830d0b720a4c7f5809e828704cc1a0801d012a1b6c3fa81330286311439685c682871af4416875323dd04ce7c383bf003a1f5c5078f87003a1fd44e08133141a180c1028fe100de18a40a188b0840b3e1c0998a0d0c06025436d801d0fea2704622882d0ea60c8c1a8870512a2146c5014133803a0efc3eb87f5012a1b6c7c38557071a283c4e082a501873d9400ecf87027a030c2238587003a025436d8c45105a1d4c35e87010dfe10fc1dc40c3826602541df80c317ba298c18a8ba4826704cc0ea85868267161c7c382d100dd00761918fe10b0e025436d8f87026600741a08425080231144158f93242a496c1f9809107f904ce7c3811b86820d2c1fc40958236011c04a81de82370efc3eb80950236295c1df87d7012a1cf45259259147211fc809411b843a02541a88f8705523d941df87d70d1218443318a0f077e1f5c30187f514a2046c36081ed1c81046e1df87d70c060c8c528820502361b044058dbb09ae04cc3f98265086e3402154c3bf0fae26ac24489b4851b3b943458ee681a7159402340c381a6030c176815512890a2e330918f058d0756387938881870f0c069905f06162e9204ac21d06a20c8c7c380c30fea075439e826305160a3404a82a9134a4d1c4e64095905620b47c98753057e01bc16086bd24924784834809514790b0650486030a2a1aec38342bf95fe485450442a987763fa45038a45072e4d1a146c7f512ba25d44a591c5103245844ad428b9eca030a131cf65141a1af44b087a1149e14548e2881f0ea60afc51b41d5818608741a883231f0e0f0c90283e100de0e34131832703aa28344a89347235a2822131c3c301860f841b8838d240a01bc3fa8f8704c627041458a050ac64962145c3c30c62157c46f866505261a8434f821f1135098e7c380c3240a0c9c03781d584021c3c35e8e83235a198a0b9c69b2195030e10e835106463e1c1e180c307c604f40ea937d00de08041f0837104c60dac20b8df9088e05cc6e7830b26ae0a2a131c3c307c20dc418385770b8a3e1c09e937d00de080435e839706a20c8c1c492e70c62496c38c881906ca3e3c7c487330cca2f0c15484470176098c0e341d581863e1c168920500dd030e387928103b608740ea813906320a3409c8a6307b21c3c1a883231f0e0f0c09e84470d7a0dbc02f80cd04c601bc12480c310462ea41c5426387c604f435e81390e1e05cc952824f0ee21e547c982c120d23fec31083cb25cd05ce35e816702e6211c3c987950f2e3e24405881f1f361c1c834866504c50dbe7c3813d06a20f8c1b7806f0a9608046ab8d4702ce05cc6a191951aa50a3609c8319043a298c7c380bb0b8604f422381c1060e0dbc037854b0402135423c8df6849f04c433180011b1507565e181d5017608747c3813d060e093c18c828d06df16e43df428d843a02ec2e1830107b23e1c1e1806f0a9608045ce8bb10eca11e46e6424f87860c2c0b0815905222c441278c0d12dd07567c3828d063204f422386bd17461dc43ca8f9323c241a47fd83870c424b9c0ea83cb058201ba18cc21d06a23e1c8ea80d10b850a367c3828b827a111c1cb86bd17461dc40b085dc843b3e1c1e1828b07d6087404290811fc20dbc1c68371073e0c6c1f791b7027202ec0378319051a04f42238ba30d7a1dc42eecf931ff6478438992e7070e18840ac83ca851b1cf42ee892f13820a3450345dd941a27445d187711f2647847b28a4e8633077c507873d0632295a2e3c92f14b50c6618c866706823afa18cc7a715810a367278f9885170a2c2e2908107860dbc18c828d020203fc01983c3230a0c6a2e2c3c324250a2e145911a89ab0f0c1ec8301061a13545dc876485530aa473f84791ab1170e1e186de892f125c1dc40978652025c1c445bd8b7a10a420f8f388b7b3ca421a8f4c8b6f198c09886811256369a2dac743098a49422d8c09700dd16b61c885bd079d169e4f888ef146d0b9e20382e725e612622c8c689002d161e02381de8b0b04c41ae8da48b070a842148cf4854308c421f842719d908c622184410edd05a60b489c882ff272c0ec8a2482fb14dc89f40e181c208c40bf817d0542399a118c2310316) (q (ReplayFast.packedGroup 6 0x3d941a3814e83030ee40c081ed0fea27c40c28957116a28cc37083310aba1514297850b09c6280a0c2c2e509221c3c7db83b90dc246a490e418187721c3c7db88e9138e1fd44f8818112ae4cfc3d78f89239a28c20c0c3a9077222d445d8a32825b23fc84e8a30823f0764479410b875e16b2052c51512750216080946318620ca202fd0a3184d012e07283d3002a314a024c39d25f6439c2e48250802b436c00a402981ee333a00ac049088e00a400a813d068202141ce81db0e721f4c0ef81e104ea31142bd86bd072e20ac9e08795036e06149c84049805200b62c88328802b00a493b8329288a1dfc0db81e1002a317c183402980523f7c0168077009207948a3819c809300b403b80291fbe0ddc1a9839d00920284133811e8093021402486990d2a192431e862100523f7c1bc802d073a478c32194450d12014493b807704460e9c1be837b06ee1dfc1a9804704d603fc071808d014a04a40d182d7009620ac085805e80973e4c02581cc821712c462240a581764b9c16e86b50e2220647c78f8900be15ec0e38139014a06b4171851f27cd029616e80a50d52147c22840a58bfa060415586ab0ada15442b781c503da09d42de405f85964734259402d808e021439f802906a649dc3bf805f005a4fca02fc0291fbe0de41ce94450d1201443bf927706a6021434c81e504da040405087cd035204a416b81e1066a3b04025c6bb070d00a6a228047073a00a484080490d120b6c02892e703210126023873f010900b6081810101424a82014c047010a1cfc018808507ae08c4124839d025a017c13580a7288a09b43248fb3205a011c7eb804b0d2a3fc43fd862100ea16fc05289810d12014416d92e7064603940b2810b0716043c0d5850b049615ec12f802d005231e46668cc319560af423a82a2805308f46f88e571cc6372c6c784430052201a016cdd31dd6331c6cf8e5b1da600b42158048825b0924a22818c80bf00ac118808507ae511409691e9005609241ce91b725c2017c2cf838b04120852096c23104922604a22868900a20b6c973808507ae0c8c1ce8b110eba0e0c0688665071604b4087810b0356142c125857b04bf0eec399882b1f263fec09e424b8596109421885770d7a3f72118d4450d12014416d92e7008e06420c7c533096e08c2042c39d237206dc1ce918b03c202141a9937f027a316c22340bd83c20ca406c824b0a1e005c0c7868900a202f435e83f126760a8a05ec24b0652005c34480510e1e1d0c12f80d9017a1d0c28b8e470b0205349d890d284bf143c19480d915f5092e05e832901b204f413a83b50656092c86d830707c615dc3988f8917361af4404805106561a941dc424b81b204f41b1839700a2097c416882f0f3a1e3412581b716860c1a12fcfa5060d092e06c813d072a01bc1cb80510d120a7c1da827505f20864561875c817b0ca406c844703c204f413a83bb17b20a7c1958c45225e05ac41680bd0f3a06dc17c83bf0d6e08641ca934d00dd08963e98c5283ff0e6c2e040c3818628320d7d0310a0102d60b2946102d60d147014097a13a0c1a03dc16b03c20c1c1c98c4880d3078410d81b680a301a41f181df035e076c03d809700a202d20c7c13d071e05aa05ac1db035e077c03d818f0996039404b864d03fe09bc65680b51f0608941aa8ebd1d6a116417341ff899619341d280b1271e07fc45c826d0446092c9c08355170907fe265864d1f0600f412f9155042a0a242d1859f026a1b9c1aa8d9d1d863ad476084c103fd02d61aa8d26812f063c0728297016a025c0378baf2256463c96b8d2c852f125c1fe418f831e036407281e10c8e0a5c32686e1055209249818724855306dc10d8d0f060d0a5e06c80e5016a025c32381e11b8a481c0db84a514c101ee0ed81af03be01eca20864701b2132c1aa8e0280f751040f0850f0dc20a5c6e2807a852f0ed437083070aee1cc441788330f1a1d5c1e692071b8a0d8c05d852d036d09d637081e083ff1b8423d40c18aee0c1a00ac01509660304165409781ca025a0c2c249077e0e740ff826d206a14640c2938f016230949748217052e0e2c6c288ca835f06bc0ef406983be06bc034816b02ca0f9406c827509361a14151427582ca0f9406c833b04e9025e2d8809707b90a962c088d485431604067933c80d301a40ef429181b20ca2034c1db00d24d6c22341af808e0ca2034c16503b606fc14885870542314c034857b035e12e41fd84cf183906be1ef806928820a945ba86e1035e1cd415142a58932121417a406987be06fc06c84cf00d10a86243858705de075c06c82a085230a440238a2d03b24a6424342a196ea0fb2148c2a5052212340b281bf05e612e406c849b06762bea148c1bf02ca0a4415082f3054a123425c84bb01b2126c2d287af1f1e427417a42a582ca06fc17992988543011c3a1829183b61ce40ef428b883a16ca132c23d0589098e1bf90ac84af17cc20e40ad8492006c1df8031015a49dc12b818d831a4d4a12bc179006202b493b83bf0036092439e82b11fc20e747b2810100be34641c586b104ae098c0d5831115b1098e0858c3922f209aa12bc0cd049216242c581030aa202ac30d8543089902b61df801b049205e439e82b11fc23d943eb835926120ad4166812f095a02ac2df935325fe001488980ad2119063603c80f90319) (ReplayFast.packedGroup 6 0xd52027c43b009d0a26302804e850f10f4027426d8872013a038c071009d09ae245804e84cf1224027426588fe013a131c511009d097e250804e84a310dc027424f886a013a126c441009d092e216804e847b10ac02742318852013a113c427009d088e211804e843b1084027420b883e013a101c445009d07b6221804e83d710fc02741e78c0e013a032c51f00c9078e2908492823f078c08f404b8096191a0e4c165067d06660cc84d2838b42e402341a9a41e011a09bc137011506962e69074831b0f0c2ea414783ce218a07bc433009d03b6289804e818b031465180ed1a9d031607b8c6e80cb12bc03290d1028e031200bc0170651060e02e829882ef0ca41488fdf0b2d04ce24b838882631a740888908822b375c786817719b10446146868d0d1e3bba087c16d22fe1a82086c3491269034e844811f11f902760d9817b0009004e0ce88bd01fd002e00580130101003e007809d050e013a056c19d044d027604e800f801e011c84f8183089d028604680fe813b011c8eb8a41008e475c027847f1491003e0d2800f008e475c0c6400f8202011c069907f2412003c05080d1019a011c05681a5089e008c126809d06ae20ec0d484f301ab080c027409d814203440668023021a16e41d28249034a113c06987090fc620dc147809d014203540668249034a113c02391d7074a16842d48641106a09b430f81150c1604ca007c10d01aa028406885b9019a092411581a5089e011c06983a50e12043c09881eb106e008c007941d0aa2113430c8835022a09b2087c04701a64822086c57d008d035628e80468143011c28e80a0814f035402740a1814e028408140a7814e038c03081a5008e475c308816c814f0694227804701a60e9438481b915b615fc06580cf0206164c0ce80a70eda04440878377039204343958641013906a60d4800510761f12086c0d3074a1c2438d826d0bb204542a89061021a1b5c16981a9000a08243e241158a8e113408a82d722d9043e0dc8047109a043c43b411186f2404408841a5834a040c06983a5015621b20d2cf65008d031e063804e831b013c30880c681ab069406a413389e605b2045c0470115046e06985650115041e2e9907481af131412740d5993a10ac71140c1a22a041a014c73d0265000602783c701aa00042b18bf100520d6a04dcb4d00dd00a62bf931f21150006115832901aa0a9406b800105c617dc04d90db06b2036413a802881370f1c04d80d4800303541e380010137026c9018356813708ac19480d9038a0f92000c0d70d120144115832901aa0f1c0008fdf01b201c413a86070b02074c0e880291eee13d4831820b061233d2000c32321b61c3c00085670e1e000404d850b01821af409e40d781aa08ac1e3858127a6020a060c1e101823f7204dc4af0b02132427f93b10135000618485250cc604c426280011b71035606a83c72406082460c935f0235035606a822b078e480c04140d5854a035c0f680d5040645fc818818d0d410356115832918d203541e3803f0f0d07b62bf85630b260a9406b818d206207b20c6c0d7078e06348bf81430d3a16041b8864b03a20f6c279920d0e85083e98b806e831b06343de420986960d1c4c8420385d2334c2158ef8826f0e8c09b41ed997e10ac75b41378e6e04da039c073009d073610e804e83271434208416d82da013a0a5c42f009d022e194808b0e1e1644028408b81160ca406c8f871865022e1d18709032607341a783c524aa48f40a5808b27e2098c06e41cd8e1e00b4028419386520364a31804b06a607340c941e5809607368e38306838b0ca406c82771b8a518c1a9819283470fdc0274193a6be06da0c6c44308563c120c2c1b7060e214c03741818a36013a0a7c64f0d4504b60a78f6f025a3dea0a7c14f0dd21bd47b4414f9ee21bac7af412d8dde3d9a000c3e3000204f2027c04f138e0ee40968a39029e1cdc51b818123ca1eba0c0c04f077204b451c814f03da1cec0108a20829f0ee40968a390aca4962027c3b9009e04b451c856523f60ee40968a3915b6288402791d314260ea439b8dc50b4d013e1dc812d1472053c56d8a2112ae013c0c08737146e2ff43d78f8926f228c20c0c3b90afe04b42a78a38829f04b451c83b90406302451b412d825a28841dc814f03da271c0c0851d146615740c68a13030a3fec5018b8d064a27c20c8d16b286106361dc81810a42255c0a789c703da4a620c2c14f03da0ee40c0852112ae271c94c8a130a3a28cc35d850b025a288440f8f93030a1dac3cb875317760c8c50185bb0e0e0e5c1328192830b04b4510814f03da0ee40c0852112ae271c94c8a13077a147451988191f2646445dd829d14060d0c17b4181825a28841dc8181077215f49069233145d06064428a36829f04b451083b924ae284c86d8957243a04b451083b921f604e4159412d8792053c09681ed009e495c9038dc5142628c405d8c5f13e104b60c2818d0302284c09689c70e1e3edc1e3920312ae0cbc2768577146106160c289f0831b083c0c0c12d138e053c47f870f1f6e0ee48e98957146215dc1a2836909da1ec436d8f93030106162ce8a3083030ee409689c702be23645c78a32825b053c7da87af1f1e04b20a7c18114260ee492b89c703da15f40c28957075e1c3c7db834920d6129c0a74185875e060450983b923a6))))) (q (q (q (ReplayFast.packedGroup 6 0x12c40c8f89002e07848d98306800301441df801703c20d7c1b0838d03fa0f6c00a832307c6000422382c1053900060288397027a0efc38780170002127a028c017005b01440ef80470059012e025806f1fc20c8c00a83e3002e07840368275076a000422382c1243215ec41688310f3a1dd417e81c70432308a000c22b00020ad2036c04b03aa01ba025c70f077e012c0ed8aff093e04f2025c04b088e08ac1948133002e0002025c3bf002e07840da804b07c63f7c09e829f06561af47fd90690a4e48643d5882b04aa44da025c01703c20cdc13a9219105a1d4c0c0820c8093005c0f08049065201b40db822b088e012c09e927725320f8a025c01703c20124194806d036e08ac22383bf008e077c02581fd0d6d01b60368447009601bc0248329008e077c0fe801703c20464183406d84ee005c0f08c2f1f5d012e0248329002e078400a83e3066e012c1158307036e09d48d9848f105a04e431b404b802e078400a83e32532111a024c261002f005c0239257073e089400b9257118a011c19481db0c06022c09e8447269e06dc704804900de463c1594017a4ae077c025806d036e006c00b406d80da039492b80d7030e0a4409e81df0096076c35e8e0f25964c9a036c06d015601bc92b81df009604aa055d25703be012c0ed80ab0712120c18340ab80da0e7492b80d703be012c0ed86bd065202ac0c08c428157202c7c986bd015609dc834883f0c42189c13880ab071104ae12381db03be18a422383b7097a08dc3c58bf7060d035e1f181df24ae012c0ed801500de18a406b83bd02ee0b4206bc01500de0d4400d916f03e20acc09e406d9f0e04f2025c04b00da01bc7c382c280db012c00d81b71f0e04f416d92e71ff6067440c404b888e0ef41948177027a035c129801500960f8c036812b036e02bc183412b873a0ef41ed8015269a09244db818d061a0c0497388c916ba04aa06bc70f077a05dc09e86bd056a01bc1de8177027a0ca4100823f04f60d449ac859701ae0f8a161c13d04a60c9c15942c183c204fc223423f84f6463c89591a3134e333411f8ee8857f256c1338960857b34d410e8d3885770db487a42b788ea11dc6b542b582660ca2159c20104f50ac651381a314450ab670b823d19350aae1368c9c85530aa46b78d75044635e2154c2a91ada09b46bb42a9843a092c6b842a5801a00cc89d42a3a7ce032214ec27505f6426c90c41dd945607744e8425b84b6288a14cc9cb03ba289214bc20b1a950a3e147824b043a3ce2147cf5d04463cc2144c24d01ee330213dc27b1cb20a241268caa83a7021c84281d301b90a3619a88fa851309ec72c8289044e395a144c41d04f639642f685f71cb61bbc731428381be037402e90fa84f70a0c13d8e5b03da32aa141c27b1cb6093c1188e551cae433c27882ad1cc109ee1418e57051232ac13d820b1caa14740d2427b851232ac1418e5704163954146800d04f50a361448cab0506395c1058e55219e39848718d8f034a0a3472982df0576147c1fc428d8506395c146820b1ca90a360b2827b851232ac8788e4900720a0c72b90eb010217a402a8e5f052a35443f7827b05b10a26141823d1cad0a0e8838cab04a243b472a42819c4e03dc71b425b9392077448042438512090a12bcd01047a3d2a121c07319fd086e07b8cd6841b079c38241fd873201ba0f7d1cd060d069e1e687af033b1f2418340b5816a0f8a0cdc8af171d063e301890882e705cc7188e37043a389a0c4c24f03d638920b9c173049609b471141739c5e088c71241238a6e34fc8d28b7681eb29147e28a4a81b3319c0ee820c819b289c4e681dd120901e603c80ad84c6273203cc263120a0774513407780ee077418b8a2c80ef241435d890a80d701ac113820b1e5d01ae7a380f71e4d01a62b08598801b069c0cd800d00a715f40be82b703c50036006835100a6008619492570c8e05ac01087af1f1e025a029c047001a0d441a781a703421d0c0f3804700a63bb40b9807880a716d41318386801b01a4194800d06a60054895804700ee066c0d381a103de01ac05680530d3603348178450819b1a6c859841d0a0902b633184c5031101ae023817300f213140d2806b1d9901e627084af221242ea035c0470cc6131407b8ede80a712bc26f85351d0d00361aa80690652003403b80790742014c8a380ac80a7451c0f380690652011c006805303fa096a029c069065201dc023800d0a6606740b583af034e1b2407f80cb00d61844029406b8d120334028400d80d20ca40358355001a036403b80790336069c0d08257228e07bc2828659052a17c41bb836d21fe3ddc32d40d983360ebc0238079095a048c0ef80cd8ae60e1a006c35500d20ca4035804700ee01e40cd81a7145a0f540f7800d019a20dc0c7400d891a08ac20c83b3052a003433285790e6620ac7c9921524b611242038123093901ae0348329064601ac96080d9091a0f5416a84ef03ce090c3c08789050609fc05d8665008e1d0c3be40d980d20ca4191806b036e0784023821b075e4d243a4868900a20e4c1e687b50f06079c121406981b20394034816a81b30d4c00a912b01ca03646f880f5006642d43f240f5802a44ac07a8d2284c3039405e40d986a6098400a806e80d303649038dc5017606dc0348281060d025e04b844681b30f24194864701b2) (ReplayFast.packedGroup 6 0x40a98052803f054c00f800d1ea5007e0a990d5005a0c741a882791a7e495c0f181ab003e031c2f68084803f007c3a18747212620a2016c4f703e61b948178153005a021617181b106a20212016c15324123d940d5802d27b905de12680f719cd04be097824d03d62dca097c12f16dd007e000857d18160004290857d003e4914331401f803e00020b5c1a31e5d007e00f920882c70334131814482c333cc07681ed1e9e0e14a02406f84de01ba0adc0f703d63b220acc6bb122d05561ae811e8293158c887414784be08845204145857201ba046c56305060234043847082830944652413d9d96082c76b413b8276082c11e8ce482773c941288cee82733b241058ed2815f167c0578011205d04ce2ba835c825f07b462841198232337411e81ed1e1643b478c412b993a093c6514123990608c463f411f823e09441278cd88237046c64d411f99a607b477e411b84a2385208cccdd04a23c02086c2511bb9042e1288e26820b33dc11e8f4481db03b4105823d19d103b667982511e55035e1288cfc817b1c6c8cd401d803a283a05dc57d21fa2f845bb40b9a6aa0b7c9f3860e816b1ff404e40af8b42101422640ab8c2a45cc47381650442040c34040a583da3d7a01dc03b1e66094467d403b81ee0934674401f8002158c0168005007602bc05d8561003e162c04180b50155007e0008563005a001401d80af0176158400f90490816414430a94070bae15a40ad405199460aac650401f8002158c0168005007602bc05d802100a214dc08d80010ac200ec05783c90b2a158c0168005017600840c485350172056c28187cb0db631a43a086990bf60ebc83c810d014a007a05cc0010ac200ec05783c90ac600b400280bb004214d40b080b92062005205cc595000a05ec3e580b918d201042348699031617ec13789188177495c08f40af807600b405792571f0e422447e40af807600042b1802d000a158405d8f87015e162c05e903920a245cc30a81f70302288c22b8d1c817b3894076893704422ca2057c0bb015e000205dcf870002158c2b082b0816b094465340af8ac2158c055ce2d2092185472181ed194d00ee0008f8724ae158c016808b0075025e4e681d9144d022e03680048077022c00085630ac200ec025858b012338b41058e34811700ec2799257005a024402d8081001200cc04580fe812300ec27984f124ae14d429b81030202060c043808b96c201f60fa80e280f738b41278e42807700042b08563009600ec0008563005a00147c3925700db05a4132817e807700840008563005a00142b085350a6e0144036817b0076042491381ae80db005402fc5ed16c100ee02880010ac600b4002856102f604bc01d810280a300b4000856102360a9c29e85350a6e048c883815909fe00548a283130dca1b8c46e9355028e4d2a025d1730c2a040a024c1d90726217c4e6404785123b1c1288cc4805b00042908153069e048c0d8402183120a0200ac5350a6e005200bc0171c4e082c7184017849e08c47114015a11e13fa000c02d002a00040b583070042011c0ef8393002e01bc024804b036e194c8e6404b869e07ec1a3805e80930004025946100920c8c05a402d800205ac09e833d005a076c0008021008e0c1c0b581df07262f6a016c13d009600040b5802d07c6518419d8049802a012c22383070042011c0ef801700de00040b580af10de04ec0db402d827a008402481b7060e011c0ef801700de4734016882a809300540a983070096111c2bc800102d60eb4010804703be005c0378249078605042e292e70b721d0c7fd88191f121ccc62286650db60bc4149807d055e087c18d828b0d3e09a4081402d9f26052200ac01503c1008601680bd00020082016c0011866518c016813d1b8a06dc183800102c605aa016c00102d630cca318dc5036e0eac04581df09ba0e4c0f0832d034d005e000801703c200b409e80490522495ca314049805a04f4028804904b200040b5802d027a0ebc04581df07124b9c318834709c90126016813d002e0784028827d0092111a028c001005a04f404581df002e0784129816b00a251841158307030a06dc05d91cd02aa20ac9f1838880a30004016813d01164c82016c04b088e00b4024c1b710960c1a016c00102d60ebc1c8802d104a1d5c7ed402d800201240259461005a011c0ef801703c2478492d838701220e22025c01724ae0782024c001005a05ac1d7804907c616943d78f89009608ac0f781b6809700040b5804907c60ebc2d287af088e0ce41834049800205ac19e801703c200040b5802d008e077c1d78391079e042c3d787b107123e3c7c991e1070e09040a2844705360412016c00102d60ebc00b81e10722143c1e687af24ae3e3c1948001012e05aa00bc2e5002b00b4000816b066200040b583a905ca01ea000c01703c20cd40248447000206dc00b81e1060e19d42bb8275236220b43ce804b002a0f8c1998139091d012e00b81e1236220bc3c68001036e09fc0374049802e0784024829f027a022c0ef83610af606fc8d8882b1f2647141c3804b05820f8c00a872e8097005c0f08001036e15ec8d8882d0f3a09d44324049837e00040db80490096077c02381e50651012e2bd81b5037e005c0f08001036e0ec413a91b1105620b43ce82fb05820f8c00a806f03fa11aa000c0510002)) (q (ReplayFast.packedGroup 6 0x19c007809d0106031a036c09d01990086007809d0d3202bc066841500270214041400f813a003c34c8201015e0b0400280cd00b609040be8b6121aa469460982250a06008403682c102ae495c8a2801306b600dc070400f813a003c02b8b610199027681985d3059e201404e80af017a07dc1ec8ef30cbd02f640280af256a0834124817d017902be34c80ae813b4664402809c809f013c02840af818e090495a404f9c6e013c71340ad83121ffa02bc6990c2100b606680bf044a05f402b81ef04e204740ef802d03f6061c056406980d20634818406981ba00c42578225041a04bc2a880af081e044c003806881bb41242058615081a167c46d81cc81a709ac1328900819b03dc0ed40bf82f6014e0298ce1041633aa03cc0d32555015e0e382b880a708f41288f20805b0214112801f0292005410b802d21b600340298195082a18447e482a502e6015c15481e7057a039c1464053803e014a02bc0571e1a087477e4057882a088c0d6402d8c22089400f8149042e0054042841502e6003406e8495030a01e43018f0d037a065402b802d214a0a3c0668c971f9229e475382a905d602fc47d41bd9bfe0a7a06ec217001a021420a801f02e608940a481bd045a371490393c301b908b620a8079019a3f240f38f5908fa0aa2066c299120500b6066818500f2180c0168db709823cb210dc22518ca13ec0b542178c2a07560ee81828383157438840fd90b62422056c25b019a068c331807901fa3cba042c1e7003e09dc0428067052205f4120800d044a05240e080ad1c4e3cb408e8147048e01e2056c01f015a08940a49157220e007c112817d010a003427f85011df239b418a822d1d39070600f80ad04ee0214033829102fa0894120800d0292005458b811d0382441c1598021028e114c123825a838305f411284ff03aa440410b40ad810a0904006801f00ae4f0c02d8059240e005410d820502e60aa46f08f43038202b210dc21b049609b411a8e9c849708d4751421b9df209b478142179e463d0c6d984bf066a2862042c241007202142ed827e810b089400f814908e606940428e731ce209847a886f51ce90216112801f029211cc1fa800d042e3c0c04282611ea21bd47844217834a089400f814908e600e410b807f00b208b475242178df6089400f814908e606947a182611ea21bdc7a3414584de0512102c5050bd6089425140f783d6089c07b8f22837b0024008807e835b3bec1258ef8830f061c2f681ad0c1d06d61378204835b061c00f8225035a003402d935502922c5a0d6c01f0b9a011a0c3c187003e08940be910109fd06862e6827e830f007c0a9817d053d01a61068069025e002468f417784ce09ac484416b83ba06f47e74159895e08940da8be10b35036606c825104350366669824d1df5024e3318af700d705dc67c82511e5d019e00f81f30306077c0ee82b103060904035815903ba007c0f98225018e05240d0819503c643940b580d9039e085c04989011576019c69d84551d99024e0498067102905ae00f817d044a01ac0ca850103c617dc0d0818303ba077c12380151eee465c37340d9844a007c0638149030607740b580d90c2505ae112801f018e05240c181dd03be09044808613019a01dc03c816a81b3036412d406b830607740ef801f03e60ac4035801f03e60904161800d21ca3b82035c2c3001a007c0d6818303ba09040c381df03e60ac416281d503b61be403542c589fa0322161c2c3048240e40c142c3803e07cc0c181dd03be031c158c6991e3a2d7a0acc043206d01de03b8159019907560ea82b0858308940a441d5844e075215cce25041638ba15acfa901910a8e1ff85e68293052415a81ef03be09c40068b610bee0a8a15ad10702910ace7ab80f71e69056e0ad8eda855f003c5b041498292098413882ae85633c0c1058efa855f012c768820b1d8d076e0ed8f2104623cb20edc20b049e3d0a0a4c22703b5026e137809a80030524000408d811a000205dc0bb00010aae8068000854f1f0c000429f96ee0002034c06900010a7688e8000805300a4000429b87d20002029c05300010a4686380008517483c000417982f200020f1c1e300010a2692c8000850712a400042818ad6000213fc571000109f629c800082fb05f400042778ab2000213ad1fb000109c6605800084d325dc000426398320002130d20d0001096643d800081d303a400042559f2a0002017c02f0001094e8d68000849342dc00042478fee0002120cf65000108fe8458000846f403c00042258afa0002110c5890001087e28e80008433148c000420d8ac20002100c737000107f62bf800083f71cf400041f78e7600020f9c595000107c62c9800083df163c00041e58b1a00020f0c58b0001077e2b2800083bb158c00041db8002483460580f700963b120eac0f71df101be98b806e838f089c07b8e22801f17840078f1c837f17b486a82e3052906de0008f650ac6403c2378189247503c600085630bd203c20dac0010ac2136a0d7cad90001051e0a38c8c834f1aec295419d84f62e141168239196906360039096831711d409e418980720e120c3c5d31ac106160ee8908805b3cbc7a382231eb5005600a922b0001005600a801f8a42000200ac153003e00b40d8801503074824000417b849a089c07b8cde810b3c140d28ef8805b) (q (ReplayFast.packedGroup 6 0x740b18b86805b007c085802d017e459c00a910103c500b6085801f003a089488381f304c200b2085c01f018e033420a8084820b07ec51240fb83ae2a7a070c0fb047a07b4718409d820a04aa029c09d00a5036e67481ed1e75031608f817502e204aa055c24f1bd1025604a811280a7014c645409d847a07b46f0406780ce378a04ac24f04163782044c0310fa901c604a8a090d76283a031c0e1047a07b478240538462323a013c0710216442c10f805300ba13cc0cc806302be007c8b58089004e1a040ff80790139009e0af84f3003e45ac12f80c503fe14fc05581fb0d4607745bf845d004e141a044d16b0112097c4b080c503f61a8c91d82cf27a231b2062d089013b42fc1858b5a81131a040f381ff00f2328a038c01f00ba01c2031c12300c608f46d9400180024f442064001a7a2421406d923b0001018e0f6812280a7042c88584f3012613a4279801f044a00c4029805d0216442c10f916b011210347d4923b082205ac1ba806303320b7c04e8247022e3f1c0f380c4822f0174085910b043e45ac134811703320b7a031c19f03f63fac031408983c213cc00f803100a60174085910b043e45ac00490c90372141c08c8089033e2dc463481312302232a044c043044a022404e8269048e31a408b411988ba4ad208bc6631256063c12b409d841202741568c6b0d0102260dc804322d6501c16f880f0812117475880890412083a044c26907820e6ca00406398d204c2029c05d0216087c029803f22e6233422f8031043e10448b5801f0a0e0e041b9890f252e0b84031835918790176085910b043e040c01f841109d245cc27981010062017494b846504420222086c5af22e5022601f81930111042e279804c81ef03dc0f6810c820b07b4085407180e601c447040fb994608c464f40ef86b6082408c4093812603bc11e8d0281df08c404940e199aa08c466c40dd9abe11e409e40d7820203fc02d92ae81970d6c10480cb0416093c78240198012004400c80810d85033e0c4841081973bf41188ef88183077c1008722815b02b41058251198502b6660823d1d890126056804902760304a02803f22d6332411e809a81833324024824d043e0412057c21f209102b602480ad19de08c467e40ad83da08f47a44049815e012405640af815a17b48b382e3015e03043fc9131020209440a08c9101de3412060c25118e102be05682511a0d02b60568ee521da435405680af1e6a3a7c8af85cf045e39ba057c0ad19ca43b467e40ad83da339405681eb19ed02b610f916b0bfe435460140a1814208c41278dac814336cc1058dae813b0d7436c858504623682044c61104a602240b040939e9e07b4679408984623bb2035c35d0caa0d6a00ec06b003a089412082610c2901ae00e8103015e014e10681dd22e500760358053003a031c160808880d70074308405382b6093c763401d815a09dc0f986990522007400281810142017c029401d83e607ec0d4817d058202fc0808241013a061c460801500d6024c07d801d0d7a0f4445b8a08815b02b4057c22503dd02b60f980c7019a016c0ee800f018102860be8165220e02840a291a701fd02860b28033063e0a7a04ec28b048223742e582250da21aac8b385028113060415f4077840e1aec04b40519c56388c23e8d4a809f0144027828704063892033c20b1bbd012612780d680471b640aa400f8062188400781e10046012403a80a10a0d013605681388093051c011800f03c21884018869900ea012410f8507256a05b40508d7f001239e2024c02309e6003a011c02300ce001201ac1cf209601da011c0dd013a1a54100869903f6003c11081e10112087c0a48035145a008c59486bb015e1744872804c8047022404e81fb0402003c0f082210d321a5406e8035145a052400b816d043e05942858621006201241159131019e495c05080cb15e6008c01b84a5023902be057824f04163d2a057cf2704623cda024c55f012e1aec0e081a3103e20843ef87cf098e130c08b8531015e116a01ac149002e087c28581d901c200d40048019050227340b482070ab6068c02490a90335038600b81d902da087c02a805905420a544e680e103462a4c1a4812f1fc62992070cec904623b1201ac01702da188403a80310142154457984ab004600d401981d9069203840b981a3139a2944522822b1fc627da0b9ca3d1486079c2ae81a681c303840578a3d0a52290a070c0e102ce34420a4c62100ea00c405087d4825f2a640ec8a2c823b0d6c2f340af823a059c22a80ae823b1154089cddb04623772070cd150416345a044c0dd013a1a5434c800f03c2038408980310c4201d400b87d521aa02249808295209623da089c031001e0784110809d0d32188403a80dd01c2044c00b806120061f52089c06d002d038604e869901ba003c01881e1044207ec07040f79912093c64740e79a02093c67340e182ca01e489881d1078e01b4812816c81bb003c10f92b4815b08c41278ec4813b051c04e800f0442078401880ad00ae05b40508af3043e007c8a2800f003e001402b809d015a02f600b81390462093c6ed81671b5902be6d782311b59028604480a11cf10276157814680db06e489881d100c20f1c87487d480431a34765400f813a003c0fd81f71e3a1844010841d018d008600781fb0c2201b2007c0210c22) (ReplayFast.packedGroup 6 0x340ea8013006a087c8b5804100720d349d08117005e01c201cc21f00720d7404980e124ae1d0432880cf00f100e6104835b00c500d60018027043e45ac00981d5001a010401a88cb0fce17d40fc86a303f60384080913100f100d611281190d3a0d6c1ae85d303f2192c233923b03ea1b44070810325ba00d408b40038c220a6c009800d00061fe42f48019a1d603b2001c611007243ac2f585ef043e5014003800921c6505411281130152006400981d5001a000c422819d06b60d7409993f51d2e09e414984e902be1f3417f8b8308ee026a01cc013001a02b200cc6110032004c0ee80490d320a2200cc6210026075400686110b9e087c8b590630c1e089423682911d4217a401e91410896142434f83750d2207ec03c80a680270754041801303aa00340ee823f00320afc10f800b0c2245140138281007202f200cc1d503ba004c0fe800d04c6002c92b82a100fe16bc01c846d0086032a009c1d5008e01141128013001a07740418611015207c400c87f9107242640c580dc808f00a4023801303aa087c006804f009a041c0ae9074809f087c0059145004e0afc05e8039020e41d48b5807f21560164088824520dd011e014801303aa087c0059145004e003414d8683057e02f40838111008e00e403f40478d0601544e880f503ce028a014c22504c1004e02b8029008e00e40ea801300fe182402780590545013e01c800b003a01fc5e984ad043e437415d914522d604ca014c0470072075402b824100521044027807e80af0754041404f9fd6305a023c1d5001a0134009c013008b0694041802b843e0072009c02b0026011414a90450bde0f0c0f4404583ba426423682370a82010e02b81f0805707742e48f8b08da426400a8059052a1fe40f84015806601fa009c40301e1003686a80450026006c9f980150026006c0228043005600f40818007222a046400693d1091e13cc027400da22a003486a8b7106422e2c03981c28057005400680130036011402190d50056011c02e8b7116222e2c0e1806b0d0601ce07a824301f901ae0fd814e80bb435417180611ffe45fc2cf875d042a037c04683c10395011e009802b0086084c93d859f205e509c236402b803648c48a78b60802b004c00d802b008a010c86a801500ca007402e822509ce05ac9f9802306b6495c042401b80b600dc03f4015808a004c00a90d51c964fca00ac0450086042c0098e4b008a010c1ad801509e6011a00ac0131c96011402180c706b6392c86a84f100d600541e280df1716070c0f38073198d004e02290d5082a020400d801309ce13cc278801f044a43542f3835b06ba01ac92b837d02d6021606b807d85c6018403e401b808a020427384f3043e007c11290d5091e021412c85e707ae0f640fb8b610062035c20d93e702d6038c0a1801b06fe0d6417087f31195021602290d5082a004e00988ca8103010c022804f882a007400980c6808f057c0274015802a0f0c03540458bda183c2e7804300be40c42f682e322ce441c86a80471706007c10f860f219613c430885a1175602a4060826b08f224ac14d8b83033a0d6c65482c90d0e070c0398cca808743b402190d51196435402193f3008a45ac5e78bd504a9010e02d804280ff0204032807e800706ec00185af0a99010e239803900ca0202020c04104f608e411d8cc6808309ec1b38cbe807f007c0428275082a3dfa006c02d0c220a0c01f800d042e0102006c085082a007c112820d001a12bc4bd82a7032a02ca020c03f010a105400f80cc807f00fc020835300863e0c1a88283003e0894138817d0cc602ec032892b0465019600f801c807f010c0ea804106a60a0c11280e500ca09c46348663016200fc0e980ea80cb1ad40ea8f9700820d441a98043050601941ec83d700e2041400f822504aa04842668197011e1522032c25300e1010e00f80c680830104006811c8083010400f81b103660a0c3318109026a010c162814a8083032400f81b10366042408282250082049c0324041826a010c020814b21aa166a08ec01f036606c40928105018e047410d82b48193007c0d8815102a606cc08e814b09fa032414181290d3608a49f9411d803e06c40a981b309b2010c064811d0252056208ec0431eee104a082c53b030503d630e86670cd227d2006c0f5025208644a18105001a0472082c129043206cc1a98105005a1d02032c21b00c90416106827481eb0864094817d053902a60548105042202a407a810583ba0a2207ac12b148a03d4096812b015228ec5128a4b02f21aec12e81a30c2e3d0207ac12d02560414091850b07920d241d7812f149603d42a2817f0dc23a12097c12b148904b605481df051104ae0548252824702a40f94105805a256a054c02d12b6041405481fb02fe28941c983490482495c522926d142d02a605481058402292a054c105075e0904100802d072604b47e291c502560c8c1a480a91032048c92b8284825b0904522412b8726356c8e2412393062bac4338ae4809f01e40274069818e01a40e6411f88f235a208ec01d036600e489d411983f61a8208bc257046207b46784113890204dc27c402d844a007c130802d0482102c5d39049002a007c7bb812d019207ec089827306a9044e00a802d0482102c7bb802d04822e9c824801f256a45cc8288615206606ac0a6812d03f6)))) (q (q (ReplayFast.packedGroup 5 0xac1128065001e006400482bf000a07ec00b8b610196000c25a93aa802f0024032804300090026007802b0012005c00d90d520dd002600e800f00320784018802700560894032802100120252010c01d00320784018822500ca0084004c0d700b6139c3e0807f205e154400485ab000603ca010c167003a0194005821f00564514050400f803a009c015806501ee027400782bf02de331c00e80270046123c11282690056027407b8065057e059c062816f02da04048bf821f060604fc015824f004231f450e91d9069a030c07340238056007401380f700ca0afc062816d02060404043802306b6495c03e400f805605b4080917f02060074087869d03c21884007807508c20222015c01d0056087c025402b8056033c2d18002803f02a415b811f1e0d00660f9801509e6006401c8ece8033082c76c4015806a006401e801522fe00fc0328019002a09f400e80f9036e001401e805b0076007c308807b02ce44146d8824f1b79005600c803d00b6005407f403fa20e1a8201ec0650076006400f822504a600f401f8259000900fe048801d00ca059c01f8db4807b0894129801d00ca00ec00c801f04b202440028167007a028401fd227220900f600e8611007a015410591051b6100f6054820b08ee35ca01dc0190073089412982590c2900d600c8083007e006601d8019006a07b41278ce90bfe024c2788d0d205e437401c4035803200ec0f685ff012617dc0188b7d1a1a093c674803500731ba468540358b3e16ac26892430da2102c0ef82ab08ba1f5200cc03b0072340c00c85ed008602bc07640198072340c00c804119e60b8c01c8d030c2200d43498d09007a31ca01ac0391a0600640208cf3006a33a40248453008a45fc6b381011201011601c8d030d3e1842020c415006a03b200cc0391a060064020803a808716ac00140398072010c022404784d602a2022c2511d9d010e01d823d1db200d4020c1dd09d607c201ec479015100e612880db0126094c8b58e7d21aa00e201dc03b007a01040f5824d1a05010601d803d014a33ea01ec22504a607940ee9048807308bc757401f8072377c01e80411bc6089c11e8de51926007c0224041807a00e46ef9031000e094ca02403d8072377c6f481ed046207ac6498de31bca433c2788deb0dd237b201cc0ab07ea09440339107192500d61299048805f13cc0364013852e3532006c415002e1a5c054820b00a1000e0148013001a000c0b68003043e004c0ea800d22d6009c1128053006a01044658039091e00bc07087fb0a1212dc01e81010206043406884a4807b05dc01e825f01f6258201ec8eb126204fc489402f8006) (ReplayFast.packedGroup 4 0x495c017837706da0d6c10480d5032216da00bc0150032001401680830016006c654835b0412005c06c401b800a00b4041800b286e006c00e8209040a43b406c401d863a220c37281c921d6036200dc005005a020c1ad835d078a195437290eb05c602fa00cc0150016495c002802d01060d6c1048115030207b466b4015800a002c009802d010607f40af835b0412005406c40178d2e43b400f4015805a098407480b480270014100802d0106087c279802724ae055c1ad820901aa16dc698916b0171003e002802d010600540af80ee801b001401688e08017001400580a90536034a005c005005a01e400280df0152002c709869703ce3822005cd4908f23832004c0a91491001600e80090c22087c0158065001e005c00c869703f6006c00280f90152002c8c486910116004c0068b66801700740048611001e005c00280f900420064019807f002201940fd86990016087c11281c509f2008c8a280b701720d6c001c6b30005008e03291452391008600c81fb0d2e01941ae86d9003d001600d801d0012184400b801903f61a64032821f044a071427c802b0c1211b401b8005036a025c0b4807703463cf422b8d36803700243088017003207ec34c806524ae0a843b1820900fe00dc019806e802f003c01580ac801f017c004c01d004e)) (q (ReplayFast.packedGroup 3 0x60028001005a020c003802900d1001e002800103e605f4016808300161a5c0df80bf21d617ac0d74001800a00b4041800b0002001c03c800f014e03849e890eb0cf60262003c0050002089410f802d0106002c1e381d124ae009c1ad8209055a0354824941503ba31ac00981f08003089400584f30f8e0014016807909e613c486a821f0106002c0008011000e018400685c304124fcc876811a80030014818832100020272007c005005a01e407081a1014d0036005802d06b60d7459880250591002e005802d001a07ec1e0925707cd00360238005001600340fe802d010600c40078201002a005c10f81e103a2) (q (ReplayFast.packedGroup 1 0x14000817680070004002817712050006000802d03f6000c04f800a800700040fd87d1000e0034a2086630005003600280d30151001e00081fb04a5) (ReplayFast.packedGroup 0 0x2002412f80028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30393 : (runProg 6 (evenMask 217) (s30393,get4 s30393 0) p30393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h40 h60 h63 h64 h78 h80 h84 h88 h100 h103 h104 h107 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s30393 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z894 20),(R (R Z5116 u14 14) u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1736,(R (R Z6466 u24 24) u88 88),Z1736,Z1736⟩,⟨(R u60 Z2645 60),(R Z7419 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4176 u14 14) u78 78),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1171 u24 24),Z5254,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u40 Z2032 40),Z6757,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R Z2836 u103 103),Z7564,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4759 u14 14) u78 78),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1388,(R Z5615 u100 100),Z1388,Z1388⟩,⟨(R u107 Z2237 107),Z6871,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7696 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z579,Z4970,Z579,Z579⟩,⟨(R u93 Z1494 93),(R Z6044 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7181,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z981,(R (R (R Z5138 u14 14) u78 78) u100 100),Z981,Z981⟩,⟨Z1820,Z6508,Z1820,Z1820⟩,⟨Z2734,(R (R Z7443 u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z276,Z4356,Z276,Z276⟩,⟨(R u29 Z1260 29),(R Z5290 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u40 Z2049 40),(R Z6786 u80 80),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7596 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z489,(R Z4816 u100 100),Z489,Z489⟩,⟨Z1412,(R Z5682 u103 103),Z1412,Z1412⟩,⟨(R u107 Z2275 107),(R (R Z6945 u64 64) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3204,Z7734,Z3204,Z3204⟩⟩,⟨⟨Z605,Z5010,Z605,Z605⟩,⟨(R u93 Z1531 93),(R (R Z6188 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z7239,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4077,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u20 Z1010 20) u24 24),(R (R Z5161 u14 14) u78 78),(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨(R u40 Z1836 40),Z6574,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2769,(R Z7476 u80 80),Z2769,Z2769⟩⟩,⟨⟨Z310,Z4496,Z310,Z310⟩,⟨Z1329,(R Z5486 u103 103),Z1329,Z1329⟩,⟨Z2156,(R (R Z6819 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u60 Z2962 60),(R (R Z7640 u24 24) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z536 u43 43),(R Z4878 u103 103),(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5769 u100 100),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2319 109),(R Z7033 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7767 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z729,(R (R Z5060 u14 14) u78 78),Z729,Z729⟩,⟨(R u93 Z1582 93),(R (R (R Z6304 u24 24) u80 80) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2527 49),(R Z7291 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4151 u14 14) u78 78) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,Z5222,Z1128,Z1128⟩,⟨Z1960,Z6680,Z1960,Z1960⟩,⟨Z2785,(R (R Z7509 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4733 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1358,Z5552,Z1358,Z1358⟩,⟨Z2186,Z6841,Z2186,Z2186⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7671 u24 24) u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4917 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1469 29),Z5978,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2356 109),(R (R Z7112 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3373,Z7823,Z3373,Z3373⟩⟩,⟨⟨Z787,(R (R (R Z5094 u14 14) u78 78) u103 103),Z787,Z787⟩,⟨(R (R Z1656 u80 80) u88 88),Z6360,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),Z7364,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5120 u14 14) u78 78),Z926,Z926⟩,⟨Z1757,(R (R Z6474 u24 24) u88 88),Z1757,Z1757⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R (R Z7428 u24 24) u80 80) u88 88),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4198,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,Z5263,Z1186,Z1186⟩,⟨(R u40 Z2036 40),Z6769,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2840,(R (R Z7572 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4764 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z5633,Z1393,Z1393⟩,⟨(R u107 Z2241 107),(R Z6880 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7702,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z583,Z4977,Z583,Z583⟩,⟨(R u93 Z1498 93),(R Z6100 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2467,(R Z7197 u80 80),Z2467,Z2467⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z986 u84 84),(R (R Z5143 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u40 Z1824 40),Z6534,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2749,(R Z7448 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z286,Z4374,Z286,Z286⟩,⟨(R u93 Z1286 93),Z5426,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2055 40),Z6793,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u113 Z2921 113),Z7614,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z501,Z4824,Z501,Z501⟩,⟨Z1416,Z5718,Z1416,Z1416⟩,⟨(R u45 Z2298 45),(R (R Z6973 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3208,Z7739,Z3208,Z3208⟩⟩,⟨⟨(R Z612 u80 80),(R Z5016 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1554 29),(R Z6230 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z7246,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4130 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z6586,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,(R (R Z7489 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z320,Z4534,Z320,Z320⟩,⟨Z1336,Z5516,Z1336,Z1336⟩,⟨Z2162,(R (R Z6824 u24 24) u88 88),Z2162,Z2162⟩,⟨Z2982,(R (R Z7646 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z543,Z4899,Z543,Z543⟩,⟨(R u60 Z1432 60),(R Z5789 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2323 109),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3316 u124 124),Z7782,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z767,(R (R Z5064 u14 14) u78 78),Z767,Z767⟩,⟨Z1606,(R Z6314 u80 80),Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R Z7300 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3644⟩⟩,⟨⟨⟨Z139,(R (R (R Z4157 u14 14) u78 78) u103 103),Z139,Z139⟩,⟨Z1141,Z5230,Z1141,Z1141⟩,⟨(R Z1971 u104 104),(R (R Z6719 u24 24) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2796 63),Z7516,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u40 Z357 40),Z4742,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1368,(R Z5562 u103 103),Z1368,Z1368⟩,⟨(R u107 Z2219 107),(R Z6847 u64 64),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u60 Z3054 60),(R (R Z7675 u24 24) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z567,(R Z4927 u100 100),Z567,Z567⟩,⟨(R u29 Z1477 29),Z5992,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2361 109),Z7119,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3430,(R Z7832 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z797,(R (R Z5100 u14 14) u78 78),Z797,Z797⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6402 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),(R Z7387 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z931 u84 84),(R (R Z5127 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1762 u100 100),(R (R Z6480 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z7432 u24 24) u80 80) u88 88),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z244,Z4246,Z244,Z244⟩,⟨(R Z1195 u88 88),(R Z5275 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2040 40),Z6774,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7576 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4773,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,(R Z5663 u100 100),Z1402,Z1402⟩,⟨(R u60 Z2256 60),Z6907,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7716,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z590,Z4991,Z590,Z590⟩,⟨(R u29 Z1502 29),Z6136,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2484 u80 80),Z7204,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z993 20),(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1828,Z6546,Z1828,Z1828⟩,⟨Z2754,(R Z7455 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R Z295 u78 78),Z4422,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1304,Z5441,Z1304,Z1304⟩,⟨(R u109 Z2115 109),Z6801,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2939 113),Z7630,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4841 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1420 60),Z5736,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2306 45),(R (R Z6979 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7752,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(R Z5029 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1564 29),Z6238,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R Z7256 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4137 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R (R Z5176 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1930,Z6630,Z1930,Z1930⟩,⟨Z2777,Z7498,Z2777,Z2777⟩⟩,⟨⟨Z332,(R Z4556 u100 100),Z332,Z332⟩,⟨Z1347,(R Z5534 u103 103),Z1347,Z1347⟩,⟨Z2176,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2176,Z2176⟩,⟨(R Z2993 u124 124),(R (R Z7653 u24 24) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4908 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1445,Z5807,Z1445,Z1445⟩,⟨(R u109 Z2328 109),(R (R Z7083 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3331,(R Z7790 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5069 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z6332 u80 80),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2553 113),Z7321,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4163 u14 14) u78 78),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1145 u88 88),(R Z5237 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1975,Z6743,Z1975,Z1975⟩,⟨(R u63 Z2804 63),Z7532,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z364,Z4749,Z364,Z364⟩,⟨Z1375,Z5577,Z1375,Z1375⟩,⟨(R u107 Z2223 107),Z6853,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u60 Z3061 60),(R (R Z7680 u24 24) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z571,Z4932,Z571,Z571⟩,⟨(R u93 Z1486 93),Z6004,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),Z7131,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3462,(R Z7842 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5105 u14 14) u78 78) u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),(R (R (R Z7399 u24 24) u80 80) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,(R (R Z5131 u14 14) u78 78),Z936,Z936⟩,⟨(R Z1789 u43 43),(R (R Z6488 u24 24) u88 88),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2713 113),(R Z7437 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z266,Z4326,Z266,Z266⟩,⟨(R Z1199 u88 88),Z5283,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2044 40),(R (R (R Z6781 u24 24) u80 80) u88 88),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2877,Z7583,Z2877,Z2877⟩⟩,⟨⟨Z469,Z4804,Z469,Z469⟩,⟨Z1408,(R Z5672 u103 103),Z1408,Z1408⟩,⟨(R u60 Z2261 60),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R Z3183 u61 61),(R Z7722 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z595,Z5000,Z595,Z595⟩,⟨(R u29 Z1509 29),(R Z6174 u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z7220,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4020 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1003 20),(R (R (R Z5155 u14 14) u78 78) u100 100),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1832,Z6560,Z1832,Z1832⟩,⟨Z2762,(R Z7469 u80 80),Z2762,Z2762⟩⟩,⟨⟨(R Z299 u78 78),Z4462,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1322,(R Z5471 u100 100),Z1322,Z1322⟩,⟨Z2145,Z6812,Z2145,Z2145⟩,⟨(R u60 Z2957 60),(R (R Z7636 u24 24) u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z512,Z4854,Z512,Z512⟩,⟨(R u20 Z1424 20),(R Z5757 u100 100),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2315 109),Z7016,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3305,Z7757,Z3305,Z3305⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5047,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6294 u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2519 113),Z7275,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4144 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1116 u24 24),Z5210,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1943,Z6648,Z1943,Z1943⟩,⟨Z2781,(R (R Z7505 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z347,Z4616,Z347,Z347⟩,⟨Z1354,(R (R Z5543 u100 100) u103 103),Z1354,Z1354⟩,⟨Z2182,Z6833,Z2182,Z2182⟩,⟨(R Z2998 u124 124),(R (R (R Z7659 u24 24) u64 64) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4912 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5962,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2332 45),(R Z7094 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3341,Z7819,Z3341,Z3341⟩⟩,⟨⟨Z783,(R (R Z5090 u14 14) u78 78),Z783,Z783⟩,⟨Z1645,(R (R Z6348 u64 64) u80 80),Z1645,Z1645⟩,⟨(R u113 Z2557 113),(R Z7352 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3704⟩⟩,⟨⟨⟨Z178,(R (R Z4171 u14 14) u78 78),Z178,Z178⟩,⟨Z1161,Z5247,Z1161,Z1161⟩,⟨(R u40 Z1987 40),(R (R Z6752 u24 24) u88 88),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2817,Z7552,Z2817,Z2817⟩⟩,⟨⟨Z380,(R (R Z4755 u14 14) u78 78),Z380,Z380⟩,⟨Z1382,Z5603,Z1382,Z1382⟩,⟨(R u107 Z2230 107),Z6866,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u60 Z3068 60),Z7688,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z575,Z4961,Z575,Z575⟩,⟨(R u93 Z1490 93),Z6020,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2397 45),Z7152,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3470,(R Z7851 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5110 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1729,(R (R Z6454 u24 24) u88 88),Z1729,Z1729⟩,⟨(R u113 Z2616 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z900,(R (R (R Z5117 u14 14) u78 78) u100 100),Z900,Z900⟩,⟨Z1737,(R (R Z6468 u24 24) u88 88),Z1737,Z1737⟩,⟨(R u60 (R u20 Z2646 20) 60),(R (R (R Z7423 u24 24) u80 80) u88 88),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4182 u14 14) u78 78),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1172 u24 24),Z5256,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u40 Z2033 40),Z6758,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7565 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z4760 u14 14) u78 78) u103 103),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1389,(R Z5617 u103 103),Z1389,Z1389⟩,⟨(R u107 Z2238 107),(R Z6873 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u60 Z3076 60),Z7698,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z580,(R Z4971 u103 103),Z580,Z580⟩,⟨(R u93 Z1495 93),(R (R Z6054 u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,(R (R (R Z7190 u24 24) u80 80) u88 88),Z2435,Z2435⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z983 u84 84),(R (R Z5139 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1821,Z6524,Z1821,Z1821⟩,⟨Z2743,(R Z7444 u80 80),Z2743,Z2743⟩⟩,⟨⟨Z277,Z4362,Z277,Z277⟩,⟨(R u29 Z1261 29),Z5296,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u40 Z2050 40),(R Z6787 u80 80),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7598,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z495,(R Z4818 u103 103),Z495,Z495⟩,⟨Z1413,Z5688,Z1413,Z1413⟩,⟨Z2281,(R (R Z6947 u24 24) u88 88),Z2281,Z2281⟩,⟨Z3205,Z7735,Z3205,Z3205⟩⟩,⟨⟨Z606,(R Z5012 u100 100),Z606,Z606⟩,⟨(R u93 Z1533 93),Z6192,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z7241,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4122 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u20 Z1014 20) u24 24),(R (R Z5163 u14 14) u78 78),(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨(R u40 Z1837 40),Z6576,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2770,(R (R Z7478 u64 64) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z314,Z4498,Z314,Z314⟩,⟨Z1330,Z5489,Z1330,Z1330⟩,⟨Z2157,(R (R Z6820 u24 24) u88 88),Z2157,Z2157⟩,⟨Z2965,(R (R Z7641 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z539,(R Z4879 u103 103),Z539,Z539⟩,⟨(R u60 Z1429 60),(R Z5772 u100 100),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2320 109),Z7039,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7776,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z747,(R (R Z5061 u14 14) u78 78),Z747,Z747⟩,⟨(R u93 Z1590 93),(R Z6308 u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R Z7292 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4152 u14 14) u78 78) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1131,(R Z5225 u100 100),Z1131,Z1131⟩,⟨Z1967,Z6704,Z1967,Z1967⟩,⟨Z2786,(R (R Z7510 u24 24) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R Z352 u103 103),Z4734,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1359,Z5554,Z1359,Z1359⟩,⟨Z2187,Z6842,Z2187,Z2187⟩,⟨(R u107 Z3041 107),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z559,(R (R Z4919 u14 14) u78 78),Z559,Z559⟩,⟨(R u29 Z1470 29),(R (R Z5982 u24 24) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),(R (R Z7113 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3375,(R Z7826 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z794,(R (R Z5095 u14 14) u78 78),Z794,Z794⟩,⟨(R (R Z1657 u80 80) u88 88),Z6378,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),(R Z7369 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R (R Z5122 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1759 u100 100),(R (R Z6476 u24 24) u88 88),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R (R Z7429 u24 24) u80 80) u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4206,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,Z5266,Z1187,Z1187⟩,⟨(R u40 Z2037 40),Z6770,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u40 Z2843 40),(R (R Z7573 u24 24) u88 88),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4766 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5643,Z1394,Z1394⟩,⟨Z2242,(R Z6882 u64 64),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7704 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z584,Z4979,Z584,Z584⟩,⟨(R u93 Z1499 93),(R (R Z6122 u24 24) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2473,(R Z7199 u80 80),Z2473,Z2473⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z988,(R (R Z5144 u14 14) u78 78),Z988,Z988⟩,⟨(R u40 Z1825 40),Z6536,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2750,(R Z7449 u80 80),Z2750,Z2750⟩⟩,⟨⟨Z289,Z4402,Z289,Z289⟩,⟨(R u93 Z1287 93),Z5432,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,(R (R Z6794 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z7618,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z505,Z4831,Z505,Z505⟩,⟨(R u60 Z1417 60),Z5720,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2301 45),(R (R Z6975 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3209,(R Z7740 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R Z613 u80 80),(R Z5019 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1555 29),(R Z6232 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z7247 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4132 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z6588,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,Z7490,Z2774,Z2774⟩⟩,⟨⟨Z328,Z4536,Z328,Z328⟩,⟨Z1342,Z5523,Z1342,Z1342⟩,⟨Z2165,(R (R Z6825 u24 24) u88 88),Z2165,Z2165⟩,⟨Z2989,(R (R Z7648 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z544,(R (R Z4904 u14 14) u78 78),Z544,Z544⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5791 u103 103),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2324 109),(R Z7072 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,Z7784,Z3323,Z3323⟩⟩,⟨⟨Z768,(R (R (R Z5065 u14 14) u78 78) u103 103),Z768,Z768⟩,⟨(R Z1627 u24 24),(R Z6316 u80 80),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2550 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3645⟩⟩,⟨⟨⟨Z141,(R (R (R Z4159 u14 14) u78 78) u103 103),Z141,Z141⟩,⟨(R Z1142 u88 88),Z5231,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1972 u104 104),Z6720,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2797,Z7519,Z2797,Z2797⟩⟩,⟨⟨Z358,(R Z4743 u103 103),Z358,Z358⟩,⟨Z1369,(R Z5564 u103 103),Z1369,Z1369⟩,⟨(R u107 Z2220 107),Z6849,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u60 Z3055 60),(R (R Z7676 u24 24) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z568,Z4928,Z568,Z568⟩,⟨(R (R u29 Z1483 29) u61 61),Z5994,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2363 109),Z7124,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3434,(R Z7839 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R Z798 u14 14),(R (R Z5102 u14 14) u78 78),(R Z798 u14 14),(R Z798 u14 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6404 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),(R Z7396 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z932 u84 84),(R (R (R Z5128 u14 14) u78 78) u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1763,(R (R Z6482 u24 24) u88 88),Z1763,Z1763⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z247,Z4314,Z247,Z247⟩,⟨(R Z1196 u88 88),(R Z5277 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2041 40),(R Z6778 u64 64),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2867,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z452 65),(R Z4776 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1405,(R (R Z5664 u100 100) u103 103),Z1405,Z1405⟩,⟨Z2257,(R Z6916 u64 64),Z2257,Z2257⟩,⟨(R (R Z3180 u61 61) u64 64),Z7718,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z591,(R Z4994 u103 103),Z591,Z591⟩,⟨(R u29 Z1504 29),Z6154,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7208,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z997 20),(R (R (R Z5150 u14 14) u78 78) u100 100),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u40 Z1829 40),Z6548,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2756,(R Z7457 u80 80),Z2756,Z2756⟩⟩,⟨⟨Z296,Z4444,Z296,Z296⟩,⟨Z1307,Z5449,Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z6803,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,(R Z7631 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z509,Z4844,Z509,Z509⟩,⟨(R u20 Z1421 20),(R (R Z5753 u100 100) u103 103),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6988,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7753 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z5031 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1565 29),Z6240,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z7259,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4138 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,(R (R Z5183 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u40 Z1936 40),Z6632,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2778,(R (R Z7501 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z334,(R Z4589 u103 103),Z334,Z334⟩,⟨Z1348,Z5535,Z1348,Z1348⟩,⟨Z2177,Z6829,Z2177,Z2177⟩,⟨(R Z2994 u124 124),(R (R Z7654 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4909 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1451,(R Z5828 u103 103),Z1451,Z1451⟩,⟨Z2329,Z7088,Z2329,Z2329⟩,⟨Z3333,(R Z7795 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5071 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1631 u24 24) u64 64),(R Z6340 u80 80),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z7337 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4164 u14 14) u78 78),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1146,Z5240,Z1146,Z1146⟩,⟨(R Z1976 u104 104),(R Z6747 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2805 63),Z7533,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4751 u14 14) u78 78),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1376,Z5587,Z1376,Z1376⟩,⟨(R u107 Z2224 107),(R Z6855 u64 64),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u60 Z3062 60),(R (R Z7683 u24 24) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z572,Z4952,Z572,Z572⟩,⟨(R u93 Z1487 93),Z6006,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7136 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3463,(R Z7845 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5106 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6440,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),(R Z7400 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z941 20),(R (R Z5133 u14 14) u78 78),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u107 Z1811 107),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨(R u113 Z2719 113),(R Z7438 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z269 u14 14),Z4334,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1200,(R Z5285 u103 103),Z1200,Z1200⟩,⟨(R u40 Z2045 40),(R Z6782 u80 80),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2888 u88 88),(R Z7587 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z475,Z4809,Z475,Z475⟩,⟨Z1409,Z5675,Z1409,Z1409⟩,⟨(R u60 Z2262 60),(R Z6936 u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3195,Z7723,Z3195,Z3195⟩⟩,⟨⟨Z599,Z5003,Z599,Z599⟩,⟨(R u93 Z1527 93),Z6180,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2491 49),Z7223,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4050 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1004 20),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1833,Z6564,Z1833,Z1833⟩,⟨Z2763,(R Z7471 u80 80),Z2763,Z2763⟩⟩,⟨⟨Z300,(R Z4474 u100 100),Z300,Z300⟩,⟨Z1323,(R Z5473 u103 103),Z1323,Z1323⟩,⟨Z2146,Z6813,Z2146,Z2146⟩,⟨(R u60 Z2958 60),(R (R Z7637 u24 24) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z513,Z4869,Z513,Z513⟩,⟨Z1425,(R (R Z5763 u100 100) u103 103),Z1425,Z1425⟩,⟨(R u109 Z2316 109),Z7019,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3306,(R Z7758 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5052,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6296 u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2521 113),Z7280,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4146 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1117 u24 24),(R Z5214 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1949,(R Z6650 u64 64),Z1949,Z1949⟩,⟨Z2782,(R (R Z7506 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R Z348 u103 103),(R Z4630 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1355,(R Z5546 u100 100),Z1355,Z1355⟩,⟨Z2183,Z6834,Z2183,Z2183⟩,⟨Z2999,(R (R Z7667 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z555,(R (R (R Z4913 u14 14) u78 78) u103 103),Z555,Z555⟩,⟨(R (R Z1464 u84 84) u124 124),Z5966,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2334 45),(R (R Z7095 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,Z7820,Z3351,Z3351⟩⟩,⟨⟨Z784,(R (R Z5091 u14 14) u78 78),Z784,Z784⟩,⟨(R (R Z1653 u80 80) u88 88),Z6350,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z7353,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3706⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4172 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1167,(R Z5250 u103 103),Z1167,Z1167⟩,⟨Z1993,Z6753,Z1993,Z1993⟩,⟨Z2820,Z7554,Z2820,Z2820⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4756 u14 14) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1383,Z5606,Z1383,Z1383⟩,⟨(R u107 Z2231 107),(R Z6868 u64 64),(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨(R u60 Z3072 60),Z7690,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z576,Z4964,Z576,Z576⟩,⟨(R u93 Z1491 93),Z6024,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7159,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3472,(R Z7852 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5111 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1730,(R (R Z6456 u24 24) u88 88),Z1730,Z1730⟩,⟨(R u113 Z2617 113),(R (R (R Z7411 u24 24) u80 80) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z901,(R (R Z5118 u14 14) u78 78),Z901,Z901⟩,⟨Z1755,(R (R Z6470 u24 24) u88 88),Z1755,Z1755⟩,⟨(R u20 Z2647 20),(R (R (R Z7424 u24 24) u80 80) u88 88),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4183 u14 14) u78 78),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1173 u24 24),(R Z5258 u100 100),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u40 Z2034 40),(R Z6764 u80 80),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7567 u24 24) u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4761 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,Z5620,Z1390,Z1390⟩,⟨(R u107 Z2239 107),Z6874,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7699,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z581,Z4972,Z581,Z581⟩,⟨(R u93 Z1496 93),(R (R Z6056 u24 24) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u40 Z2453 40),(R Z7191 u80 80),(R u40 Z2453 40),(R u40 Z2453 40)⟩,Z3528⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R Z984 u84 84),(R (R (R Z5140 u14 14) u78 78) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1822,Z6528,Z1822,Z1822⟩,⟨Z2744,(R Z7446 u80 80),Z2744,Z2744⟩⟩,⟨⟨Z283,Z4364,Z283,Z283⟩,⟨Z1278,Z5303,Z1278,Z1278⟩,⟨(R u40 Z2052 40),(R Z6788 u80 80),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u49 Z2895 49),Z7599,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z499,Z4821,Z499,Z499⟩,⟨Z1414,Z5698,Z1414,Z1414⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z6959 u24 24) u88 88),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3206,Z7736,Z3206,Z3206⟩⟩,⟨⟨Z607,(R (R Z5013 u100 100) u103 103),Z607,Z607⟩,⟨(R u93 Z1535 93),Z6212,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),Z7242,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4124 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1042,Z1042⟩,⟨Z1838,Z6578,Z1838,Z1838⟩,⟨Z2771,(R (R Z7485 u64 64) u80 80),Z2771,Z2771⟩⟩,⟨⟨Z315,Z4506,Z315,Z315⟩,⟨Z1333,Z5492,Z1333,Z1333⟩,⟨Z2159,(R (R Z6822 u24 24) u88 88),Z2159,Z2159⟩,⟨Z2978,(R (R Z7643 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z541,Z4887,Z541,Z541⟩,⟨(R u20 Z1430 20),(R Z5779 u100 100),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2321 109),(R (R Z7041 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3314 u127 127),Z7777,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z748,(R (R Z5062 u14 14) u78 78),Z748,Z748⟩,⟨(R u93 Z1591 93),(R Z6310 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7295 u24 24) u80 80) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4155 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1139,Z5226,Z1139,Z1139⟩,⟨Z1968,(R Z6706 u64 64),Z1968,Z1968⟩,⟨Z2787,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z353,Z4737,Z353,Z353⟩,⟨Z1360,(R Z5559 u103 103),Z1360,Z1360⟩,⟨Z2188,Z6843,Z2188,Z2188⟩,⟨(R u107 Z3045 107),(R (R Z7673 u24 24) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z565,Z4923,Z565,Z565⟩,⟨(R u29 Z1473 29),(R (R Z5984 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),(R (R Z7115 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3424,Z7830,Z3424,Z3424⟩⟩,⟨⟨Z795,(R (R Z5097 u14 14) u78 78),Z795,Z795⟩,⟨(R (R Z1658 u80 80) u88 88),Z6392,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R Z7382 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,(R (R Z5123 u14 14) u78 78),Z929,Z929⟩,⟨(R Z1760 u100 100),(R (R Z6477 u24 24) u88 88),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R (R Z7430 u24 24) u80 80) u88 88),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4222 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,(R (R Z5269 u100 100) u103 103),Z1193,Z1193⟩,⟨(R u40 Z2038 40),Z6772,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u40 Z2846 40),(R (R Z7574 u24 24) u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u65 Z441 65),Z4770,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z5645,Z1395,Z1395⟩,⟨(R u60 Z2254 60),(R Z6883 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7712,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z585,Z4980,Z585,Z585⟩,⟨Z1500,(R (R Z6124 u24 24) u88 88),Z1500,Z1500⟩,⟨(R Z2482 u104 104),(R (R Z7201 u64 64) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z991 20),(R (R Z5146 u14 14) u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1826,Z6542,Z1826,Z1826⟩,⟨Z2752,(R (R Z7452 u64 64) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z292,Z4404,Z292,Z292⟩,⟨(R u93 Z1292 93),Z5436,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2107 u43 43),Z6795,(R Z2107 u43 43),(R Z2107 u43 43)⟩,⟨(R u113 Z2933 113),Z7620,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4833,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u20 Z1418 20),(R Z5727 u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2302 45),(R (R Z6976 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7748,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R Z5021 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1556 29),(R Z6234 u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z7248,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4134 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),(R Z6598 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2775,Z7495,Z2775,Z2775⟩⟩,⟨⟨Z329,Z4538,Z329,Z329⟩,⟨Z1344,(R Z5524 u103 103),Z1344,Z1344⟩,⟨Z2171,(R (R Z6826 u24 24) u88 88),Z2171,Z2171⟩,⟨Z2990,(R (R Z7649 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4906 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1440,(R Z5792 u103 103),Z1440,Z1440⟩,⟨(R u109 Z2325 109),(R Z7073 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3325,Z7785,Z3325,Z3325⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5066 u14 14) u78 78),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6326 u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2551 113),Z7316,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1143 u88 88),Z5233,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1973 u104 104),(R (R Z6736 u24 24) u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2801 63),Z7522,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u40 Z360 40),Z4746,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1370,Z5567,Z1370,Z1370⟩,⟨(R u107 Z2221 107),Z6850,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u60 Z3056 60),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z569,(R Z4929 u103 103),Z569,Z569⟩,⟨(R u93 Z1484 93),Z5996,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2381 u78 78),Z7128,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3437,Z7840,Z3437,Z3437⟩⟩,⟨⟨(R Z803 u14 14),(R (R Z5103 u14 14) u78 78),(R Z803 u14 14),(R Z803 u14 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6416,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7397 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z933 u84 84),(R (R Z5129 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1765,(R (R Z6484 u24 24) u88 88),Z1765,Z1765⟩,⟨(R u49 Z2682 49),(R Z7434 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z257,Z4318,Z257,Z257⟩,⟨(R Z1197 u88 88),Z5278,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2042 40),(R Z6779 u80 80),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2868,Z7581,Z2868,Z2868⟩⟩,⟨⟨Z455,Z4779,Z455,Z455⟩,⟨Z1406,(R Z5667 u100 100),Z1406,Z1406⟩,⟨(R u60 Z2258 60),Z6922,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7720,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z593,Z4995,Z593,Z593⟩,⟨(R u29 Z1505 29),Z6156,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7214 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3980 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z998 20),(R (R (R Z5152 u14 14) u78 78) u100 100),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u40 Z1830 40),Z6552,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2758,(R (R Z7460 u64 64) u80 80),Z2758,Z2758⟩⟩,⟨⟨(R Z297 u78 78),Z4450,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1316,Z5459,Z1316,Z1316⟩,⟨(R u109 (R u107 Z2121 107) 109),(R (R Z6806 u24 24) u88 88),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,⟨Z2946,(R (R Z7633 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z510 u78 78),Z4850,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5754 u100 100),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2313 109),Z6995,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7754,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5034 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6246 u24 24) u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2517 113),(R Z7264 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4140 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1102,(R (R Z5185 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u40 Z1937 40),Z6636,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2779,(R (R Z7502 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z340,Z4596,Z340,Z340⟩,⟨Z1349,Z5537,Z1349,Z1349⟩,⟨Z2178,Z6830,Z2178,Z2178⟩,⟨(R Z2995 u124 124),(R (R Z7655 u24 24) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z550,(R (R Z4910 u14 14) u78 78),Z550,Z550⟩,⟨(R (R Z1461 u84 84) u124 124),Z5845,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2330 45),Z7091,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,(R Z7796 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z776,(R (R Z5088 u14 14) u78 78),Z776,Z776⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z6344 u80 80),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3691⟩⟩,⟨⟨⟨Z163,(R (R Z4169 u14 14) u78 78),Z163,Z163⟩,⟨(R Z1147 u88 88),Z5242,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z1983 40),Z6748,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2807 63),Z7536,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u40 Z368 40),(R (R Z4753 u14 14) u78 78),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1380,Z5593,Z1380,Z1380⟩,⟨(R u107 Z2225 107),Z6863,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u60 Z3066 60),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z573,Z4953,Z573,Z573⟩,⟨(R u93 Z1488 93),Z6008,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),Z7138,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3465,(R Z7847 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,(R (R Z6450 u24 24) u88 88),Z1712,Z1712⟩,⟨(R u113 Z2614 113),(R Z7405 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,(R (R Z5134 u14 14) u78 78),Z979,Z979⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z6492 u24 24) u64 64) u88 88),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2726 113),(R Z7439 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z271 u14 14),Z4336,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1254,(R Z5287 u103 103),Z1254,Z1254⟩,⟨(R u40 Z2047 40),(R Z6783 u80 80),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7588,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z479,Z4811,Z479,Z479⟩,⟨Z1410,Z5678,Z1410,Z1410⟩,⟨(R u107 Z2269 107),(R Z6939 u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3196,Z7730,Z3196,Z3196⟩⟩,⟨⟨Z600,(R Z5004 u103 103),Z600,Z600⟩,⟨(R u93 Z1528 93),Z6184,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),(R (R Z7227 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4052 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1005 20),(R (R Z5158 u14 14) u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1834,(R Z6566 u64 64),Z1834,Z1834⟩,⟨Z2764,(R (R Z7473 u64 64) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z308,Z4486,Z308,Z308⟩,⟨Z1327,Z5476,Z1327,Z1327⟩,⟨Z2150,Z6815,Z2150,Z2150⟩,⟨(R u60 Z2959 60),(R (R Z7638 u24 24) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z517,Z4872,Z517,Z517⟩,⟨(R u60 Z1426 60),(R (R Z5764 u100 100) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2317 109),Z7024,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3310,Z7760,Z3310,Z3310⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5058 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),(R Z6300 u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R Z7282 u64 64),Z2522,Z2522⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4147 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1119 u24 24),Z5215,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1956,Z6656,Z1956,Z1956⟩,⟨Z2783,(R (R Z7507 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R Z349 u103 103),(R Z4644 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1356,(R Z5549 u100 100),Z1356,Z1356⟩,⟨Z2184,(R Z6838 u64 64),Z2184,Z2184⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7668 u24 24) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4914 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5970 u80 80),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2335 45),(R (R Z7108 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3352,Z7821,Z3352,Z3352⟩⟩,⟨⟨Z785,(R (R (R Z5092 u14 14) u78 78) u100 100),Z785,Z785⟩,⟨(R Z1654 u88 88),(R (R Z6354 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2578 49),Z7356,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3708⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4174 u14 14) u78 78),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1169 u24 24),Z5251,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1996,Z6754,Z1996,Z1996⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7556 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4757 u14 14) u78 78),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1384,(R Z5610 u100 100),Z1384,Z1384⟩,⟨(R u107 Z2235 107),Z6869,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7691,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z577,Z4967,Z577,Z577⟩,⟨(R u93 Z1492 93),(R Z6026 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7173 u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5113 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,(R (R Z6458 u24 24) u88 88),Z1733,Z1733⟩,⟨Z2626,(R Z7412 u80 80),Z2626,Z2626⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,(R (R (R Z5119 u14 14) u78 78) u103 103),Z908,Z908⟩,⟨Z1756,(R (R Z6472 u24 24) u88 88),Z1756,Z1756⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R (R Z7427 u24 24) u80 80) u88 88),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4184 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1174,(R Z5260 u103 103),Z1174,Z1174⟩,⟨(R u40 Z2035 40),Z6768,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7571 u24 24) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4763 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1391,(R Z5627 u103 103),Z1391,Z1391⟩,⟨(R u107 Z2240 107),(R Z6877 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7701,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z582,Z4974,Z582,Z582⟩,⟨(R u93 Z1497 93),Z6080,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2458 u64 64),(R Z7195 u80 80),(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z985 u84 84),(R (R Z5141 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u40 Z1823 40),(R Z6532 u64 64),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2748,(R Z7447 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z285,Z4370,Z285,Z285⟩,⟨(R u93 Z1281 93),Z5308,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2053 40),(R (R Z6792 u64 64) u80 80),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u49 Z2907 49),Z7612,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z500,Z4822,Z500,Z500⟩,⟨(R u20 Z1415 20),Z5700,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2297 45),(R (R Z6971 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3207,Z7738,Z3207,Z3207⟩⟩,⟨⟨Z611,(R Z5014 u100 100),Z611,Z611⟩,⟨Z1553,Z6224,Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z7245,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4129 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1873 45),Z6580,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2772,(R (R Z7487 u64 64) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z317,(R Z4522 u103 103),Z317,Z317⟩,⟨Z1335,Z5512,Z1335,Z1335⟩,⟨Z2160,(R (R Z6823 u24 24) u88 88),Z2160,Z2160⟩,⟨Z2979,(R (R Z7645 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u107 Z542 107),Z4896,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5781 u100 100),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2322 109),(R Z7068 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7779,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z750,(R (R (R Z5063 u14 14) u78 78) u100 100),Z750,Z750⟩,⟨(R u93 Z1593 93),(R Z6312 u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R Z7296 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4156 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R Z5227 u103 103),Z1140,Z1140⟩,⟨Z1969,(R Z6708 u64 64),Z1969,Z1969⟩,⟨(R u63 Z2795 63),Z7515,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z355,Z4740,Z355,Z355⟩,⟨Z1362,(R Z5561 u103 103),Z1362,Z1362⟩,⟨(R u107 Z2217 107),Z6845,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7674 u24 24) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z566,Z4926,Z566,Z566⟩,⟨(R u29 Z1474 29),Z5990,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3427,(R Z7831 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z796,(R (R Z5098 u14 14) u78 78),Z796,Z796⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6400 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),Z7384,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z930 u84 84),(R (R Z5125 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1761 u100 100),(R (R Z6478 u24 24) u88 88),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z7431 u24 24) u80 80) u88 88),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4234,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1194,(R Z5273 u100 100),Z1194,Z1194⟩,⟨(R u40 Z2039 40),Z6773,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u40 Z2852 40),(R (R Z7575 u24 24) u88 88),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u65 Z446 65),Z4772,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,Z5658,Z1396,Z1396⟩,⟨Z2255,(R (R Z6889 u24 24) u88 88),Z2255,Z2255⟩,⟨Z3158,Z7715,Z3158,Z3158⟩⟩,⟨⟨Z588,Z4986,Z588,Z588⟩,⟨(R u29 Z1501 29),Z6134,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7203 u24 24) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z992 20),(R (R (R Z5148 u14 14) u78 78) u100 100),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1827,Z6544,Z1827,Z1827⟩,⟨Z2753,(R Z7454 u80 80),Z2753,Z2753⟩⟩,⟨⟨(R Z294 u78 78),Z4414,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1293 93),Z5438,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6800,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7622 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4836,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1419,Z5733,Z1419,Z1419⟩,⟨(R u45 Z2305 45),(R (R Z6978 u24 24) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7751,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z615,Z5027,Z615,Z615⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6236 u80 80),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2514 113),Z7251,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4136 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R Z6600 u64 64),Z1924,Z1924⟩,⟨Z2776,Z7496,Z2776,Z2776⟩⟩,⟨⟨Z331,Z4546,Z331,Z331⟩,⟨Z1345,Z5527,Z1345,Z1345⟩,⟨Z2174,(R (R Z6827 u24 24) u88 88),Z2174,Z2174⟩,⟨Z2991,(R (R (R Z7651 u24 24) u64 64) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z546,(R (R Z4907 u14 14) u78 78),Z546,Z546⟩,⟨Z1442,(R Z5794 u103 103),Z1442,Z1442⟩,⟨(R u109 Z2326 109),(R Z7076 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3327,(R Z7786 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5068 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1629 u64 64),(R Z6328 u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2552 113),(R Z7319 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩⟩,⟨⟨⟨Z159,(R (R Z4162 u14 14) u78 78),Z159,Z159⟩,⟨(R Z1144 u88 88),Z5235,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1974 u104 104),Z6742,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2802 63),Z7526,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u40 Z362 40),Z4747,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨Z1374,Z5568,Z1374,Z1374⟩,⟨(R u107 Z2222 107),Z6851,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u60 Z3060 60),(R (R Z7678 u24 24) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z570,Z4930,Z570,Z570⟩,⟨(R u93 Z1485 93),Z6002,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z7130,Z2382,Z2382⟩,⟨Z3460,(R Z7841 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5104 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6424,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7398 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,(R (R (R Z5130 u14 14) u78 78) u103 103),Z934,Z934⟩,⟨Z1788,(R (R Z6486 u24 24) u88 88),Z1788,Z1788⟩,⟨(R u113 Z2708 113),(R Z7435 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z263,Z4322,Z263,Z263⟩,⟨(R Z1198 u88 88),Z5280,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2043 40),(R Z6780 u80 80),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2871,Z7582,Z2871,Z2871⟩⟩,⟨⟨Z459,Z4782,Z459,Z459⟩,⟨Z1407,(R Z5670 u100 100),Z1407,Z1407⟩,⟨(R u60 Z2259 60),Z6923,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7721,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z594,Z4997,Z594,Z594⟩,⟨(R u29 Z1507 29),Z6170,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7216,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4004,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z999 20),(R (R (R Z5153 u14 14) u78 78) u100 100),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u40 Z1831 40),Z6556,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2760,(R Z7468 u80 80),Z2760,Z2760⟩⟩,⟨⟨(R Z298 u78 78),Z4454,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1321,(R Z5469 u100 100),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2122 107) 109),Z6807,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,⟨(R u60 Z2950 60),(R (R Z7634 u24 24) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z511 u78 78),Z4852,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1423 60),(R Z5756 u100 100),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2314 109),Z6998,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3304,Z7756,Z3304,Z3304⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5037,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1567 29),(R (R Z6248 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z7272,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4142 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,(R (R Z5188 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u40 Z1940 40),Z6644,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2780,(R (R Z7503 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z343,Z4608,Z343,Z343⟩,⟨Z1353,Z5538,Z1353,Z1353⟩,⟨Z2180,Z6832,Z2180,Z2180⟩,⟨(R Z2996 u124 124),(R (R Z7656 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4911 u14 14) u78 78) u100 100),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1462 u124 124),Z5848,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2331 45),Z7092,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,Z7818,Z3339,Z3339⟩⟩,⟨⟨Z782,(R (R Z5089 u14 14) u78 78),Z782,Z782⟩,⟨Z1639,(R (R Z6346 u64 64) u80 80),Z1639,Z1639⟩,⟨(R u113 Z2556 113),Z7347,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3692⟩⟩,⟨⟨⟨Z172,(R (R Z4170 u14 14) u78 78),Z172,Z172⟩,⟨Z1148,Z5245,Z1148,Z1148⟩,⟨(R u40 Z1984 40),(R Z6749 u80 80),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2810,Z7546,Z2810,Z2810⟩⟩,⟨⟨(R u40 Z371 40),(R (R Z4754 u14 14) u78 78),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1381,Z5601,Z1381,Z1381⟩,⟨(R u107 Z2229 107),Z6864,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u60 Z3067 60),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z574,Z4957,Z574,Z574⟩,⟨(R u93 Z1489 93),Z6016,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7139,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3467,(R Z7850 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5108 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,(R (R Z6452 u24 24) u88 88),Z1723,Z1723⟩,⟨(R u113 Z2615 113),(R Z7407 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R (R Z5136 u14 14) u78 78),Z980,Z980⟩,⟨(R u40 Z1819 40),Z6496,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2731,(R Z7441 u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z273 u14 14),Z4350,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u29 Z1255 29),(R Z5288 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2048 40),(R Z6784 u80 80),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7592,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z488,Z4814,Z488,Z488⟩,⟨Z1411,(R Z5680 u103 103),Z1411,Z1411⟩,⟨(R u107 Z2272 107),(R Z6941 u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3198,(R Z7732 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z601,Z5007,Z601,Z601⟩,⟨(R u93 Z1530 93),(R (R Z6186 u24 24) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R (R Z7232 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4066,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1009 20),(R (R Z5160 u14 14) u78 78),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u40 Z1835 40),(R Z6568 u64 64),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2768,(R Z7475 u80 80),Z2768,Z2768⟩⟩,⟨⟨Z309,Z4494,Z309,Z309⟩,⟨Z1328,(R Z5483 u103 103),Z1328,Z1328⟩,⟨Z2151,(R (R Z6818 u24 24) u88 88),Z2151,Z2151⟩,⟨(R u60 Z2961 60),(R (R Z7639 u24 24) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z518,Z4874,Z518,Z518⟩,⟨(R u20 Z1427 20),(R (R Z5766 u100 100) u103 103),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2318 109),(R Z7030 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7762 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z724,(R (R Z5059 u14 14) u78 78),Z724,Z724⟩,⟨(R u93 Z1581 93),(R (R (R Z6302 u24 24) u80 80) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R Z7286 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4148 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,Z5217,Z1127,Z1127⟩,⟨Z1957,Z6660,Z1957,Z1957⟩,⟨Z2784,(R (R Z7508 u24 24) u88 88),Z2784,Z2784⟩⟩,⟨⟨(R Z350 u103 103),Z4716,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1357,(R Z5551 u103 103),Z1357,Z1357⟩,⟨Z2185,Z6839,Z2185,Z2185⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7670 u24 24) u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4916 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1468 29),Z5974,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),(R (R Z7109 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3359,(R Z7822 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z786,(R (R Z5093 u14 14) u78 78),Z786,Z786⟩,⟨(R Z1655 u80 80),(R (R Z6356 u24 24) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2586 49),(R Z7361 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4175 u14 14) u78 78),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1170 u24 24),Z5253,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u40 Z2031 40),Z6755,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R Z2835 u127 127),(R Z7563 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z4758 u14 14) u78 78) u100 100),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1385,(R Z5612 u100 100),Z1385,Z1385⟩,⟨(R u107 Z2236 107),Z6870,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7693,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z578,Z4968,Z578,Z578⟩,⟨(R u93 Z1493 93),(R Z6028 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),Z7177,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3495⟩,⟨⟨Z883,(R (R Z5115 u14 14) u78 78),Z883,Z883⟩,⟨Z1735,(R (R Z6460 u24 24) u88 88),Z1735,Z1735⟩,⟨Z2628,(R Z7417 u80 80),Z2628,Z2628⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30393 ok30393)
