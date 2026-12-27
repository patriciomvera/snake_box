import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s34740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819749693805658147) (lf 57349) (lf 57349)) (node (lf 1044936279962452104) (lf 7379508373079091216430) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551661581) (lf 1130517868833275972) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040902830) (lf 7969876227838769135638) (lf 16040902830) (lf 16040902830))) (node (node (lf 11342520453) (lf 918844288233209928) (lf 11342520453) (lf 11342520453)) (node (lf 31339638464533) (lf 9298077846437966217268) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154915709076) (lf 747672307484590088) (lf 134154915709076) (lf 134154915709076)) (node (lf 1711436585662906428) (lf 140753058463776) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1220629) (lf 864777995108745246) (lf 1220629) (lf 1220629)) (node (lf 105565532881064) (lf 1135017065582280776) (lf 105565532881064) (lf 105565532881064)) (node (lf 12986944728738600517712) (lf 882782497342226444) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211569) (lf 9076861025044543668262) (lf 3211569) (lf 3211569))) (node (node (lf 86441664369572064459407374) (lf 112161461239884) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 1130485979774369812) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 8560226076996030562318) (lf 16040927463) (lf 16040927463)) (node (lf 3244397) (lf 9076770976141740277840) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1597579) (lf 1135014320024813612) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 864786791201767470) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062963875027697804) (lf 1130533263338471512) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16443662515) (lf 9076861016248450646038) (lf 16443662515) (lf 16443662515))) (node (node (lf 1207006484530044938) (lf 123158389456992) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 9002857885867424759972) (lf 7527172402059630149686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1153011673687425032) (lf 1777753) (lf 1777753)) (node (lf 141304157438144) (lf 9076626836764408348708) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 100615985488019) (lf 1008893184392675358) (lf 100615985488019) (lf 100615985488019)) (node (lf 1126004373065187498) (lf 117655261069390) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 13060808272824844976162) (lf 1153022669072302092) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3506497) (lf 8781587028970692018232) (lf 3506497) (lf 3506497))) (node (node (lf 1368227) (lf 8264925065921484406828) (lf 1368227) (lf 1368227)) (node (lf 1468220762757857286) (lf 1130511268676403222) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 1049465172316979368) (lf 7969669061156398088212) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3187075) (lf 8707908156658962727000) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 819754099167117364) (lf 10000343173) (lf 10000343173)) (node (lf 61026049777679) (lf 963865983540903982) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 1130537662861443182) (lf 53331750395977) (lf 53331750395977)) (node (lf 974903) (lf 882806686598234144) (lf 974903) (lf 974903))) (node (node (lf 43432789794827) (lf 7527046288075924013086) (lf 43432789794827) (lf 43432789794827)) (node (lf 101717107859607) (lf 9298122883533751631926) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 9002893888271801679880) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 1153040262869221412) (lf 3211529) (lf 3211529))) (node (node (lf 2214780937) (lf 1135001675372658732) (lf 2214780937) (lf 2214780937)) (node (lf 16980091053) (lf 1130522262853320712) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 8707908114877520871436) (lf 1876069) (lf 1876069)) (node (lf 3359055) (lf 1153052358839484472) (lf 3359055) (lf 3359055))) (node (node (lf 8412526040113757855906) (lf 8264961094718503436332) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 138005219033120) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722712141) (lf 8707745989688981749780) (lf 62129722712141) (lf 62129722712141)) (node (lf 92369916772382) (lf 1153056760107286632) (lf 92369916772382) (lf 92369916772382)))) (node (node (node (lf 122887) (lf 1008906383028650038) (lf 122887) (lf 122887)) (node (lf 167130062766124) (lf 7379562419573154644020) (lf 167130062766124) (lf 167130062766124)) (node (lf 1728659) (lf 6789068426640514777096) (lf 1728659) (lf 1728659)) (node (lf 7986815033) (lf 972891874627551264) (lf 7986815033) (lf 7986815033))) (node (node (lf 14026924169) (lf 6715425577628246376478) (lf 14026924169) (lf 14026924169)) (node (lf 3825655861) (lf 1008911876090347584) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 8707908112678497615880) (lf 6510338135) (lf 6510338135)) (node (lf 3440927) (lf 8781532975879558823974) (lf 3440927) (lf 3440927))) (node (node (lf 10330573028833030750228) (lf 1135007172930797622) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 12819292335) (lf 1130533258238197772) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 1153011674090078222) (lf 15906676933) (lf 15906676933)) (node (lf 3440993) (lf 8707908145663846449220) (lf 3440993) (lf 3440993))) (node (node (lf 8486322021408760414342) (lf 918828887218683948) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035209) (lf 1130531060959739942) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413527748780) (lf 972859988789952534) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 94569275613228)))) (node (node (node (node (lf 9518673074317735018500) (lf 900814494413422636) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 11611234443) (lf 810743597954924590) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 1130534361507938372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211053) (lf 7969930271034297679894) (lf 7584211053) (lf 7584211053))) (node (node (lf 1138699) (lf 109964249923656) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337364) (lf 963869283820683316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7986667603) (lf 972852292208558088) (lf 7986667603) (lf 7986667603)) (node (lf 1153060609606975724) (lf 140753326932000) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1220755) (lf 9298023791147809767454) (lf 1220755) (lf 1220755)) (node (lf 417835) (lf 1008916275210747976) (lf 417835) (lf 417835)) (node (lf 12986944727638820388896) (lf 1071933684510359564) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391797) (lf 1153055656166457382) (lf 3391797) (lf 3391797))) (node (node (lf 122058542669974) (lf 11275206734) (lf 122058542669974) (lf 122058542669974)) (node (lf 1459221259950293061) (lf 1130511268542185492) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 16040911015) (lf 8707836058382994440206) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 9003056057440805912656) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 864786790262095907) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 9298023799943902789678) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465167) (lf 1130538760896692312) (lf 5436465167) (lf 5436465167)) (node (lf 7852564533) (lf 936838887815544864) (lf 7852564533) (lf 7852564533))) (node (node (lf 13758472331) (lf 783718704742776862) (lf 13758472331) (lf 13758472331)) (node (lf 31339772698647) (lf 900819988549009462) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401673) (lf 7231952413996934955016) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 8560172045895129923620) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532423) (lf 963857189192777758) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389140541) (lf 1008923971792142422) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 8707745985290935238668) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 8707836081472738623544) (lf 3195205) (lf 3195205))) (node (node (lf 29140078338053) (lf 7379508371979579588652) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 1130534358420930582) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 972858889278324756) (lf 7449976939) (lf 7449976939)) (node (lf 3416479) (lf 9003074076237361938520) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 98966985883700) (lf 11074117765) (lf 11074117765)) (node (lf 131404458746023) (lf 963865985285799982) (lf 131404458746023) (lf 131404458746023)) (node (lf 101553901350691461298487368) (lf 140754334629998) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7986667575) (lf 1062950674377408544) (lf 7986667575) (lf 7986667575))) (node (node (lf 9961593105863866925062) (lf 774706004842872862) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135801968418983) (lf 7527172407557188288576) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765570287955020955674) (lf 8560226073697495678984) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3178765) (lf 1153051257985663012) (lf 3178765) (lf 3178765))) (node (node (lf 5972877321) (lf 95668786544686) (lf 5972877321) (lf 5972877321)) (node (lf 4362592303) (lf 1130537656016338952) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 6124994650483552600078) (lf 7047258149) (lf 7047258149)) (node (lf 3211601) (lf 8560226106682844512324) (lf 3211601) (lf 3211601))) (node (node (lf 1368103) (lf 7527136367765052981292) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 936838887815544859) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 8781587009179482718228) (lf 68727060930605) (lf 68727060930605)) (node (lf 810737553727979550) (lf 1153055660864077932) (lf 810737553727979550) (lf 810737553727979550)))) (node (node (node (lf 9597689991) (lf 1135007172595253302) (lf 9597689991) (lf 9597689991)) (node (lf 167133284139052) (lf 8265006135112823734324) (lf 167133284139052) (lf 167133284139052)) (node (lf 14564352149) (lf 8559955857719852957704) (lf 14564352149) (lf 14564352149)) (node (lf 7852466233) (lf 1107999865461932064) (lf 7852466233) (lf 7852466233))) (node (node (lf 114358739894408) (lf 810734799580200990) (lf 114358739894408) (lf 114358739894408)) (node (lf 4362543157) (lf 963875880890449984) (lf 4362543157) (lf 4362543157)) (node (lf 6376054863) (lf 8781713103371979554824) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 8560226090190170095654) (lf 3195173) (lf 3195173))) (node (node (lf 12684796045) (lf 1008911880922333248) (lf 12684796045) (lf 12684796045)) (node (lf 4362543137) (lf 140754333827084) (lf 4362543137) (lf 4362543137)) (node (lf 15369543845) (lf 1153012773601722382) (lf 15369543845) (lf 15369543845)) (node (lf 3162467) (lf 1153049061109858372) (lf 3162467) (lf 3162467))) (node (node (lf 128104447402149) (lf 9298077842039919706156) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044949476249731208) (lf 1130538757541249062) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129856700463) (lf 140747554947094) (lf 62129856700463) (lf 62129856700463)) (lf 107215269986368)))) (node (node (node (node (lf 1335429) (lf 94568939372588) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 7527091332868290822190) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 1130522267685158992) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722695761) (lf 9076734915458884042774) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476770955) (lf 1008918477656555596) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 1135006070466281524) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 1107960283042938888) (lf 122610110881943) (lf 122610110881943)) (node (lf 210014640652382) (lf 140753863868448) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1482901) (lf 900806794409476126) (lf 1482901) (lf 1482901)) (node (lf 1548459) (lf 1008918473160114252) (lf 1548459) (lf 1548459)) (node (lf 141302345441489) (lf 7231862344203410636812) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424567) (lf 8560172056890246201400) (lf 3424567) (lf 3424567))) (node (node (lf 6509830175) (lf 123156577517664) (lf 6509830175) (lf 6509830175)) (node (lf 1459221259950268420) (lf 1130533258775068692) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 7584161895) (lf 9076842997451894620174) (lf 7584161895) (lf 7584161895)) (node (lf 3441009) (lf 9003074071839315427408) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630585349) (lf 95668451000366) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 8265042160611307880494) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 1130537662458789992) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664461493) (lf 1107975676205760544) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13758472325) (lf 918826693564137502) (lf 13758472325) (lf 13758472325)) (node (lf 93694038668630720082395158) (lf 8265060179407863906358) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729161) (lf 8781478916191355863048) (lf 729161) (lf 729161)) (node (lf 3293443) (lf 8560226089090658467876) (lf 3293443) (lf 3293443))) (node (node (lf 963857191810515078) (lf 783720904437121068) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559221) (lf 1130481580922486792) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 7969930265536739541004) (lf 1892547) (lf 1892547)) (node (lf 3162439) (lf 8707908139066776682552) (lf 3162439) (lf 3162439))) (node (node (lf 10773348927599370608674) (lf 8264952087519248678956) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4899512329) (lf 137999715434528) (lf 4899512329) (lf 4899512329)) (node (lf 16040960235) (lf 7674584206371291693076) (lf 16040960235) (lf 16040960235)) (node (lf 3539325) (lf 1153052360986968152) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221798021) (lf 1008913530995081268) (lf 13221798021) (lf 13221798021)) (node (lf 1071952929991475342) (lf 1135002771931398190) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027432137) (lf 7231754255613330292744) (lf 14027432137) (lf 14027432137)) (node (lf 135805928128694) (lf 936856480001851424) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10671480967) (lf 7084333437505344225310) (lf 10671480967) (lf 10671480967)) (node (lf 9076653869361651925158) (lf 900825486107148352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 9076734907762302648328) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 7231952430489609371686) (lf 3162383) (lf 3162383))) (node (node (lf 5972959253) (lf 819754099502661684) (lf 5972959253) (lf 5972959253)) (node (lf 4228309023) (lf 137998104789004) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 972855590743441422) (lf 7852564549) (lf 7852564549)) (node (lf 3359063) (lf 9076734940747651481668) (lf 3359063) (lf 3359063))) (node (node (lf 88859811120685952352403462) (lf 864785693971841068) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013061) (lf 1130533259848810532) (lf 119311039013061) (lf 119311039013061)) (node (lf 110016382146554406048989228) (lf 8781623037976501747732) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 900827138461597726) (lf 1153056760912593012) (lf 900827138461597726) (lf 900827138461597726)))) (node (node (node (lf 11208351879) (lf 918841539252813888) (lf 11208351879) (lf 11208351879)) (node (lf 7717953587) (lf 900818886755680308) (lf 7717953587) (lf 7717953587)) (node (lf 16443449541) (lf 6124994647185017716744) (lf 16443449541) (lf 16443449541)) (node (lf 1693418338057388088) (lf 1071975465952673824) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1204243) (lf 7379517371482252951582) (lf 1204243) (lf 1204243)) (node (lf 106115288719541) (lf 1135012667536048192) (lf 106115288719541) (lf 106115288719541)) (node (lf 6375989279) (lf 1153052355618258952) (lf 6375989279) (lf 6375989279)) (node (lf 3326245) (lf 1153035864956862502) (lf 3326245) (lf 3326245))) (node (node (lf 1540236) (lf 109962437705800) (lf 1540236) (lf 1540236)) (node (lf 106115624304824) (lf 1130494775464869902) (lf 106115624304824) (lf 106115624304824)) (node (lf 860263) (lf 7674728318260832927758) (lf 860263) (lf 860263)) (node (lf 3342691) (lf 1153051260133146692) (lf 3342691) (lf 3342691))) (node (node (lf 101716168319113) (lf 1135001672419491884) (lf 101716168319113) (lf 101716168319113)) (node (lf 5167996939) (lf 1130522266074546232) (lf 5167996939) (lf 5167996939)) (node (lf 7449927759) (lf 8781397859094644441110) (lf 7449927759) (lf 7449927759)) (lf 112163273637964)))) (node (node (node (node (lf 1335431) (lf 1008913530458210348) (lf 1335431) (lf 1335431)) (node (lf 3020201997) (lf 819750797209681966) (lf 3020201997) (lf 3020201997)) (node (lf 130306155323533) (lf 1130537660848177232) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510992464) (lf 9076770944255903072278) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155085) (lf 1135019267223158860) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 7896071254737473241142) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 7674584199774221926408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720439936224313406) (lf 1153012775078117412) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 3691241495) (lf 8265060166213724373022) (lf 3691241495) (lf 3691241495)) (node (lf 2056383) (lf 9298122895628379537484) (lf 2056383) (lf 2056383)) (node (lf 140752589619408) (lf 1153011673955860492) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522875) (lf 1153029269094957112) (lf 3522875) (lf 3522875))) (node (node (lf 319523) (lf 7379481350381815316524) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 140754333892628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474212521) (lf 9076870019049658892302) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375481) (lf 1153052360450097232) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483200005) (lf 95668451278894) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 7896125293534955274286) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 1130537662727225452) (lf 62127843434573) (lf 62127843434573)) (node (lf 974963) (lf 936839987327189024) (lf 974963) (lf 974963))) (node (node (lf 11610988677) (lf 6420241643651337650206) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730989123407757334) (lf 1008906378532208694) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272265) (lf 7969876220142187741192) (lf 15101272265) (lf 15101272265)) (node (lf 3449251) (lf 9076734923155465437220) (lf 3449251) (lf 3449251))) (node (node (lf 2214780949) (lf 94569274916908) (lf 2214780949) (lf 2214780949)) (node (lf 12685058221) (lf 1130494775062216712) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 8560262104693537964044) (lf 1925283) (lf 1925283)) (node (lf 3342663) (lf 8781713129760258621496) (lf 3342663) (lf 3342663))) (node (node (lf 99517413531813) (lf 7379517379178834346028) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159881) (lf 138003205521440) (lf 7047159881) (lf 7047159881)) (node (lf 16040943787) (lf 7969822183543728963604) (lf 16040943787) (lf 16040943787)) (node (lf 3441023) (lf 9076861061328427384936) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2617319431) (lf 100066497511478) (lf 2617319431) (lf 2617319431)) (node (lf 4362461229) (lf 819754093462863924) (lf 4362461229) (lf 4362461229)) (node (lf 1728595) (lf 7969633025762309292040) (lf 1728595) (lf 1728595)) (node (lf 7986913385) (lf 1071964470836232224) (lf 7986913385) (lf 7986913385))) (node (node (lf 96217938911367) (lf 7895990176750040891422) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653868811560468630) (lf 8265060184905422045248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321741) (lf 8781623031379431981064) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 7674728331454972461094) (lf 3424537) (lf 3424537))) (node (node (lf 3825475593) (lf 900819992307105846) (lf 3825475593) (lf 3825475593)) (node (lf 516127) (lf 1130511268005314572) (lf 516127) (lf 516127)) (node (lf 16443580645) (lf 1098956382188863502) (lf 16443580645) (lf 16443580645)) (node (lf 3391835) (lf 8781623064364780814404) (lf 3391835) (lf 3391835))) (node (node (lf 127005875364007) (lf 7896107278036934131756) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 1130504672680280102) (lf 119310502109321) (lf 119310502109321)) (node (lf 1135037413930598572) (lf 9076861015148939018260) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 963877533244899358))) (node (node (node (lf 4899020805) (lf 1008913531800387648) (lf 4899020805) (lf 4899020805)) (node (lf 16308953267) (lf 918833285265195060) (lf 16308953267) (lf 16308953267)) (node (lf 134154915823812) (lf 7969669054559328321544) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056427) (lf 1062977062656868384) (lf 2056427) (lf 2056427))) (node (node (lf 14161191059) (lf 819742001116659742) (lf 14161191059) (lf 14161191059)) (node (lf 864792845495992488) (lf 9298077857433082495048) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14967038111) (lf 9002650696090946486284) (lf 14967038111) (lf 14967038111)) (node (lf 3309863) (lf 9076770953051996094502) (lf 3309863) (lf 3309863))) (node (node (lf 86440483642843358226989070) (lf 1135017068535447624) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 140750441922744) (lf 1130531059349127182) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927719) (lf 8781532962685419290638) (lf 7449927719) (lf 7449927719)) (node (lf 3309929) (lf 8560262142076933308496) (lf 3309929) (lf 3309929))) (node (node (lf 828755251310133384) (lf 1008900882047959084) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679437) (lf 1130537659237564472) (lf 1679437) (lf 1679437)) (node (lf 16040935654) (lf 8707691947592964833302) (lf 16040935654) (lf 16040935654)) (lf 13087604848))))) (node (node (node (node (node (lf 90117) (lf 819749701120606252) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 7527082325669036064814) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 1130522266879852612) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877742) (lf 8560172038198548529174) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13490004101) (lf 109962102161480) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864357) (lf 963869282075787316) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 828737101985218568) (lf 1761367) (lf 1761367)) (node (lf 1711436585126035516) (lf 1071986461069115424) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 3556941829) (lf 7896071241543333707806) (lf 3556941829) (lf 3556941829)) (node (lf 516157) (lf 8265105225299742343240) (lf 516157) (lf 516157)) (node (lf 12986944728738600517664) (lf 936825693675978764) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244337) (lf 1153051258119880742) (lf 3244337) (lf 3244337))) (node (node (lf 122606218043535) (lf 1135019267558703180) (lf 122606218043535) (lf 122606218043535)) (node (lf 1613893) (lf 1130493676355878932) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 8707800029585975410702) (lf 16577798375) (lf 16577798375)) (node (lf 3309933) (lf 1153040265822011472) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1335443) (lf 810743601377476654) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 7896071250339426730030) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 1130534362850115672) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224480056519836713138) (lf 1153051257046138902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1207006484530044932) (lf 1135030264486920288) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 9002857885867424759956) (lf 900819986267308086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 7231871349203642138632) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304157438144) (lf 1153022670682914852) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 118208171532435) (lf 86868935426078) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 123152819290190) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 7674728317161321299980) (lf 1892581) (lf 1892581)) (node (lf 3522881) (lf 9076734934150581715000) (lf 3522881) (lf 3522881))) (node (node (lf 1400995) (lf 783720900679024684) (lf 1400995) (lf 1400995)) (node (lf 1468229558850879494) (lf 1130517865746268182) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 128108541313192) (lf 8707538824106122330132) (lf 128108541313192) (lf 128108541313192)) (node (lf 3219847) (lf 8781695132953935151192) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 878307492533633076) (lf 11074084997) (lf 11074084997)) (node (lf 96218744414351) (lf 1008901980485697582) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418185) (lf 1108016358136594459) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 936849882931986464) (lf 7986667575) (lf 7986667575))) (node (node (lf 43432789794823) (lf 774706002561171486) (lf 43432789794823) (lf 43432789794823)) (node (lf 135802102669479) (lf 1008906379606097974) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 9076680864566774104072) (lf 761883) (lf 761883)) (node (lf 3293449) (lf 8707908128071660404772) (lf 3293449) (lf 3293449))) (node (node (lf 3825475607) (lf 819750800967778350) (lf 3825475607) (lf 3825475607)) (node (lf 2072765) (lf 1130531058946473992) (lf 2072765) (lf 2072765)) (node (lf 7315726437) (lf 1153049057351761932) (lf 7315726437) (lf 7315726437)) (node (lf 3408207) (lf 1153055657374416952) (lf 3408207) (lf 3408207))) (node (node (lf 8412490009117514285188) (lf 819749697698054188) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 17181925408) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 1153029266679037972) (lf 68726792478797) (lf 68726792478797)) (node (lf 774708756708950046) (lf 9076870070726705397868) (lf 774708756708950046) (lf 774708756708950046)))) (node (node (node (lf 2617434119) (lf 1008913531129298998) (lf 2617434119) (lf 2617434119)) (node (lf 1369155863667130412) (lf 7527136372163099492404) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 14430134419) (lf 7231790284410349322248) (lf 14430134419) (lf 14430134419)) (node (lf 7986683961) (lf 1044949469739221024) (lf 7986683961) (lf 7986683961))) (node (node (lf 14026907785) (lf 7084360459103108497438) (lf 14026907785) (lf 14026907785)) (node (lf 4362543159) (lf 105560633098304) (lf 4362543159) (lf 4362543159)) (node (lf 6510338127) (lf 8781695088973470040072) (lf 6510338127) (lf 6510338127)) (node (lf 3473695) (lf 9002893904764476096550) (lf 3473695) (lf 3473695))) (node (node (lf 10330573028833030750216) (lf 900825489865244736) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 12819292319) (lf 1130534357749841932) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 7231871352502177021966) (lf 15906676901) (lf 15906676901)) (node (lf 3490145) (lf 8781695121958818873412) (lf 3490145) (lf 3490145))) (node (node (lf 8486322024707295297670) (lf 7896125292435443646508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906121) (lf 1130533259983028262) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 1062931982679539734) (lf 1957999) (lf 1957999)) (lf 95668787241006)))) (node (node (node (node (lf 1106053) (lf 900827139401121836) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 9297969756748374245422) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114897932) (lf 1130537660042870852) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856913489) (lf 8560226081394077073430) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1006739467) (lf 1135017070347386952) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593222676) (lf 9298122882434240004148) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7986667543) (lf 1044909887320227848) (lf 7986667543) (lf 7986667543)) (node (lf 1153060609606975676) (lf 1108016358136594464) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12147925139) (lf 7527172388865490616350) (lf 12147925139) (lf 12147925139)) (node (lf 11584834534455200006170) (lf 9298167929425630068808) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123710025179345) (lf 1107962482066194444) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424565) (lf 1153056755678101542) (lf 3424565) (lf 3424565))) (node (node (lf 122058542669966) (lf 1008923975550238806) (lf 122058542669966) (lf 122058542669966)) (node (lf 1459208065542299652) (lf 1130517865612050452) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16577781927) (lf 8781623034677966864398) (lf 16577781927) (lf 16577781927)) (node (lf 3309935) (lf 9076843033735778336848) (lf 3309935) (lf 3309935)))) (node (node (node (lf 872488965) (lf 864786796906020910) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 7527172397661583638574) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 140754334449752) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980549875) (lf 972867685371379744) (lf 16980549875) (lf 16980549875))) (node (node (lf 13758472331) (lf 810740302507048990) (lf 13758472331) (lf 13758472331)) (node (lf 65424767508519) (lf 9298059833138968330294) (lf 65424767508519) (lf 65424767508519)) (node (lf 729175) (lf 7674674271766769500168) (lf 729175) (lf 729175)) (node (lf 3187075) (lf 8707745998485074772004) (lf 3187075) (lf 3187075))) (node (node (lf 118209782210711) (lf 1008893185466564638) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 1135024762163953750) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 9002893890470824935436) (lf 1876131) (lf 1876131)) (node (lf 3227973) (lf 8781623057767711047736) (lf 3227973) (lf 3227973))) (node (node (lf 55528894341157) (lf 7527082324569524437036) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 1130537656955863062) (lf 5436416069) (lf 5436416069)) (node (lf 7315742795) (lf 1044916484389994516) (lf 7315742795) (lf 7315742795)) (node (lf 3441021) (lf 9076861052532334362712) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221601413) (lf 963869287243235380) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 9298122879135705120814) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716465226540220488) (lf 1130538762775740532) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 135805189939383) (lf 1071957873766367264) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9961593105864873598982) (lf 9297933719155262193694) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 135802505322663) (lf 900825483825446976) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827027) (lf 8707800026287440527368) (lf 1827027) (lf 1827027)) (node (lf 3195149) (lf 1153052357497307172) (lf 3195149) (lf 3195149))) (node (node (lf 5973155863) (lf 963865989043896366) (lf 5973155863) (lf 5973155863)) (node (lf 4362592287) (lf 1130538755527983112) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 8781325797102559870990) (lf 7852630117) (lf 7852630117)) (node (lf 3244369) (lf 8707800059272789360708) (lf 3244369) (lf 3244369))) (node (node (lf 10846928735012479320070) (lf 864785691690139692) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333810761) (lf 1130517866685792292) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129722466349) (lf 9076734914359372414996) (lf 62129722466349) (lf 62129722466349)) (node (lf 819744752982736926) (lf 1153056760375722092) (lf 819744752982736926) (lf 819744752982736926)))) (node (node (node (lf 10134560903) (lf 900825483422728227) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 864790092018352180) (lf 1466419) (lf 1466419)) (node (lf 16443400389) (lf 8707529810309797806088) (lf 16443400389) (lf 16443400389)) (node (lf 7047159865) (lf 140751447654432) (lf 7047159865) (lf 7047159865))) (node (node (lf 13959807116) (lf 8264952079822667284510) (lf 13959807116) (lf 13959807116)) (node (lf 4362543157) (lf 9298122889031309770816) (lf 4362543157) (lf 4362543157)) (node (lf 778327) (lf 9003074032256896827400) (lf 778327) (lf 778327)) (node (lf 3227941) (lf 8707800042780114944038) (lf 3227941) (lf 3227941))) (node (node (lf 12617678988) (lf 105564391473216) (lf 12617678988) (lf 12617678988)) (node (lf 11806208975238779568160) (lf 1130485979371716622) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 7231952417295469838350) (lf 1892455) (lf 1892455)) (node (lf 3195235) (lf 8781713136357328388164) (lf 3195235) (lf 3195235))) (node (node (lf 101716168335497) (lf 963864884029276204) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044953874296242312) (lf 140754334040102) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449960527) (lf 7674584207470803320854) (lf 7449960527) (lf 7449960527)) (lf 109962438402120)))) (node (node (node (node (lf 1597573) (lf 107213927071788) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 819750794927980590) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 1130531063778312272) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194665) (lf 8560262110191096102934) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624254603) (lf 1008918479804039244) (lf 13624254603) (lf 13624254603)) (node (lf 134702859493557) (lf 7379562420672666271798) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415255) (lf 140746615422984) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640652350) (lf 140753998102560) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1237015) (lf 9298059819944828796958) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 112157702864972) (lf 2056381) (lf 2056381)) (node (lf 123709958062288) (lf 7674584201973245181964) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359035) (lf 8707746009480191049784) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293663) (lf 1135030262674980960) (lf 53330676293663) (lf 53330676293663)) (node (lf 13758963909) (lf 1130534358286712852) (lf 13758963909) (lf 13758963909)) (node (lf 7584161865) (lf 1153049057485979662) (lf 7584161865) (lf 7584161865)) (node (lf 3457393) (lf 9076861048134287851600) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1409392645) (lf 107214061289518) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763674252) (lf 900815590502498350) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712209) (lf 1130538761970434152) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 140748494503968) (lf 16980549813) (lf 16980549813))) (node (node (lf 1417357) (lf 963862689837924382) (lf 1417357) (lf 1417357)) (node (lf 93696104730989123407855654) (lf 918834387058524214) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272279) (lf 9076626821371245559816) (lf 15101272279) (lf 15101272279)) (node (lf 3326211) (lf 8707800041680603316260) (lf 3326211) (lf 3326211))) (node (node (lf 963870386419851410) (lf 864785697729937452) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559213) (lf 1130485978969063432) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 8560226075896518934540) (lf 1892515) (lf 1892515)) (node (lf 3211591) (lf 8781695115361749106744) (lf 3211591) (lf 3211591))) (node (node (lf 10773348923200854310916) (lf 810742498443296812) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973352521) (lf 137999849668640) (lf 5973352521) (lf 5973352521)) (node (lf 15906726091) (lf 7674593213570546450452) (lf 15906726091) (lf 15906726091)) (node (lf 3359103) (lf 1153056759033544792) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1105927) (lf 98966986162228) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260750) (lf 7084369478396991160372) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206733) (lf 7674476113383164837896) (lf 15101206733) (lf 15101206733)) (node (lf 1112522164304265398) (lf 972885277557686304) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11745222791) (lf 7379481342685233922078) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 9298059838636526469184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 1153035862943596552) (lf 2056403) (lf 2056403)) (node (lf 3211535) (lf 7674674288259443916838) (lf 3211535) (lf 3211535))) (node (node (lf 3825377289) (lf 864790095776448564) (lf 3825377289) (lf 3825377289)) (node (lf 516151) (lf 1130493675819008012) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 1044913185855111182) (lf 7852564517) (lf 7852564517)) (node (lf 3424599) (lf 1153035866970128452) (lf 3424599) (lf 3424599))) (node (node (lf 100617059377319) (lf 9298023798844391161900) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035269) (lf 1130534359360454692) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639757) (lf 8707908119275567382548) (lf 139104127639757) (lf 139104127639757)) (lf 918823944785068062))) (node (node (node (lf 11208417415) (lf 107215269249088) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 8265042163909842763828) (lf 12282405043) (lf 12282405043)) (node (lf 14564237461) (lf 6789077433839769534472) (lf 14564237461) (lf 14564237461)) (node (lf 1693417238545760312) (lf 1098997064119549984) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1543675923) (lf 7527091324072197799966) (lf 1543675923) (lf 1543675923)) (node (lf 101717107974313) (lf 918844280381472840) (lf 101717107974313) (lf 101717107974313)) (node (lf 778271) (lf 1153055654153191432) (lf 778271) (lf 778271)) (node (lf 3162407) (lf 8707836071577133973542) (lf 3162407) (lf 3162407))) (node (node (lf 12617678988) (lf 963880282695057480) (lf 12617678988) (lf 12617678988)) (node (lf 1153027620231151800) (lf 1130511268139532302) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 7969876223440722624526) (lf 7047274535) (lf 7047274535)) (node (lf 3178857) (lf 1153052359644790852) (lf 3178857) (lf 3178857))) (node (node (lf 128105521160357) (lf 8265105209906579554348) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 1130531062167699512) (lf 15772262603) (lf 15772262603)) (node (lf 7449927727) (lf 9076545764274534137878) (lf 7449927727) (lf 7449927727)) (lf 123156577386531)))) (node (node (node (node (lf 1597575) (lf 94568939651116) (lf 1597575) (lf 1597575)) (node (lf 7315234853) (lf 9297978763947629002798) (lf 7315234853) (lf 7315234853)) (node (lf 130305886822541) (lf 1130538760359821392) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 8707908120375079010326) (lf 1990771) (lf 1990771))) (node (node (lf 1206988890263601156) (lf 1135019269370642508) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 103915996881045) (lf 8265006136212335362102) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270019068054) (lf 7969732104954111623176) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141304224555201) (lf 7231952429390097743908) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5838725143) (lf 918821192918990878) (lf 5838725143) (lf 5838725143)) (node (lf 1466539) (lf 1008918474234003532) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 9002758782482003574796) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 7969930289725995352120) (lf 3350935) (lf 3350935))) (node (node (lf 352291) (lf 7527055302971760164908) (lf 352291) (lf 352291)) (node (lf 5839118409) (lf 1130493676490096662) (lf 5839118409) (lf 5839118409)) (node (lf 128108541542600) (lf 1153052356020912142) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408249) (lf 9076897076931306881104) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630683653) (lf 107214061568046) (lf 4630683653) (lf 4630683653)) (node (lf 3154436111) (lf 8265060175009817395246) (lf 3154436111) (lf 3154436111)) (node (lf 53331750412361) (lf 1108015258624950299) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986896951) (lf 972868784883023904) (lf 7986896951) (lf 7986896951))) (node (node (lf 13758734477) (lf 6641602572536254922782) (lf 13758734477) (lf 13758734477)) (node (lf 101717107957927) (lf 100063074959414) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866687688) (lf 8560172030501967134728) (lf 123159866687688) (lf 123159866687688)) (node (lf 3482023) (lf 1153035864822644772) (lf 3482023) (lf 3482023))) (node (node (lf 1543675913) (lf 963864889532268588) (lf 1543675913) (lf 1543675913)) (node (lf 1548469) (lf 1130504670667014152) (lf 1548469) (lf 1548469)) (node (lf 1990851) (lf 8707836057283482812428) (lf 1990851) (lf 1990851)) (node (lf 3375437) (lf 9003074058645175894072) (lf 3375437) (lf 3375437))) (node (node (lf 95119098552453) (lf 7527091331768779194412) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973286921) (lf 138004279394336) (lf 5973286921) (lf 5973286921)) (node (lf 15772246187) (lf 8707691946493453205524) (lf 15772246187) (lf 15772246187)) (node (lf 3473791) (lf 1153051262549065832) (lf 3473791) (lf 3473791)))) (node (node (node (lf 73735) (lf 963870381587218467) (lf 73735) (lf 73735)) (node (lf 7583686701) (lf 8264961099116549947444) (lf 7583686701) (lf 7583686701)) (node (lf 1522279351986053138) (lf 1152999579059339272) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 7986913369) (lf 1098986069003108384) (lf 7986913369) (lf 7986913369))) (node (node (lf 783713206178758790) (lf 8264925058224903012382) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 918839884616663104) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 9002983960264349253640) (lf 8389402717) (lf 8389402717)) (node (lf 3490073) (lf 7969876236634862157862) (lf 3490073) (lf 3490073))) (node (node (lf 5972959241) (lf 963870387090407478) (lf 5972959241) (lf 5972959241)) (node (lf 12953575607) (lf 1130517865075179532) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 1107963581577822222) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 9002983993249698086980) (lf 3318163) (lf 3318163))) (node (node (lf 6715398561535624495238) (lf 8265042159511796252716) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128106595131529) (lf 1130511269750145062) (lf 128106595131529) (lf 128106595131529)) (node (lf 1067481769849749676) (lf 738672804677025814) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1008895937332641822))) (node (node (node (lf 1188989884648439812) (lf 105564055928896) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8929043885775664726162) (lf 7896125296833490157620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118761350267028) (lf 8707538817509052563464) (lf 118761350267028) (lf 118761350267028)) (node (lf 2072701) (lf 1071984262045827104) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 9297978755151535980574) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897460) (lf 963880277192065096) (lf 105565532897460) (lf 105565532897460)) (node (lf 123160269340830) (lf 1152999579327774732) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326247) (lf 1153040263003439142) (lf 3326247) (lf 3326247))) (node (node (lf 86441664234464075638292494) (lf 112161460961356) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 140750441906360) (lf 1130533258372415502) (lf 140750441906360) (lf 140750441906360)) (node (lf 974951) (lf 9002893891570336563214) (lf 974951) (lf 974951)) (node (lf 3342697) (lf 8707836094666878156880) (lf 3342697) (lf 3342697))) (node (node (lf 1044936279962468516) (lf 9298167914032467279916) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928820162629) (lf 1107986671322202139) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407344877742) (lf 8781478923887937257494) (lf 131407344877742) (lf 131407344877742)) (lf 138551552704636))))) (node (node (node (node (node (lf 286725) (lf 864785697394393132) (lf 286725) (lf 286725)) (node (lf 3154485291) (lf 810743595673223214) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 1130531062973005892) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856946281) (lf 8707745990788493377558) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13490266249) (lf 109964249645128) (lf 13490266249) (lf 13490266249)) (node (lf 64324987297813) (lf 98963563331636) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986683991) (lf 882780298318970888) (lf 7986683991) (lf 7986683991)) (node (lf 14020088509751603462204) (lf 1099008059235991584) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1243022085866012676) (lf 8265006123018195828766) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 516147) (lf 963880278936961096) (lf 516147) (lf 516147)) (node (lf 12986944728738600452128) (lf 1044912086343483404) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309873) (lf 1153052357631524902) (lf 3309873) (lf 3309873))) (node (node (lf 104464276177038) (lf 117659019165774) (lf 104464276177038) (lf 104464276177038)) (node (lf 42336097181701) (lf 1130494775867523092) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638257831) (lf 8781587005880947834894) (lf 15638257831) (lf 15638257831)) (node (lf 3162479) (lf 8707908152260916215888) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1597587) (lf 819750800632234030) (lf 1597587) (lf 1597587)) (node (lf 130303739125901) (lf 8265006131814288850990) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027648652) (lf 1130537661385048152) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007157) (lf 1153052356557783062) (lf 2007157) (lf 2007157))) (node (node (lf 1155211) (lf 138549404860528) (lf 1155211) (lf 1155211)) (node (lf 9002857884217955877012) (lf 7896107283534492270646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 7674593206973476683784) (lf 6510288983) (lf 6510288983)) (node (lf 17248813248) (lf 7674728330355460833316) (lf 17248813248) (lf 17248813248))) (node (node (lf 118209782145171) (lf 1134993975838097438) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 1135030259721961550) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 7969876222341210996748) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 1153035866164822072) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 9297942734051098345516) (lf 1466531) (lf 1466531)) (node (lf 1468229559387750406) (lf 1130531059885998102) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 128108407095464) (lf 828743699054985236) (lf 128108407095464) (lf 128108407095464)) (node (lf 3375485) (lf 9076843038133824847960) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221568645) (lf 900827139937992756) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971431) (lf 95665028448302) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192781) (lf 1130538762373087342) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986896951) (lf 972878680487821344) (lf 7986896951) (lf 7986896951))) (node (node (lf 43433863667727) (lf 7895981169550786134046) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669463) (lf 9298167919530025418806) (lf 135802102669463) (lf 135802102669463)) (node (lf 778267) (lf 1153029265873731592) (lf 778267) (lf 778267)) (node (lf 3326217) (lf 9076843009546522525732) (lf 3326217) (lf 3326217))) (node (node (lf 5972959255) (lf 864786797241565230) (lf 5972959255) (lf 5972959255)) (node (lf 1564735) (lf 1130533257969762312) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 9076861010750892507148) (lf 7852597349) (lf 7852597349)) (node (lf 3457359) (lf 1153056756886061112) (lf 3457359) (lf 3457359))) (node (node (lf 8412526037914533249156) (lf 9297978762848117375020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745221) (lf 1130494776941264932) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478765) (lf 7969930269934786052116) (lf 68726792478765) (lf 68726792478765)) (node (lf 878296495940796446) (lf 1153052362329145452) (lf 878296495940796446) (lf 878296495940796446)))) (node (node (node (lf 188423) (lf 100063074762787) (lf 188423) (lf 188423)) (node (lf 167133283991596) (lf 864790089736650804) (lf 167133283991596) (lf 167133283991596)) (node (lf 14564352197) (lf 7674512142180183867400) (lf 14564352197) (lf 14564352197)) (node (lf 7852597337) (lf 1062963868517138464) (lf 7852597337) (lf 7852597337))) (node (node (lf 9530605704) (lf 7379508364282998194206) (lf 9530605704) (lf 9530605704)) (node (lf 4362543159) (lf 1135012667535769664) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 9076842994153359736840) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 1153029267886997542) (lf 3490079) (lf 3490079))) (node (node (lf 10330573028833030733832) (lf 918839888374759488) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 12819226783) (lf 1130537656284774412) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 7674593210272011567118) (lf 16443547845) (lf 16443547845)) (node (lf 3514795) (lf 9003056050843736145988) (lf 3514795) (lf 3514795))) (node (node (lf 101716168335525) (lf 8265060173910305767468) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874766045380) (lf 1130534359494672422) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7584211023) (lf 1071939182068498454) (lf 7584211023) (lf 7584211023)) (lf 100066833752118)))) (node (node (node (node (lf 1138821) (lf 918828892922937388) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 7084369475098456277038) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 1130538759554515012) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211049) (lf 8707800033984021921814) (lf 7584211049) (lf 7584211049))) (node (node (lf 80396297311661228071944203) (lf 112155421147171) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 134702591025331) (lf 1008905280094470196) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 1062924286098145288) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609606910140) (lf 140753461166112) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12147925125) (lf 900806792127774750) (lf 12147925125) (lf 12147925125)) (node (lf 1564861) (lf 1135017065582559304) (lf 1564861) (lf 1564861)) (node (lf 141302345490649) (lf 140746883858444) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359031) (lf 7674728341350577111096) (lf 3359031) (lf 3359031))) (node (node (lf 999903581552427150) (lf 117659019378774) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11953940561512800755716) (lf 1130522263658627092) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1108016365787996326) (lf 1153040261392826382) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3342703) (lf 1153049061915164752) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1409359877) (lf 878307492130979886) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 900815588220796974) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731147) (lf 1130533264412213352) (lf 7449731147) (lf 7449731147)) (node (lf 139104664576181) (lf 1062939679260966944) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1155205) (lf 819747501761806366) (lf 1155205) (lf 1155205)) (node (lf 65424767508503) (lf 918834384776822838) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288969) (lf 7969822176946659196936) (lf 6510288969) (lf 6510288969)) (node (lf 3195139) (lf 1153029267752779812) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145159) (lf 9298167906335885885470) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107765) (lf 1135030259722092640) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 9076680866765797359628) (lf 1925351) (lf 1925351)) (node (lf 3293509) (lf 9076770962947600744504) (lf 3293509) (lf 3293509))) (node (node (lf 55528894275589) (lf 810742496161595436) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973286981) (lf 1130538756467507222) (lf 5973286981) (lf 5973286981)) (node (lf 7315742763) (lf 1062930883167911956) (lf 7315742763) (lf 7315742763)) (node (lf 3473789) (lf 1153051261475323992) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074183301) (lf 963877534721294388) (lf 11074183301) (lf 11074183301)) (node (lf 855780147877691534) (lf 1008901981559586862) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078771784) (lf 140754334679156) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 135805928259798) (lf 1107986671322202144) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10671480971) (lf 6641611579735509680158) (lf 10671480971) (lf 10671480971)) (node (lf 135801968320663) (lf 7896107289032050409536) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 8781587002582412951560) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 1153055656032239652) (lf 3244301) (lf 3244301))) (node (node (lf 2214764553) (lf 1008901985317683246) (lf 2214764553) (lf 2214764553)) (node (lf 532543) (lf 140754333794312) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 747675606019473422) (lf 7315693637) (lf 7315693637)) (node (lf 3277139) (lf 8781587035567761784900) (lf 3277139) (lf 3277139))) (node (node (lf 10847144907794593103878) (lf 7896071249239915102252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 1130522264732368932) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 8560262109091584475156) (lf 68726792233005) (lf 68726792233005)) (node (lf 864780749256523806) (lf 9076897093423981297774) (lf 864780749256523806) (lf 864780749256523806)))) (node (node (node (lf 11208302727) (lf 900825489529700416) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 9298023803242437673012) (lf 3691421747) (lf 3691421747)) (node (lf 14161584277) (lf 8781316786604770230280) (lf 14161584277) (lf 14161584277)) (node (lf 1693418338862825528) (lf 1044953867785797664) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 13959807112) (lf 810734801861902366) (lf 13959807112) (lf 13959807112)) (node (lf 466997) (lf 1008911877164236864) (lf 466997) (lf 466997)) (node (lf 6376054815) (lf 9076861008551869251592) (lf 6376054815) (lf 6376054815)) (node (lf 3260709) (lf 8781587019075087368230) (lf 3260709) (lf 3260709))) (node (node (lf 1212556) (lf 1135012670488936512) (lf 1212556) (lf 1212556)) (node (lf 141300197744825) (lf 137998239006734) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449944167) (lf 9076626824669780443150) (lf 7449944167) (lf 7449944167)) (node (lf 3260771) (lf 9003074065242245660740) (lf 3260771) (lf 3260771))) (node (node (lf 128105521160359) (lf 1008900880974069804) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044953874766045320) (lf 1130511270958104632) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7449960495) (lf 7674593214670058078230) (lf 7449960495) (lf 7449960495)) (lf 109964250382408)))) (node (node (node (node (lf 1138823) (lf 963864889196724268) (lf 1138823) (lf 1138823)) (node (lf 3020251173) (lf 7896026214343152943150) (lf 3020251173) (lf 3020251173)) (node (lf 130306155323589) (lf 1130533262801600592) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194641) (lf 8707836062781040951318) (lf 7584194641) (lf 7584194641))) (node (node (lf 13624270987) (lf 112161125695564) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 7527136373262611120182) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568621101266) (lf 6125057697579801018376) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 210014640521278) (lf 7231871364596804927524) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2080563219) (lf 918821190637289502) (lf 2080563219) (lf 2080563219)) (node (lf 1564851) (lf 1135019264605536332) (lf 1564851) (lf 1564851)) (node (lf 140752589668568) (lf 7969732107153134878732) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391803) (lf 8781532985775163473976) (lf 3391803) (lf 3391803))) (node (node (lf 6510092321) (lf 138549740404848) (lf 6510092321) (lf 6510092321)) (node (lf 13490495621) (lf 1130537656821645332) (lf 13490495621) (lf 13490495621)) (node (lf 13282160193960349040712) (lf 9076861011850404134926) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3482023) (lf 1153051260938453072) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 1008901984982138926) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 9298059828740921819182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 140754334580840) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135041812513980596) (lf 828753594659684384) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1679501) (lf 1008898686111711262) (lf 1679501) (lf 1679501)) (node (lf 93696104730989123407855638) (lf 9298077847537477845046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 1153022668803866632) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 8781587017975575740452) (lf 3350935) (lf 3350935))) (node (node (lf 963870385950048390) (lf 900814494748966956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581245) (lf 137997836353544) (lf 1581245) (lf 1581245)) (node (lf 1990891) (lf 8707800028486463782924) (lf 1990891) (lf 1990891)) (node (lf 3227975) (lf 9076843020541638803512) (lf 3227975) (lf 3227975))) (node (node (lf 10773348927598900822020) (lf 9297969755648862617644) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047094345) (lf 138001863180320) (lf 7047094345) (lf 7047094345)) (node (lf 15906726059) (lf 7231952420594004721684) (lf 15906726059) (lf 15906726059)) (node (lf 3383707) (lf 8781713156148537688168) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 1135006073083625524) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664227982) (lf 7379517383576880857140) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206729) (lf 7969624018563054534664) (lf 15101206729) (lf 15101206729)) (node (lf 135805122822326) (lf 1044942872669356064) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 11745353871) (lf 7527055295275178770462) (lf 11745353871) (lf 11745353871)) (node (lf 9076626847213796245654) (lf 918839882334961728) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 8560262102494514708488) (lf 2056395) (lf 2056395)) (node (lf 3244303) (lf 7969822193439333613606) (lf 3244303) (lf 3244303))) (node (node (lf 5972860937) (lf 963869287578779700) (lf 5972860937) (lf 5972860937)) (node (lf 4228243487) (lf 1130494775330652172) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 1062927584633028622) (lf 6778560549) (lf 6778560549)) (node (lf 3490135) (lf 8560262135479863541828) (lf 3490135) (lf 3490135))) (node (node (lf 96218610196615) (lf 7527172396562072010796) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455598217) (lf 1130538757407031332) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127393965) (lf 8781695095570539806740) (lf 139104127393965) (lf 139104127393965)) (lf 918841536971112478))) (node (node (node (lf 747680011046158471) (lf 963877535526600768) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 12148170899) (lf 900818889037381684) (lf 12148170899) (lf 12148170899)) (node (lf 16443449493) (lf 7231799291609604079624) (lf 16443449493) (lf 16443449493)) (node (lf 2072827) (lf 1108004263508508704) (lf 2072827) (lf 2072827))) (node (node (lf 10134659219) (lf 7896026205547059920926) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 8265060189303468556360) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321431) (lf 1153056753664835592) (lf 15101321431) (lf 15101321431)) (node (lf 3211559) (lf 8781623047872106397734) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 1008916278968844360) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 1130517865209397262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 8560172033800502018062) (lf 7986864231) (lf 7986864231)) (node (lf 3211625) (lf 1153055658179723332) (lf 3211625) (lf 3211625))) (node (node (lf 128104447385737) (lf 963864885774172204) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 1130533261190987832) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 7674674279463350894614) (lf 7449731119) (lf 7449731119)) (lf 123158389915744)))) (node (node (node (node (lf 1204363) (lf 107213927350316) (lf 1204363) (lf 1204363)) (node (lf 7315234829) (lf 7379562416274619760686) (lf 7315234829) (lf 7315234829)) (node (lf 1062963875027697860) (lf 140754334384208) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7986913395) (lf 9076843001849941131286) (lf 7986913395) (lf 7986913395))) (node (node (lf 1207006482449645572) (lf 117660831105102) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 134702322458773) (lf 864791191529979958) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568621101206) (lf 8707601867903835865096) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 17249042656) (lf 7674674287159932289060) (lf 17249042656) (lf 17249042656))) (node (node (lf 5838921751) (lf 9298077834343338311710) (lf 5838921751) (lf 5838921751)) (node (lf 2056371) (lf 9298167931624653324364) (lf 2056371) (lf 2056371)) (node (lf 827427) (lf 1153012773467504652) (lf 827427) (lf 827427)) (node (lf 3375425) (lf 8560226100085774745656) (lf 3375425) (lf 3375425))) (node (node (lf 417827) (lf 783720898397323308) (lf 417827) (lf 417827)) (node (lf 6912860233) (lf 1130494776001740822) (lf 6912860233) (lf 6912860233)) (node (lf 128108541542568) (lf 675621310113693716) (lf 128108541542568) (lf 128108541542568)) (node (lf 3424633) (lf 1153055658985029712) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630814725) (lf 1135002774548742190) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 918829989012013102) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434569) (lf 1130538762238869612) (lf 62127843434569) (lf 62127843434569)) (node (lf 974951) (lf 1071947978161569824) (lf 974951) (lf 974951))) (node (node (lf 1171471) (lf 7084324430306089467934) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 8265105215404137693238) (lf 135802102669491) (lf 135802102669491)) (node (lf 778333) (lf 8707745983091911983112) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 8560262117887677497380) (lf 3547567) (lf 3547567))) (node (node (lf 3825393685) (lf 1008900885806055468) (lf 3825393685) (lf 3825393685)) (node (lf 16980091061) (lf 1130511267736879112) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 9076770938758344933388) (lf 1990819) (lf 1990819)) (node (lf 3391821) (lf 9076861034940148318264) (lf 3391821) (lf 3391821))) (node (node (lf 99517413499013) (lf 819749695416352812) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047028745) (lf 138004547862560) (lf 7047028745) (lf 7047028745)) (node (lf 1941613) (lf 7674728321559367811092) (lf 1941613) (lf 1941613)) (node (lf 3506559) (lf 1153052362060709992) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1543626759) (lf 963870386754863158) (lf 1543626759) (lf 1543626759)) (node (lf 7583834159) (lf 819754095744565300) (lf 7583834159) (lf 7583834159)) (node (lf 1761491) (lf 5534689829625983565832) (lf 1761491) (lf 1761491)) (node (lf 7986913337) (lf 1107993268392067104) (lf 7986913337) (lf 7986913337))) (node (node (lf 9597722761) (lf 783713204097630238) (lf 9597722761) (lf 9597722761)) (node (lf 35737953558581) (lf 9298077853035035983936) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369933) (lf 9076770936559321677832) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 8560172046994641551398) (lf 3359007) (lf 3359007))) (node (node (lf 5973155873) (lf 1008906383364194358) (lf 5973155873) (lf 5973155873)) (node (lf 12953575599) (lf 1130522263121756172) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 7674584203072756809742) (lf 15638241445) (lf 15638241445)) (node (lf 3375457) (lf 9076770969544670511172) (lf 3375457) (lf 3375457))) (node (node (lf 8486322024707362447522) (lf 900814490990870572) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107668971721) (lf 1130517866820010022) (lf 128107668971721) (lf 128107668971721)) (node (lf 1135037413930401964) (lf 828744798566613014) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 1134996726899245086))) (node (node (node (lf 11342520455) (lf 107215269527616) (lf 11342520455) (lf 11342520455)) (node (lf 1482805) (lf 8265060178308352278580) (lf 1482805) (lf 1482805)) (node (lf 134154915823764) (lf 8781325793804024987656) (lf 134154915823764) (lf 134154915823764)) (node (lf 1711436585663037532) (lf 1099005860212703264) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 14161207443) (lf 7379562407478526738462) (lf 14161207443) (lf 14161207443)) (node (lf 101717040857256) (lf 1008916274136858696) (lf 101717040857256) (lf 101717040857256)) (node (lf 1843297) (lf 7969669056758351577100) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 8707908129171172032550) (lf 3391789) (lf 3391789))) (node (node (lf 86441664369572614550798358) (lf 963882481718313036) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1614019) (lf 1130534357884059662) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1153029266276384782) (lf 7986798631) (lf 7986798631)) (node (lf 3391851) (lf 8781623070961850581072) (lf 3391851) (lf 3391851))) (node (node (lf 1044928033423917192) (lf 1135001672419770412) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388872717) (lf 1130538758749208632) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 9076626829067826954262) (lf 131407344877742) (lf 131407344877742)) (lf 783720904101576748))))) (node (node (node (node (node (lf 90119) (lf 878307491996762156) (lf 90119) (lf 90119)) (node (lf 11745468587) (lf 8264952088618760306734) (lf 11745468587) (lf 11745468587)) (node (lf 100344827885064449117683724) (lf 1130533261996294212) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856946257) (lf 9076680872263355498518) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 900812293645844612) (lf 963880284506996808) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 93091568025198314593337380) (lf 1135006070466002996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401623) (lf 936823494652723208) (lf 5973401623) (lf 5973401623)) (node (lf 141304224719085) (lf 1108015258624950304) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12147925139) (lf 864777997390446622) (lf 12147925139) (lf 12147925139)) (node (lf 516123) (lf 9298122893429356281928) (lf 516123) (lf 516123)) (node (lf 12986944728738332016672) (lf 1062926485121400844) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375413) (lf 9076897053841562697766) (lf 3375413) (lf 3375413))) (node (node (lf 122056462221454) (lf 123156577386574) (lf 122056462221454) (lf 122056462221454)) (node (lf 55530505150469) (lf 1130504671472320532) (lf 55530505150469) (lf 55530505150469)) (node (lf 16577847527) (lf 8560262105793049591822) (lf 16577847527) (lf 16577847527)) (node (lf 3244399) (lf 8781695128555888640080) (lf 3244399) (lf 3244399)))) (node (node (node (lf 7158066364012550996100) (lf 878301994572759086) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 864786793483468846) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 1108004263508508699) (lf 7449747535) (lf 7449747535)) (node (lf 8389566517) (lf 882795691481792544) (lf 8389566517) (lf 8389566517))) (node (node (lf 11610988683) (lf 138551552344176) (lf 11610988683) (lf 11610988683)) (node (lf 1499191) (lf 8265042165009354391606) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 8707610875103090622472) (lf 6510288983) (lf 6510288983)) (node (lf 141304157438144) (lf 7969876235535350530084) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 100615985488007) (lf 8265105202209998159902) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575917) (lf 138546787516494) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 8560172032700990390284) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 8560262128882793775160) (lf 3178821) (lf 3178821))) (node (node (lf 1351717) (lf 7084360466799689891884) (lf 1351717) (lf 1351717)) (node (lf 1468229559387799558) (lf 1130533258909286422) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 1925227) (lf 936830091722489876) (lf 1925227) (lf 1925227)) (node (lf 3391869) (lf 8781713147352444665944) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10000375941) (lf 918833290969448500) (lf 10000375941) (lf 10000375941)) (node (lf 105015105872015) (lf 1135002771931119662) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 140753461166107) (lf 62128917192777) (lf 62128917192777)) (node (lf 65428660084791) (lf 1044936275599491104) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 9961448981879698046982) (lf 8264916051025648255006) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 100617327796375) (lf 1135007169977909302) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 7969930263337716285448) (lf 680011) (lf 680011)) (node (lf 3391755) (lf 9076861023945032040484) (lf 3391755) (lf 3391755))) (node (node (lf 3825393673) (lf 900815594260594734) (lf 3825393673) (lf 3825393673)) (node (lf 4362592311) (lf 1130534357481406472) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 1153051256375050252) (lf 7047258181) (lf 7047258181)) (node (lf 3178833) (lf 7969930296323065118788) (lf 3178833) (lf 3178833))) (node (node (lf 8412526040113556504708) (lf 7379562415175108132908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 1130511269615927332) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930637) (lf 8560226080294565445652) (lf 68727060930637) (lf 68727060930637)) (node (lf 783715955963707422) (lf 9076897092324469669996) (lf 783715955963707422) (lf 783715955963707422)))) (node (node (node (lf 319495) (lf 100066497790006) (lf 319495) (lf 319495)) (node (lf 167133284139054) (lf 7896071253637961613364) (lf 167133284139054) (lf 167133284139054)) (node (lf 16443449555) (lf 7969660047360073564168) (lf 16443449555) (lf 16443449555)) (node (lf 7852597305) (lf 1071971067906097184) (lf 7852597305) (lf 7852597305))) (node (node (lf 114358739894408) (lf 7527082316872943042590) (lf 114358739894408) (lf 114358739894408)) (node (lf 466999) (lf 8265105220901695832128) (lf 466999) (lf 466999)) (node (lf 6510338079) (lf 1153049057083326472) (lf 6510338079) (lf 6510338079)) (node (lf 3178789) (lf 7969930279830390702118) (lf 3178789) (lf 3178789))) (node (node (lf 253979) (lf 963875884648546368) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 1130538755796418572) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 7969741115451901263886) (lf 16443547813) (lf 16443547813)) (node (lf 3539297) (lf 9076843027138708570180) (lf 3539297) (lf 3539297))) (node (node (lf 92919941079177) (lf 918828889500385324) (lf 92919941079177) (lf 92919941079177)) (node (lf 972891882211803272) (lf 1130537658029604902) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7584210991) (lf 1107967979624333334) (lf 7584210991) (lf 7584210991)) (lf 105564391891008)))) (node (node (node (node (lf 1204357) (lf 918841537910636588) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 7379517380278345973806) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 140754334285892) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211025) (lf 8781587010278994346006) (lf 7584211025) (lf 7584211025))) (node (node (lf 9597722763) (lf 112163272900684) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 9298167918430513791028) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 1071931485487104008) (lf 119311441748119) (lf 119311441748119)) (node (lf 1139548161054703804) (lf 1108019656671526944) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1220741) (lf 8265042151815214858270) (lf 1220741) (lf 1220741)) (node (lf 1548467) (lf 963882476215320652) (lf 1548467) (lf 1548467)) (node (lf 141302345490641) (lf 6789140486433576091660) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408183) (lf 7969876246530466807864) (lf 3408183) (lf 3408183))) (node (node (lf 4362346527) (lf 1135024765116842070) (lf 4362346527) (lf 4362346527)) (node (lf 1459221259681832964) (lf 1130531059751780372) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1908841) (lf 8707908115977032499214) (lf 1908841) (lf 1908841)) (node (lf 3375473) (lf 8781713142954398154832) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2483101701) (lf 900827139535339566) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674276) (lf 7896107279136445759534) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449731087) (lf 1130534363923857512) (lf 7449731087) (lf 7449731087)) (node (lf 16980549861) (lf 1071946878649925664) (lf 16980549861) (lf 16980549861))) (node (node (lf 11610988677) (lf 900812295054622750) (lf 11610988677) (lf 11610988677)) (node (lf 65424633159703) (lf 7896125297933001785398) (lf 65424633159703) (lf 65424633159703)) (node (lf 794713) (lf 8707691939896383438856) (lf 794713) (lf 794713)) (node (lf 3219847) (lf 7969930278730879074340) (lf 3219847) (lf 3219847))) (node (node (lf 819742003734659206) (lf 1134993975838375966) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107757) (lf 1130480481410842632) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 1153029266142167052) (lf 1990887) (lf 1990887)) (node (lf 3342661) (lf 1153040264211398712) (lf 3342661) (lf 3342661))) (node (node (lf 10773132750418740527108) (lf 7896017206044386557996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047028805) (lf 140754333909014) (lf 7047028805) (lf 7047028805)) (node (lf 13355938164705535279146) (lf 1107966880112705556) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3506557) (lf 9076870059731589120088) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221666949) (lf 1008905283517022260) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260774) (lf 9298167915131978907694) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716473473078755400) (lf 140754334695542) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 135805928259766) (lf 140749836845088) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 11745222795) (lf 6715398556030482104350) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 8265042170506912530496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 9002947931467330224136) (lf 2056415) (lf 2056415)) (node (lf 3293453) (lf 1153056755543883812) (lf 3293453) (lf 3293453))) (node (node (lf 3825475605) (lf 95668786823214) (lf 3825475605) (lf 3825475605)) (node (lf 4228309039) (lf 1130484879725854732) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 882783596853854222) (lf 7315693605) (lf 7315693605)) (node (lf 3342675) (lf 9002947964452679057476) (lf 3342675) (lf 3342675))) (node (node (lf 10847144912192639614982) (lf 8265006130714777223212) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745161) (lf 1130531060825522212) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016824881924623630630988) (lf 8707836061681529323540) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 878307491057238046) (lf 1153056760509939822) (lf 878307491057238046) (lf 878307491057238046)))) (node (node (node (lf 10134610055) (lf 900827140743299136) (lf 10134610055) (lf 10134610055)) (node (lf 3557187603) (lf 7527172400960118521908) (lf 3557187603) (lf 3557187603)) (node (lf 16443400341) (lf 675614713043927048) (lf 16443400341) (lf 16443400341)) (node (lf 1693418338862694456) (lf 1062968266563715104) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 13959790728) (lf 7084369466302363254814) (lf 13959790728) (lf 13959790728)) (node (lf 532537) (lf 9298167925027583557696) (lf 532537) (lf 532537)) (node (lf 778319) (lf 1153051256106614792) (lf 778319) (lf 778319)) (node (lf 3309861) (lf 9076734924254977064998) (lf 3309861) (lf 3309861))) (node (node (lf 1540244) (lf 918844286421270600) (lf 1540244) (lf 1540244)) (node (lf 141300197728441) (lf 1130493675953225742) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986815079) (lf 1153022669206519822) (lf 7986815079) (lf 7986815079)) (node (lf 3309923) (lf 9076861041537218084932) (lf 3309923) (lf 3309923))) (node (node (lf 128104447402121) (lf 94565516820524) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 1130517868027969592) (lf 5302231115) (lf 5302231115)) (node (lf 61030076637231) (lf 7969741119849947774998) (lf 61030076637231) (lf 61030076637231)) (lf 112161460944931)))) (node (node (node (node (lf 1204359) (lf 1008900885470511148) (lf 1204359) (lf 1204359)) (node (lf 59926403964965) (lf 8264961095818015064110) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 1130534362313244752) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584161873) (lf 8781623039076013375510) (lf 7584161873) (lf 7584161873))) (node (node (lf 909820592747806859) (lf 112163273179212) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025317) (lf 864791189248278582) (lf 134702591025317) (lf 134702591025317)) (node (lf 999917878962176150) (lf 7231862342004387381256) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 210014103650366) (lf 7674593222366639472676) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 2080563207) (lf 7896125284738862252062) (lf 2080563207) (lf 2080563207)) (node (lf 1564843) (lf 963882477960216652) (lf 1564843) (lf 1564843)) (node (lf 140752589668560) (lf 9002749775282748817420) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440955) (lf 9002893914660080746552) (lf 3440955) (lf 3440955))) (node (node (lf 303139) (lf 7084333445201925619756) (lf 303139) (lf 303139)) (node (lf 15369609413) (lf 1130538756333289492) (lf 15369609413) (lf 15369609413)) (node (lf 128108608430249) (lf 1153051256509267982) (lf 128108608430249) (lf 128108608430249)) (node (lf 3252619) (lf 9076870055333542608976) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 95665028186147) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763625100) (lf 918829986730311726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412365) (lf 1130534364192292972) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023543) (lf 882796790993436704) (lf 2023543) (lf 2023543))) (node (node (lf 13758734477) (lf 92369580851230) (lf 13758734477) (lf 13758734477)) (node (lf 93696104703966975552176150) (lf 963870381587415094) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622509769) (lf 7674728314962298044424) (lf 123709622509769) (lf 123709622509769)) (node (lf 3416479) (lf 9002947946860493013028) (lf 3416479) (lf 3416479))) (node (node (lf 963870386419851398) (lf 918828893258481708) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980123837) (lf 1130493675550572552) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 8781587004781436207116) (lf 1925315) (lf 1925315)) (node (lf 3293511) (lf 1153049060304551992) (lf 3293511) (lf 3293511))) (node (node (lf 88255274414894044026257412) (lf 7084369473998944649260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436416009) (lf 138002668584992) (lf 5436416009) (lf 5436416009)) (node (lf 16040943819) (lf 7674674278363839266836) (lf 16040943819) (lf 16040943819)) (node (lf 3408255) (lf 9003074085033454960744) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1543577607) (lf 900827140072210486) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 7527091336166825705524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123159329734856) (lf 7231763262812585050120) (lf 123159329734856) (lf 123159329734856)) (node (lf 1112522164304265398) (lf 1062957271447273504) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 96217938911371) (lf 783713201815928862) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651826838) (lf 7896125303430559924288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 137453853360330) (lf 8707836055084459556872) (lf 137453853360330) (lf 137453853360330)) (node (lf 3277077) (lf 1153022670817132582) (lf 3277077) (lf 3277077))) (node (node (lf 5973155861) (lf 1008905283852566580) (lf 5973155861) (lf 5973155861)) (node (lf 516143) (lf 1130504670935449612) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 1071934784021987342) (lf 15906709733) (lf 15906709733)) (node (lf 3359067) (lf 8707836088069808390212) (lf 3359067) (lf 3359067))) (node (node (lf 100617059360903) (lf 900814488709169196) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906181) (lf 140754334023716) (lf 128107668906181) (lf 128107668906181)) (node (lf 1135037413930598604) (lf 9076843000750429503508) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 107212987547678))) (node (node (node (lf 1122313) (lf 1008911880586788928) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 9298059832039456702516) (lf 12282388627) (lf 12282388627)) (node (lf 16443285653) (lf 7674521149379438624776) (lf 16443285653) (lf 16443285653)) (node (lf 2056435) (lf 140751984590880) (lf 2056435) (lf 2056435))) (node (node (lf 12013707411) (lf 8264961087021922041886) (lf 12013707411) (lf 12013707411)) (node (lf 106115288703145) (lf 918844282663174216) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321375) (lf 7969633027961332547596) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 9002983976757023670310) (lf 3227943) (lf 3227943))) (node (node (lf 18144022421519) (lf 109962437984328) (lf 18144022421519) (lf 18144022421519)) (node (lf 140750441922748) (lf 1130522263255973902) (lf 140750441922748) (lf 140750441922748)) (node (lf 909415) (lf 8707745986390446866446) (lf 909415) (lf 909415)) (node (lf 3228009) (lf 1153056757691367492) (lf 3228009) (lf 3228009))) (node (node (lf 128105521160329) (lf 9298122878036193493036) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053954476615417994) (lf 1130534360702631992) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110620845065368920025317422) (lf 7969822184643240591382) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 11275624560)))) (node (node (node (node (lf 1335435) (lf 1135001675037114412) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 7527136368864564609070) (lf 59926403915789) (lf 59926403915789)) (node (lf 936861435992506508) (lf 1130531064315183192) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577896691) (lf 8781713111068560949270) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887797121270128132100) (lf 13087146062) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 6936804533563976614036) (lf 9298023804341949300790) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951382) (lf 8781388844198808289288) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249042624) (lf 8707691955289546227748) (lf 17249042624) (lf 17249042624))) (node (node (lf 47832447049751) (lf 963857187447881758) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 1135019264605814860) (lf 2056363) (lf 2056363)) (node (lf 876647) (lf 8707691942095406694412) (lf 876647) (lf 876647)) (node (lf 3408193) (lf 8707800052675719594040) (lf 3408193) (lf 3408193))) (node (node (lf 1351843) (lf 7895990184446622285868) (lf 1351843) (lf 1351843)) (node (lf 1468229559387799624) (lf 1130504671606538262) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 1049465172316979368) (lf 6789077440436839301140) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3449251) (lf 1153056758496673872) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 819754091852234787) (lf 9463472261) (lf 9463472261)) (node (lf 7449468943) (lf 9298077843139431333934) (lf 7449468943) (lf 7449468943)) (node (lf 62128917192783) (lf 140754334613612) (lf 62128917192783) (lf 62128917192783)) (node (lf 974935) (lf 1107976775717404704) (lf 974935) (lf 974935))) (node (node (lf 25840603750411) (lf 7379472335485979164702) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015777091751) (lf 963870383332311094) (lf 105015777091751) (lf 105015777091751)) (node (lf 761939) (lf 8781532959386884407304) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 8707836070477622345764) (lf 3178761) (lf 3178761))) (node (node (lf 5972877333) (lf 94569275195436) (lf 5972877333) (lf 5972877333)) (node (lf 1548461) (lf 1130517864806744072) (lf 1548461) (lf 1548461)) (node (lf 8929278100447367282850) (lf 1153040261258608652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457357) (lf 1153051259327840312) (lf 3457357) (lf 3457357))) (node (node (lf 6641602578041397330052) (lf 7896026213243641315372) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933703852101) (lf 138004682096672) (lf 48933703852101) (lf 48933703852101)) (node (lf 68727060930667) (lf 8560172037099036901396) (lf 68727060930667) (lf 68727060930667)) (node (lf 3539327) (lf 1153055660595642472) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2617368583) (lf 963877534855512118) (lf 2617368583) (lf 2617368583)) (node (lf 7583834157) (lf 9297978767246163886132) (lf 7583834157) (lf 7583834157)) (node (lf 1990867) (lf 666607513789169672) (lf 1990867) (lf 1990867)) (node (lf 7986815065) (lf 140750642249760) (lf 7986815065) (lf 7986815065))) (node (node (lf 14026924173) (lf 9297942726354516951070) (lf 14026924173) (lf 14026924173)) (node (lf 3825655861) (lf 963875879145553984) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 1153040260990173192) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 8707745999584586399782) (lf 3408159) (lf 3408159))) (node (node (lf 5973155849) (lf 100066833334326) (lf 5973155849) (lf 5973155849)) (node (lf 12953575583) (lf 1130531059214909452) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 7969732108252646506510) (lf 16443613413) (lf 16443613413)) (node (lf 3408225) (lf 1153040265016705092) (lf 3408225) (lf 3408225))) (node (node (lf 8486285992611741450374) (lf 9298059827641410191404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119311039013001) (lf 1130522264866586662) (lf 119311039013001) (lf 119311039013001)) (node (lf 9298226494919463764140) (lf 936831191234117654) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1135014319085289502))) (node (node (node (lf 13490004103) (lf 1135014321366990912) (lf 13490004103) (lf 13490004103)) (node (lf 64324987412517) (lf 918833287546896436) (lf 64324987412517) (lf 64324987412517)) (node (lf 134154513055892) (lf 738665108095631368) (lf 134154513055892) (lf 134154513055892)) (node (lf 1711436585663037500) (lf 1108013059601661984) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 945853788350218387) (lf 7527136360068471586846) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105565532897448) (lf 109958679609416) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332287299617) (lf 738667307118886924) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178801) (lf 9076843010646034153510) (lf 3178801) (lf 3178801))) (node (node (lf 86441664369572614550798350) (lf 1008918477992099916) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1663171) (lf 140754333843470) (lf 1663171) (lf 1663171)) (node (lf 843815) (lf 7969930266636251168782) (lf 843815) (lf 843815)) (node (lf 3195245) (lf 9002983999846767853648) (lf 3195245) (lf 3195245))) (node (node (lf 1044936279962468488) (lf 7084360467899201519662) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928820162573) (lf 140754334187576) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040935598) (lf 7674728322658879438870) (lf 16040935598) (lf 16040935598)) (lf 810742501865848876))))))
set_option maxRecDepth 524288 in
private def p34740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1be41d281cf039a191c11c85210b4e16a475a91658b02180a8b1cdb122c311cc752515f82b238a28aec23b0399456e329901f09063ad42bb83a4a2b306642bf81cf074a0a9c2418652a2af15fc0cc901f0ca214d424185fb074a08e48aac737229607328a9c57b090a0e928a8c4830ca1453e8218732a29b1c6c39c514b8eb61be28a4c4cd0839451e0cc81cf225e07341538eb9047212462c38491203d45162c38657092314d4301448f8922123c26b5143a12e1dca002c0731d2e15fc0378d5d00060004002823b224a07340ba86fb0e361ce41d28483090a04cc8a0c2c51d7144fe0188ea507ae44f6757913b82b638a289cc23d039944de2a8838ea26b0f5c64c849d82be3aba24dc49b09961272899c1431c5144c60a08e28a25f0abc88d512d805e00ac689512b8af6122c1d251298eb61b0a16bc06b010d0b5616a831505ad449e2ac85a0a10b065c842511b8332446a892c1990476073406391238dee44863cb86d4a23f003c005812ea23b002c098511b8ae6018c0e7511989ea144a88bc3d3222b156c2cd5113826e36940aa8e44826f054c0af8da8826704dc00b8132a223067c02481be8bc312e428945dd8bc214942ee510f8d3e1462886c569038d442e07f8026a21311b426b51078b6217ea882c61f0c69440e30f91018aca18d287fc30d21fb13dc0c550fb86c60d940f150f986c20b3a87bc0f5026143d629185250bf543ce2b0841b0bc143c60ae81511b6d43be38d877a8367065c01a821f036543b608882a2a1d703d404780268cab19d435046518ca214bc32a5003a006135a874c10902dd439e0d0858b03c543961ae90488e4b0c5c11747198f7e0c2c3928718a1c70ad4870c7b90e231e7c38850df88ee05ba86ec5230bf5436e327864d059a125a86cc2c5092d435e1ae85fa8c4713dc289445f88be188a104c1a30412009a855c05b215543562c085f8a1a70aac0e750d186ba0dc2867c2390bf943362bf83a2a19716242fe50c980ce0e92863c273064143160d085890a7d430e30086bea1830edc85250bf83d6162403681dea17b16242fc50bb810e01a407550b9847217fa85bc07b0dd31ba485ac7a30d811c0e3cb8702a16716540e690b18c021dca857c7a10dfd429684390a500f542b684b8746a1570e8c854c07b214f1cc4852c7a10d7d428e60c865918354286103824ca10f06643798731039e190c1d2428d8abe1a1c2eb828d0836421c2ec509f87ae166a84ec5810b39426e17382ef15251e9e1738e4c8d6f1e9c35b875f0a051e763d5866f0d731ae43ce50998dce425e3d08730a12b2b440c78910a127065c0d95091829a05040ac8d9ea11f0cb433f4fe98b02166a146c55f0d0e17642eb86870d3e0ccc2af80b7083e13542ff90251fd2405c1038635051a0c82846c54707820e32845c6cd0dd542267348e630cbe3982843c69f066617fc8128fe9202e081c31a8297045942161408549007206d2202c3ef09b21012841c393083d42060b38351023205f283fc16706aa03140bf507d8c5e18ac29f46918c7e1a4283dc32f0b9a1a0a205c7630eca1c82203c4070982102a83cc43f0bca3e621bdc19f0086159c14b81f103890de61bd830d06f11abe00486af0d5941de2db83f6a0eb1414839c69720e31ecc3ae46d98f3e1b62837c1a1058207b40f0506d8a9206ca835c2cd0de141a62ac859ca0cf09cc1685065803a04c2831c729071d418607a8134a0bf0df40cf8051004d1e163d08784a0bb2df426b505b8ad201441cc472d8eb61cb282cc7a30dd11bc630f86528d6b1ad4378504f89ce13c44f646dda09e1b727f8c5e304a51b8e35d86e28e8b3fc43a250578b6217e282ac58b03c1414e0d081e281f703ec097505181ea04ba827c7b50eb941360878109004d412e29a8634a093081c1295047a0821412822c33506ed1b363cb86cc8e831ed43a046d78f121b5a3c0c7970f011a3633a868ca0871e8c39447518f6a1d4235dc6bb0e891bf63d486fca0833f8c3af47558eca1d523a9c6b90ea540fe19a8170a07b1cb43ad86eea0771ca43d18774a0730d0c0b850378c4e0cb4340503586621692819c33506e140c62d885d8a05f161c2fc502d840e093a815c5830b3540a62ac86350a5e166a813c5230c9d1696088816e8b47168c29185a4a04b14bc29a85f8a047148c29285f8a04313bc7f5501f8b0e193a3c9c6bb0f25407634a901b8f661e9280cc4ef0bca1a4280bc33306e1405616c831b04ad404e0d181a506414046277834d0bca3f567ea836aa01f081c1194fd59faa1a5a806c6f30f421c9a805c311049d402632d86591cd93fde1a38ff6a00f06e419c822ca00b0ca419389dea00703f40c447098f521c22800c37f0702135a7ffc26d05113ff61398ffb840e0ce41904ff9820205827fbc26d05693fd62ac859a8e471b9c300c7a10de517fe2ff852d0c011af635e87229fe7179c32086928ed3179427786410d211aae35587690a413fc63ca87ba9fdf179c7f6c4f30d2d3fae2f286969fd30d7434f4fe781ea009a7f2c45d08f93f8e3d487a69fc31c747efc7b50db93f7627881670bca0d6434b817f1fb71ef4372c7650dc91ece3da87b29fb30bdc7ebc33106e13f563d987b50e3902ee05d833f02e134de69a86091a6d3f4e21f84e30a0914260b384e7069605f21f9c3f30839141e28484bd0a0d) (ReplayFast.packedGroup 6 0x15fc0338199000a0ea475887131aba08ec0e686fb0dee1c6c3cb87390daa166c2c08eb5085e0e9c065848302ea38a487b814f1b611c4e06385ad193244cc00283a91d622f2c38980f50082166c2988533004e0254066848f21ed1276033849c8e27031c2d68c990c8f03740b645ad800a0ea4758807703f2168a063c5ad018e3aba2d6c0051d620eec1d68c9922b23a92063ce9d1d62031c6f58eb11d3a00141d485ad193207bc0438041027a36c22d6c1471d39031e8b38eb9018e15648c140c79d62161400283a90b4207bc64c83b1018e3a9228ec7b50e260c2a063ce9d08e2460a046c46101fd00160468eb10b5a00140368e9700d201ac6f580531c52031c0a28eae818f35747148deb02ee08ec2bf819903ee0f8c09c8db1018e074415382af1d72160c2d085270c9d031e37a86f70f461e5c39486d5018e000c28e4005811a16b464c91991d2e15fc8cd806f1aba014c8ae86f30f421afc03d8647000a3aba8aec19922b9466e64c91311bd5466603880ec8b5b16b403591339bd644cc74e514d890e45322d6c5ad193145be2ab91348a3b14748b7518f8aee10bc1d1518d86be06128a6c57f231e0aa40f151418c3e193a89fc067227d02360468c991d6246340fb91a11bd613a474b91a307c60f6c7578ea50afe019c71481511b6203d48a083a50e661e8c394914d1a2600dc89b919b1d6d453603380dd1aba08ec8a682ff233204ba8d1d1a11bd613a474b81f7010e00fc020800f0afe019c8d183a50e6e1d6c37c91a5054e0bf417f833102d5469603381e2a347120c09a82c50c7e3ae28d0d1a107c63abc0a28e28a34307dc0438041233f36c409c8e28a283120c2429141026946762ac909ca3370a6481f8300a33304d48cbc4f906be062a8a6c57f03320a9c16281d11d721bec8a69152a32b010401f816ca32307dc2d1518d9d3a46348c880870082464e6d8814f1c51463674e81ef1d2e46348c8c3e31d5e0574714518fa13e0e928c6ce9d231a38a40a7815d1b621474757518d80ce44cc6f5918d1a2638a40a7815d1b623abc07a918f093b078c86982a7093a3ae28c7c6f50f461ca48b78473006e3a928c6c57f00ce066406e8e291aba053c0ae823b1b623abc0e680f50df61c6c39c83a5090612ec87b813523170d8c87e51898746461e06491210e6946162c1859ca307197475b5181806e0e3a8bfc33502d5429685283a4a2d7160c8b5517d863609328bdc3a522f3418c3995177839a099c857d0af0de545ce1ad82cf061e0dc28acc58503de452e1ed91728c370df4025861a8a3b11cc23a851d1d4944fe8a9909f21a70664869513d8b521742896c46109ad42d6157912b214b078c84fd14b0e6d186e20d83988a97104426b449d892604d2046ceb1093a023228ec5511d6d0b2e02d915285930b241658320893b146c02d90a5093a44f402d854b0c8e01ec30d851d1d2d41be82b8eb48c373ae402d864700f61b1438d8739225637ac83785ada2be3a7224ec54b0b5a3abc24e8e970c363a941be805b0a82147403d8029225a106c89f83988a3b147428d86c30eb61be40e68239047a441c75a461b80b600c42a8807b216a3ada24ec1a1093a186a2d6c05b0a82146c323807b0d8a1b0c38d875b0e721be41d284830b5a3a5c8ac861f213d16b60d0861b0a8216b484fceb70aa2427c75245ad8c3e194c16685aca14b16142c18e971d7244f432390a48a973acc2a68ea50a963adc238913ca16b187c28d86c50d861c6c3ad87390df20e948ac8483090e42d474b476b8f461dac2905175834207828b9c55b0b41418e3d19062a2e336c48b6c14d1c51434e2be90d2a2d7198c75c51358b62176a30dce9d03da17f616181e0811b3ac404691351d3a45ac74b85fd0c8e44f22fec57f0332016c8b681cd047201ec85586c10d8a1afc3d1871b0f421dac39c90871d72160c8ac85350c3614842f785fd1d6945b602d86fb0de61c6c3d087390d7e0e9403d84ab0c8e3aba8b5c55722b716140f6859ca26b016c0af8eaf0c8e01ec36086c50d861afc3d1871b0eb61e843b587390df244d474b81990afe43340f181cd210e0a9c75c858322b2186c29085ef22ae3ad289ac05b02be3abc323807b0d821e8c39485850c8e155c84f916ca16b194c1668dea979300c41c74743841e0c82363d0b50e511ab601891368b4f06642be82af039d02367598eb100b644f4323807b0d8a1b0c38d875b0e721be404682a703c63a5c2d38e9d05860b0475c912b1bd5169e75885a70b5b051c6f545ab8c3e19322d3c05b0c8e01ec361875b0df2023415381e31d2e1b1438d873922ce3ae42bd863f0749078e0cc857f039d023602d864700f61b1438d873900ee02346f5912b1d72456c74b857f22d10236361875b0e0a1b043d187290d7e1e840f18e9d011a169c74b84e98b0a41ba046c6c30eb61be4362871b0e721b043d186ad0ed62f242c1916709263a5c3298135033215fc866861b01e214841d281cd001216a42d585ad09d208ec218874301de1ea404c86c70119078e8b18eb90af6421c32e8e971d6e15648b585850342078c11c826704c2172c2cd9135071a3a928b7c47322db0e3c752516b86d238a28adc58522b645a42bb90251d6945a68a883a4a2cf0b348b1c4930ca1191e018802d22c5169e75c857f03321b0436286c30f461c6c3ad876b0e72)) (q (ReplayFast.packedGroup 6 0x19c85a4757832e41b209bc159026d1a462758690880b10dc202417982ce05e20bfc16702fd06c60cb81b0836f065c0db41af832e06ba0dac1970369074616e8ff68303059c0c0417d82ce05f20bdc16702f506660cc81d0839706640e541cd8332073238dc7650ec51b6e3b286da8d671c6c35946c58e361b12358c75b0d611cde3ad87368d9f1d6c367473f8f2a1cfa385c79f0e1516be3d485ae8e2f1ea438b46a98f521aa239ec7a90e7913263da84c88e1b1ed438647158f121c523a5c7970e951b2e3d186ca80131e8400445af8efa16ba290c7710a411d3e3b785208e9b1db429044c98eae132238bc7590991116e3a7845a8e2b1d3422d430b8e2e0c2a354c7150615002635480088d631ac400446b38d66002275bc57f00ce10a41d14eb580c2463a759c4b322310b2e1dd82ca9d5f068487d4ea5833e443274ec1a1217d117e33b845e8367153c0d94e9780ce43326aec37f20ed3266278907e97970d7480b4211834608420efc1a103bd07760d081dc87ef0dfc1fb4509832614220e3c19f038d07160cf81c48383067c0e041c3833e070a0edc1a103b51a2e33a868a8d1319d4344427b834a09ea0dfc19f037d1a3e33a868e87330df41cc44e980e64152123c07309d108de1be905a83c3105c1cc40fb86360c5c1684005800a019c74b81a100c2357413381e100d62f2c11b8c991d3a0b040ed80d5048e090c07d83211bd70bf419882fe99330784002806719323a5a11bc00500ce3a5c13381e103d608da6d8c1d302651dee22e8494846f326474e4231819a009a0f1c231062208da0f0c00500ca37aa002c0050ef607841dc83af1d5e3a942388eb70cce19648d18e9c83c31dec133800503c63a740f08eaf0cbe199475c8eb70bfa0b1430f91471d2d07863bd81e31d3a46ac6d891ad000a15c48b08eb90cb23aec75b84711d4a00ec0f08e972166421c75a87a10e4e1dcc1c6878d07f244f475951638b62175a0f0c77b03c63a748d58db1000a196475b84711d4a00ec8d6917903c145860f18e9d22c61dea0f1c77b000a19ac33382e71d5e3adc8d684711d4a326474b91a903c6460c6d84c99800a19ac64c8eae8ef737ac8cf80050ef60ee41d791611d5d1dee6f58005234e3a5c3bd85450a8e3adc23b8ea4a34f099c00291a71d3a17f475c86590cbe3adc23a8eaea34f001433591a91d5d186e2b0861a9ffb0d847fe519b83d601b40d090bf0b12091412491a683c3099c2fe8eb903d601b40d080050ae20e9489584831bd60b040f081db0b12466c75a51ad800a15142a38eb708e23a922fec06d03d617f23bdd0b51d7200142b8877a8df71c6c37d51ab84ce001403584751d6e196475c82c5092641828d4c0050cce11d475b4c998cc23ae42c584931931469e0f0916985760c828a3c005203e3ad40cc8571047a073437d871b0e7245a2837c5870c991dee8598eb50b0e1dec38d86fb228d1dee00285710ef641ba859c1992165468e8b18eb8a16708f430690b2a16342c42ca51a1808a0f6416b519b847204cc0ba80d51aba463c21787352242032a83ac4e520e9460e01d90630de941560d082cd20a945de8a18594a0df41bc2ca516d855a122c55245fd834217f28afc547071d073e0cc81cea2ab0b14328513b8332463c120915499330b3400286670ca6187c75b4267993244ec1335139890e0e92898c19922711cc62b9915c8d87151c2b6860d0b29099e7578c9900b600141de857122da099c74b915f1d3a1b0c24183a50e6e1cc43ad87a10df21afc0f182a705fa44c46f584931d72196475b82991b6245c6016807a8d8732648b882671d2e1b0c64c5163858a458a361c05b000a0ef423986c31d4a1c16018807a8d87016c00283bd0ae21b0c35f875b0f421be484381e31d720a9c32842679932016c00283bd0ae245b40d0915f1d3a460c24183a50e6e1d6c38291771bd601cc16081e105fe076c2c4836704723ad430682668bfb162c2fe5183a2be3a7464c9177230637aa8afd15f193141be00286130c1a41bc75951998b1619328c9c5b309ad45b6002858f040245dc6f581fd22da32628c1c2c100e6460a8b6c05b000a0ef42b882c100e6460c24183a50e621e8435f916d1b6201ec0189160a30704d407a9170a2ef44c464c516b8ef2459e3ad86c300f544f62af85b10d0e175a877c6c521de1652758d0ef0d891e3630985948e5311a426b40c789160e9a002c0c70e52326403e80050752168c7584729800a0eec1d887291d5d1dfe3d1877e818f00141d48eb1018e1e3475783bb075a326475281f72267011404346d18f421b423c3c7970f0d1e3600283a91d6246443c64d13843a1534200913c8f1b001464c83b10e533a9423991708e2742bc13246f384720992063c0c71d3a3abc758916b000a0ea47588eaf075a445475246d5833245da2d6c041010d12762fb86fb0e361e32063c0c71d2e15fc03381991d3a3ac42d68c9922661c4c294852b0aae3acc24e8d5d0476073437a86f30dee1e8c3d087970e521bfc36a8d1322ce36c407a8041004e0224064842f20463ad28b3c55b1d4a1504714c03b0721344e714836904c2172c133449d9d621c4c2ab8eb30ab63a942958529018e16b464c91331d2e3a748b380f50082127401380dd0dea022468987a3006e087420086cb013d459e8c98e9c8e27031c8998e971d3a) (ReplayFast.packedGroup 6 0xdc045845707f244ec1c650db8782185c8928d45217e1dcc84b91210746018486d5085877e199c7e384711ede489c1e08617224a351401f90bf0eee1c0c8428ec70ace473c78081e703863a1c109836904d1473e1df86671f8e11c47b792270782185c8928d45239e436a842d227077e199c7e384711ede0f0430b90bf0eea416484284751bb1489e91385711f71489e1df83e30afe3c04912c1ef0b45032e0658e86a44700d410c9092a4430efc1f1860f1fd23f0a90fc3e3008607d416b521580c60aa40e75213877e151c8f4c5451ede11c47e351218852436e06e8d948a37159c0e243cb8672403a1dfc3cb23d2146c1df8ec700863eac61e81f50aba071419c91ed1e0215fc03390db075a0ecc7b78f93046e038407184531b2a3514807859f0476022c2c08fc3085e0324521912109461cd41d350db877e3b1c0fa80430a36436c6ca920b80d2021a86dcc3d077e3b1c8f68f0123d207d4021855d038a0ce428d823b21b63e4c071900f128d436e61e83bf1d8e47b478081f50aba146c7d584291d0e13fc86d860f0b3e16047e151ed83ea010c0369204a3d30efc7638fab23da47a2900c35d1fb147a61df8ec700863eac0e1855d0ace47a47dc5137a3d23eaa28dc3bf1d8e010c7d583a9010a146c9008f9301c2038c1f08d951a8a3ee404591370386159c8f451379ede351401b83bf1d8e010c109920b038a159c7e3913724261caa905c3bf1d8e3eac19c920b052a05aa900c51b010a01fc1df8ec700863eac61e843307ca48142ae8f01038a070c19c920124173cf40ae8e86a403146c7b783a9077e3b1c1bd82951f8e37642a8803b071e1c9c84b8eb71b2a03740b5451b87b60f2e7dc83bf1d8e3eac3328fc70cd60dec79e43bf9f560efc1e580e101ba3e4c6a2803504320ecc28d83db1f72152430b87570ae242d682c87750b29146e7d583cb01c23e4c1df80dd034e078c6a2821907663a1c27f8069008a0df490a880913b638840a88dd91d6608c21e5cd9507963e4c0718d450116086401a83bf07aa4804710806b008a3eac03090b51f7246fc1fc809f0d921b3c30086ef2126146c8ae920b010d42d63ab857107721b9c84b84ab07490f2e6ca83bf1f560f2c27f8e8687970184214921f1f560f2c7dc83b31fee482c4b843cb9f560f2c85a521f87520f6c7dc921d885242d290ac1131f56126c24383b313b103ce0458219006a01740cb80f30137026c00486c88997132c28943bf877e3884900d2011f55484e366809a877f3dbc7d59213242a351406e80e31b2a3a1c1df815d1e79486e01e8555071e0a0439786b50369486601e855520c50efe7b78fab1f260efc0358ff71e02091c0f583e5010d485601e85550432424c37586ef0d9a1cb490a838d07fa485e7c980e10136022c6ca5215875a3eaa909cfab008237640a88e86a423019c898c57f226148261e29208a41f017c11d85730da9089e11381bea41b3e4c7b7855b03c1482e0f78f00a3db07c40fa91eca4131554849903d071d481e30b8f92a40b16142ae9203a2ea077c0e28ffd038548060a28e86a3ff15a40e251fd86660dc48fdc317046547e62b481c2a3ef41640da51eda3da3ee28fac2db05aa0aa44ad51f38cce3f1a8f8c33b02dd47be30b9124a3db19ac79e51eb807a0e3a8e7c573239d47a63328fc6a3cf15fc033823d084e1e7a8f2c03b071546be2b883b507461cd484b874b0ee646ba8f1c24b0b12414a118c0f5046243da3cbc24b0f2d4496892907ea273019489c506b8b1641aa112c2250b6a024289ec03707fa112c3a487472086425c89e51e180c23ad411f918688bf09e422f51df841e14fa8eed14f1d69476e29685d685270a4c1b783009bd737ac0b7409181220842065c05d019547661af8376a3af408c84e51d586d2344a065c1770195474e2ab859ca3a30c440b84ff780be3fda8e7c5470c2e16543b991cd8c021cc2085c10b01fd41fe01b907ea397187c83751c9823a046c478503ba0760e228e3c11d074946be225859507f246ba8e2c1ef010d470e03681ef010e00fc07551c1861a0b628dfc045237b156c1cc51bb88e605b28dcc4cd0a2d1e8611d87a0a36f160c2d051b58b0216828d9c33502dd46c601d9136a35f15041cc51ad885225c28d5c30d02dd46a6520811f142516ae2c185aaa34f02d41cc51a3834216248ba802704ee03fa8cfd14f0749463e20f9183899a144a8bcc74b0e5545861cc856508f9455e27b8186a29716048a5514d87ea025a80ac3612029451e18d82d8a27b0e3428d83a2a2771cac366809ca24b40ec85f4411812610446ae5123a17e151c01d910da0c61dd287dc31102dd436e8568e96a19b15c41d1473180be1cc2860c573039942fe2a38594a16b15c430b83a3215b42b422650b380be08ec0e691230195423684f91a4a10f10a411d808b0afe1e8283fc3fd21191e7e3cf8e96a0ef15841cc506d8c2e1854761505b86ba40ca82ac0c9013a1b2c3695017814a009a7fbceb70afe08ec3cf4ebba0463fa275cd02520dd344e11d86d48f6b143426b47a98b02415a3d1c33b02e11e86064912303991e7e39c86fb03991e5e2c481de8f2b161c8ab478d8afa43023c4c58b21b51df602f91248ee315cc859476f8a861e323b6c57722751d96033914c851b16c414641e186fa07823b1c6091a251d6e02c915c8eb3))) (q (q (ReplayFast.packedGroup 6 0x3cf41239250a4c30efc9158ceca4af3dbc92ac55523d5105e310827a8493105c1df8ced019616241248dd924aa493c0a98f3ca4ab0efc67682491bb204ec710524f80e60b048ba4249a4ae105c1df8ced1b2a032c2c48055187a494403981df22ea092412282c1058e0c8479e829b1d8e00bc2a4807b0d82410c82c91eb2462493c7b7429b809a0a6c19f81bea4a30efc6768291852238828f9c38f1edd3f2e0268567053a071220bc3bf19da49447d592551ede105c0178ec703ca47cc79e4417877e33b41de85711b2a42ac2148f9307a23f2c2888457082e039292ac3bf19da0ef46ca80552449457e821915ea4a30efc67683bd0ae2365402a92510d7e425c89c8e2100e60e94241866b1e7a0b0483081551bb147ce23891f2a4a30efc676807b005e057c9288ec6a497152491152258062151c831c07b20c61b026aec0931ab93f1e2b883bd005e1524877421184220c827e1c3bf19da0ea41d892250b3d032e7e180cb1f72492c6a292551f8e3b1c916c5490ada183485a9222a3d3015403d4fc79f86032c7dc860d1f8e3eac91691290ef247a27e3d22d0d7e18047e183bf19da3f1c780924d80b244c27e3d24d245a44a43bc92551f86032c7dc856d217e16547b785410a8a19ac0288fc71e7a0a5c0f281c4a45b0efc676805b24aa0efc676924b2459497e015807aa3d349547e180cb1f7215b42ca90bf23d143be877807aa4bb00ac92dc07b0d82496682c9222a4af0efc1de8ceca4ab0efc67680cb077a3ee2925c0cb1f720efc67683bd2495494e1df807b19d949460f28f3ca49f11dc7e3524b9f86032c7dc856d077e33b402d924f215600a4018802d1ede37649258f930c1644ec8d7854507da11d47e3524f885e109c6ca80df1f2549360658fb90c1a3f0a925c0cb1f720efc676802f006200b47638f6f1bb215a40f083d1226f11dc89b513b8ada182c213913aa493156c1e981e081970efc67680cb07760ec47d58f6f08e649166ec9243877e483467640cb9f8615dc1df8ced00b6490c7b7855b01963c0411e91e7039a3e4c37c83d322520784916c07b00563512065d2431ede3f0c2bb83bf19da016c0658c3d00e2491c7639245005e48b47c9524780a21b42922c55b07a607846a283bf19da3b1c017807b0d8241640f18219244606bc49a855303da3f1c79e828108ee37620f0c04b03c1490e7e183bf19da016c018807b0d821afc821860122623c0492092371d8d49062c281e9247715742ce52378aaa0e3a902c55324451b460f4920481973f0c1df8ced1b2a08fc91b8f3d24821804368923b1e02091c710842f0195490691b8f3d247e0efc67680551f861afc364807b210e351404592411bb204ec7108577085e091c3d08f00a483421c6a283a9077e33b491a923f0ab6013c91e83991d8e0fe410c809ea47f0efc6768029005e00b47638dd9247b07cc2ae9239852a071291bc3bf19da48dc018802d1ede3764239815f1f5548de91c8d45077e33b47e18055246e1afc84b90871d6948ee2bc875aa4630a0c9185239877e33b47e1823f00aa00ac04592370d7e1b4421780c8a46f0efc676807b02be054c7d58dd908e648d61d88f6ea46715541c652318aa606d2917c577005648b621390aa9d0f056c7435087877e33b484383b100963dba915c1591d0d48a62ad83d70b41489e1548958a44b156c7b7522180f6485e86181cca42715742d0520d829a3a1a8e7c3dd0b45436e2c285a0a10f0efc67683a9076e0ec49065085877e33b4148c1411d0d089e1488226877f421c01f83bf210a3cf486d85710afe3ee478083e303ee46ee0368086a1b7421c01f83bf210a3cf486d8fb907c607dc07180dd010e0b5c7c98d951d0e01b4710842902ee42cc78050dba10e484c86d806d00d23c046ca87310c021dcc89080e31f25436e843803f210a3cf486d808703d6038c06e8f011f2636548bbc3b51fed436e1df83df07b23e4c86d8f6ea10f421c8428f3d03d63c048dd8e2100c607dc7dc857303e23b1c6a2803504321d5c373860122ba365482c8775242645da843d1bb1c4235148438f9301c23654743808b02ee473c0368f0123df15fc3be51cfa10e3e4c1df83df01c236548dd8e211a8a16b40438dd9008603cc76350879a8a0efc84391cf010e0ea41ec83e323de3dba8e7cd45008a010c7b78ec703c608648e7508780a601b40348f01210e36528ddcd45077e46ec8d08f6f242e0ea41ef83e31f2647be7dc857123dd485e6a283bf237646847b7803705ae010c76381e30432155491186eb0d9a485c8e7c43307fa109449b51bba10a3cf40f881f703d63b1c7dc8f010a9215cc91186e720b218043ba87311b2a45de0708f932243185c1da8594a10b0efc84283e30b4644847c9908503ea07bc7638f0122ee365406e8d4503c63a1c10c836923763dbc21283fd13920b9c17689ab13760d6c7ec51bba3760efa8bbd1211f264214913805f04763a1c1b486d52442156c7b783ab1fed44868bb8fc322423c0491380e301c235146ca808b00be10bc3d05177a2423c041df908507c6489c2c085a30b3607d407180e10a823b1c6a28d952446017c391915ca2430efc84283e3244942161df8fb90cce3f1c2388f6f075e3ee48428f9301c2448289dd177074544866ca8fb91f960efc8428f930a220f7c3338fc708e23dbc90980e31a8a) (ReplayFast.packedGroup 6 0x3faa947c5e70d2d4a360538026a51706e40fc41d18c860742944c4f32485438615a90e10d29100e1f78402a50f09b493dc32d24f51d063d28741086119b63208695184e19b2942c0d304994a0e7f18680a50318fc34a527f89e203140c0527d8ac6071293dc2890e161eac340527983720a8293bc33324a149d622e8496a4e702cc81c51fd816647f2552c63f0c822a92938c3ef086149be8c18420a4db179c2f28a2ca4d71ebc38d85009e030cfc780508783e2421a934c6410569499e1ab835911a5484e1b29212a4c70d6434a92619fb605fa92dc4ef07de1d1292cc5f50d2d407631f901ca4af14b42cd52538f6e40d67f190369faf085c1998f0098e326242fa894e8e8b1a5c3a28430842f40d410b4c43a0361a02613c6b90f71085e6388455042e1a6c6138abb155247cc1cd8abe984f085c34d91f318e2085c19b869b0d161a342af84530bb614b429a864f06a649442d88c27149227d45908a890bea0814277832b04da19046214c2798e2085c19b869b0d161a342af84530bb614b429a864f06a649442d8862508aa13ac3248c270e0e3f5c1cd8a7513ba28cc929832b04da0814621cc430e321a627ebc9ef150a0cac13682e1051204040b74c278c9213ac6388217066e1a6c345868d0abe114c2ed852d0a6a193c1a9925108aa16cc33a87b30d32494c613839b1489309e32484eb06a61ecc34c85f513de2a14102832b04da12a428e8c270a163f5a929caff0bea28ca928c35d06ed3f5e28a89fd88ce135a10bcc7108a627f47eb8ab3162629fc58f84ef042d48fe08091b2842f0d4c195826d05c2189c92187b70e123f8c14386810cfe130c10b86a89faf31c491f8fd7158e2a4413684ef06a60cd40b880df24861ee417086410e220ad40899157023224ba922c6490d293f5e4fe923f0b9a13741f78433066a3f5c0b8524386a6190434a523f98e22aec4fe8b27150a09b419a816f02020b7c26e832b20f61eac313870b051147ce27a91f2a427035487e51f3896614524fecc7108a6279c4e189ef13fa26cc26e84ef06a6190480e903683bb16140ee4c7186b631c42889044a10f010c0434c7186b631c481947558eaa1ef2638c45508a63eac34d843306de31c478084b115ee2bfc4ee8b0d02e213742e683ef1faf026479e907a98e33eac1b78f0118e13ee63d586b90ce531c622a845318e23eac1b782f50d36351421985dd02e2026407191111f7224fc4c0899509ba173483d8cd70f5a1cfc4bb83c9080d3ee67d08ebd043624fa7d5c35b20893dbe1fb84d69e7b1eb439f84089e0302cc0b84ec7845a3a1e10585d69c4311f423c8dd9809e41da6a2c35b05e23f5a676c04d037d31c61ad8455082240ca61ec1130c6e0b4a3b2c1d30499104617a85a2877f15740e0429b818a253a148c05b00ce019463842498aaa488a104c55d0307010c0e140cb8ab2156c7b64029877e33b414880cb0492388435f8601248a1b0482192431bb201bc3b2829b041200a47dc83bf19da30f492d8d45011e036c0c1925708224422710c29b0052484a3b2ce87019630ec2c085410b350a6e0658c3b0b020efc9308cec84130a6c7634029849230ec10483bf19da00a40178031005a00ac91f8ec71ede37646a28f3d033e07a41be8473011e421c7808fab0eca38847f3c06f1fcd3a1e61d91f307ae3a1c7d552459f720924065823904963c0491bc57f0399484e7dc9252a40f42a41d251f385363b1c7b783bf19da00c42aa83a91f72418a14dc3bf19da30ec10481f3053544de1d492369f730efc02d8cec98770efc676805b187509ee07b827a98770efc6768c3b006200b47b78dd91f7211cc89b4c3b877e33b47dc83bd0ae2494c35f8601212e30ec1d251e380e2478a61dc48318763b1c10483bf19da47cc9038e212426079414d52139e02469415390612489481e10483bf19da051c08e8f3d234a079478051f3849201c40378f011c4204748d24c3b9f7230ec6a283bf19da016c7e1c3bd1f2700bc85b924a98770efc676805b1f72092406f92071f8d082661d92131f26032c12487971e0215fc7e183bf19da0824763802f00b201ec36086bf208641643009093039a096c7e38fb907ae47ca61dd213019609243cb8f010afe3f0c1df8ced04123b1c017805918763eac03d86c10d7e41643009097212606d48d281cd22720cac136834f040a0c2c388923585c20ad2909c2091d8e15247dc80cb0a8242727c9cf930b463ee27c9c2091d8e152491a92131f2548d67e1922b8c2e25da909cfc3077e33b41048ec7005e032c12487971e02016403d80df0d8249646a24fc3877e33b41de8fb9019616047e1520d8b02484a852c04901dd421624182a7214908261df8ced04120a6e9158f3c84130efc6768209052a48346ec4209a10a38849229235033e092402680f5053607140df8529004e08240478232a46b0efc676824900de0a426cac56907a207823cbc0710f2d092691a83bf19da365402a92631ede00c403d86bf0c0209249288f00a46b0efc676923524c7498c74384731f553a1e1df8e8719d9498e6ec92631f72092478083bf19da00b46ca926580aa1cc437c9129077a01ea931c3bf19da00b41248f011b2a015406585810afe457437c912900f649861db83b11f26445c7b751678df20ea48b352518afe457291ec04d247909261248fb924c2)) (q (ReplayFast.packedGroup 6 0x1d061f78693042e425421c85cb1ffd0a1e10b8f01138e298419586250d2606449618741016a2b24436828715a61a1475992950f490a1e43682170d261d0405a8ac914c20bb478092c50c4a21ac4e390d70202425456585cb09e60cac1f78feb087217943db87bb000a1c2435d8793050e06a40d58289086218642d7827104de01842b880c10d6121b610b86930e8202d456480ad014a02645308f01258a271c19586250866038c84a8acb0b960fbc79e8ad3068621bc43690e9004e17947f5825b0f7628743c989630c3207542c781fc9e7b137479e86848e83085c53082ed1e02271c19586250d2621bc4368191258640e40b8816d15a60c3418881010212043c5848453212a2b243a084dd12c6287493d928504da009c54980cf0ec92c2656584f101d63acc05e8acd02364a4c1ac8b08a58b0954056804d02d91d06219845315922b2c34284f107de03142f48740a587063c567528586220c340ea928484ab159c0e3425184aa0c5c12852bd89b249ac83d529389da4a4a952c4011e3149b607d824ea47f15740e351cd8d3e1452870c0b52071435e1a1816e9fff102439dd2910e753fbe05a816c9fdb0d741274f3989b640da70fc46301fd385619b868c98770cdc34d8376823f13cc1ac8649023d295670d81771b1d220e1ac8fec84ff1a741bc426786aa3fba10bc6931e02085c0c88335247e40fc13385bd254209fc4ea85c713be1e5634d868c84ff0cd42e485cb1ffe1a6c57c4267866a3c043498217032248fc0b7903f09e60d6495092a50d36177444184a10a223ce41ae837105b6295413386971c3e1ee43de87110d721b9413f858f1c2a0bd48e6864102320ae461d818100be1e5213fc2db24da19c2133c60f0bca0b6c2ee84f306b218347c285a3082248f417b81f7239a099c870866d04fe29c252ac2db0f4a1eac3d986b90d2e1a54320860f0c1a19cc7c285a308220bdc555862714a93ce64418f010d26085c0c8923f066a40fc0b792a1254a1a6c27983591e72179c4cc8a3514560cbc26e86830f4a1ecc34a863f096628ba79ccf010d26085c0c8923f066a40fc0b792a1254a220c28685110d36177427983590d2e1edc7f18e1f257a3ce486b8f1ea57b4af42fd86790b6e1ca295ec5dd0b0e00a4936c641239a0bd470a50d786e2185c79885811fd2149486b4f3985ce0dc41ad91cc9c2b25e44b78e151269387e10b8f010d2606441ac84f30d2e1ee435c87b71fc60cd491f903f02de4a8495288830a22128434d85dd1f1e49b479c8159028633a470f806b20a20d6c1b8526d8bba0b6c30b8fb50ce2104432091cd955626e45508e15865e2e9e26e868291074a8478082170d26064491f8335207e05bc952869b0bba02940238e1502ba05140ad84ab110649b42ff8f391c3e33a4035808705ea4142441c69b066a05bc81f84f306b20d741b888830d2e1ef43728181017a473481290231fd22e9c126820f0bf2161c014865b0cbe3edc14c8634974f4af45d3919b18f5473670f92bd04a9220e052816f008e178c2f28883110a2bec87485a51d66009c95f91cc9c2b4b0c610835d20260dc470a8fa70c1a183c7d08f7b0b4607b48e6c0df04a938566108047204635747f483991f423d5c30b8f7b0a1e037c071900109ae362466b80f902ee015401880271c2a01ec03986bf239a3bca961d26d0bfe3e9a952d25124da17fc7e285dd0d164a940718cf108ea056c7d8523f866a276c91f825b14620d747ec8974a1c313cc1ac86410232438291fc4f306b229cc176923f154e190408c826d21c14b06320826d0e321a5295fc1d503ae0bf295ec2c100e6414295dc4ab256318fc24652ab8cde309c34a411f823e4a7e34c8b099fb6060210bcf010d262c2419a816f253e1a6c345821725494a7e95089dd1fae2bdc58685cd09ba2c34197835909e61a0c3d287b30d2a18fc933ceb316092c260c88b08a47f0d6c1b882f512e93fc605e8ff09fff16f42e485cb0d1a02d457c41c18ac60702185c71106151a4e349891091cb0d6c81946939e0222fc94f8913255623f43498fff24ce23927ffc2db0b920cbc313867f0f561c2c45782f511e248fc7ff526785ee22ba469c10102d51a4e94f89131e0222fc2e4832f255623f4469837106ba0d6c47886930f6e3f8c95886828d27190434948d3a5560cd447e469391a6499c2f38692a573074c12752b189ba05c405a890aa11f189c847529fa55623f478088bf066e4a7c19585a511c94a7e958929ea56f159c2b1868ea5634aac47e92a1816a40fa94fd2ab12164a843db92b1121e23f434d8337253e23c41a9864106ee0d7446986930bea2432958d2a10ebe13642728911095e111428052a19e0222fc95a92ab11fa1cf4950869b121e244426c85cb088a4ac2950d2ab11fa0cdc34592ab11fa0cdc95052b5813240e2950c6250e124aac47e837905b605bc080829911ca0a2413692a08d0b173426e8684a5670d0c346430989ba41ea143c309042a0a1a958c40907de2432957c30505114ab61f78408a5573c0445f825f12214aa627a8516a54f157c89a52a588ea146280ed01d20f51ac6358874ea50313ac94052a3869a1a52950c8f1253f0d6c1bb529d8c4e4a1a3aac75509194a6e17a8370a5331d743d9929789ca490a94acacd09da1ecc949c35925014a36057928ca5231ecc7f5c4f106b2) (q (ReplayFast.packedGroup 6 0x4e6a9f0c10121ad4f7e3de86e526b14f269e482a0a7bb158c81853db80de04ba263c4c709194f661fd9232a7af134c23d53d58532435a9e9c6a50d194f4686b82990d1d1d162778744a79f0ce414e93cd845605ca7f9c72506e50d3e1a78ff2a79714c429b85f886eb0d7c1ba53c9862a0dd29cfc63702264e7a9dbc583276e193a0b1c1630dc14e761ac84f3273a220a9e3c5e51d194f1631f8abca75b0d649d653c3a62a2a6a0b1c6d902c54f060c4806f03154efe3d287b324894ef62fa8e8aa777160c32753b98b06194c9dbc5270b394ed62fa8b22a76701ac09a53b18e220ada9d6c207049a40b405e85e3275a4c8a9d7c06d22e9439e10081fb00da439a9d6cfdb11054eae08c82b4a75313cc84053a786521a029d2c1b903c54e8e3528e4ea4b313bc92c53a1a6ee1efa9cfd363273b3f6c0be539ba6c630f40be5399834a4e129afc34d26bd3fc64418ff126454e5e33c820b06414d7e3d287b11ff74d7c9bb40d984ea3fea06bc0d901ad4aee1c992baa72b041c0868026a7271ddc2ca539186960bbc98b9358a1db0cec876538f9fc205fa9c6c31b0622477a06bc0d7004d4e2e0c4900302694e2655e811b11ed1b6e36d8720a70f17244f2538584ea009a9c1d32705494e060ea80d904a1477e80991df06414dfe0389174a6fb06e40fe4d539aa6356c32f8d50a6f74c5c840537980da076a9bbc6bd06d54dd6177836a974f171c5d35373840e08ba336c3530cd944f61d5913c85730ebc15c533f876a4cfa98ec57326394bfe1dd92fea41300f4904513b876a44ea890c571224144961e09124a51f0d5c94753418aa64d024b1c0d312c518c621b863082f713b40bd526389e6498a93cc33924f1457602f915ca6c713cc9b1524586a64912919c03d246548de03392368197155c065537180d643da342c32f0d0941ae249906a844f0124113512b80ca44aa9b7c35f21f94d3e21786090aee08fc2d485f6882f158c9a7428f851e105a8fcc05123f11e5619b8794841307d410451bf87b646fa752c0511d494db61ac8fdf0f6613cc9b1817d0c6e044c24c536b89b21114282536982de05c4047904ca6cf043c0b95365847e220a9b1c3590d294d860e990f8a48b13ac922535f89e63f7c3d9817d055a1a529aec4e50a054d6e5ae84d6a6b313b408d817ca6af140c9aad0710d291d961b08764a6a7062c10b535186360c3c0dc822e8bab1754346534f809208ac0e3440f881e135a8bdc55f25e10ae62b880310a8e12ac8bd42b785720c1415b534d9d5e062220bc0f7082d430602c90c0a697158c11481c2a69301ac8305347896212bc2558b02a68b1a1c9a1c5110d394d0614281b4a67f019c89d50b1a162073299ec4150bad4cee03780daa67312144c253358aaa4cd23cfc0670f3d4cd601e93348edb019c3b652f58afe019c30092f4a66f00f42aa9092a66b0e3481e9092a5db0f4c97653338aee4caa998c1ed23a54c0e21393028f3f15fc3cf532f8472441a996c57f0eb54cae21790aaa08f411c3415329882a08da993c0490ac608ac0e15325848210bc8d4d1a911ad430e86181caa16f42dc849532389e605fa990c00b01b54c7e8bc838ca63b150c2ca531b80e2036a98ccc99262f3f841b5521d876a487298ac4f325123f6c8405313a4964b6696c8264a45f0edc9174713847a1c4c8985311843a184c132530f8c1a2222984c03d0aaa4c24124530d885e20ca3d0c05f0f414b9e2b0804507aa4b9a985c3e10b454c2681e838ca16b492c2a490b4800f109c1fe8006a2cb16c48b24007875600dc225913d0e92001c365809ea60f16142ce5305845a1772948c1f3239d412e82585d89fa73f4c948875ca60715dc85552578aae495c2ed508ba116027a980c72322614bfe02d90a905954bf611c870304c14bde2b092f69f8f016c7e352fb80ce1dc28f0c08b085e478297cc58720ad46260309188a5ef105489a52f5a19e0732979c05b07494bc62d890c4a5df0df41f552ed8ac24b9a975c2c30c9d06f60de822ca5d315841e892e7882a0e62972c52d0bbd148635a8520a5c7156c1eb90daa5bf153c309857107724b7a970c08b013d4b7e85a81b2a1df016c3098543077a15c487752dd8a22115a96dc581222d1b1e363807aa5b3416438052d789ce1d0296ac58503bd417611e905ca5a7430c03d52d186960daa967d0b50ead05ee08d817aa59b044417c52cb8ac2157c23c52c98346068412652c7812a023c26b92c5862605c2961d039008e435a094c1230252009a95dc45d096a11ea94ac20d04a542561be837f083918c626c92ac8c5b18b4318853ea03b139494b90710a0504ae1b184f902560622584c363024e0612436c6dd0a0d1d060bf86bb8dba140a349cf4907623322143c5310a6643a401342178d26063c10b869303224b0c1438ac908a602d4584443188e6107a143c287042e1a4c78089c703224b0c1ac84f3086221ac56984dd23e6407456644318d26085c2798359050e3c044e3909510da0d0c81c868f0132186c94a8acb07de10e43a090210bca12fc3dc87bb0ea61aec23c843108ba05dc95d8acca52b085c349819125863c044e3909510da40e4052828706861a3c86b867507f21434394907b8b660fda7ffc1d30601258e03e80ec90db0d6456984dd20f61e943d99021159521ae1a1868a850f0a1c2d2c33b0b49) (ReplayFast.packedGroup 6 0x30dc62094ed181211c43358c22a9db151c33591211846305c9a28c48a9d715c430686c30b2a150c2a294e529be2fb45ed8c070cd6479c6018c0f268a3002a72c60d29ca479c11e94e90cd6539c1ec8a32a9d32fd49738beea9cf30849738c10a9cb2f645f3866b08e22f7a3cfc23d0f3d538e84b86010e623ad45f254e1980a0ec45a154df8a8e1514605531f87f6153498f844ea9bb15fc8ae8723266d4b2e19b92caa9b7019c85854d98436424aa6bc3af07723492a6ac05f047642c268ac21b1a29534e2b28fe4a69b0b049a654d18b0216240fe40c780ca031a858c573216152861a684db2941533e2f39074a99b0cbc2e49046a997062410b54c989ee0d7c0c454c7806215341c741b78072154c0db5411852e5042a62c06b0b59530e8ae92e129831b3437b50af854e4692131c067047a44c48578262a97f02d421254bd854e18048d254bb805e01eaa5cc05900f543262bf90c8a96f07d4993503d807a40f2806c391201a0662a5ac39b15c952ce1418f4ea96332b4a57c14518e552b6273850520e24d8a9aac4e526a952ae0028f9d05063c927f9c3331fe552a605b81e2a94f00f4918903da07a0e429e4c331279125062e58940a94b12bc28354a382320d4435d52cb8d361a2a7f2c4b31fc9464e96585d70cf2464aa10c26d28415286194935d26ae1d7c3b38fe30d7a4e9c32e836a8f3b1e749d3549f86d6102c283549d89fa1a92a4dc507081650aaa4cd0710a0d508e19294228e33081438c928ea92f13842528502a92b01c496a418186b20602a49c35726ad0ae602d82b8a43b018490e5489831e52221bac33506e949661ab9258a68300e49a05491805e0012960c353258147d608991f4846301bc118478d80ce1e32823c4db208d51f614a91f0a7330cec9ca939905490e561ca947d004d523e1a98a0ca0e7139483985028f9f06443e7548d9dea359c11e8d8aa6bf4d7c184548b88e20a8aa44c34b26b1521e86b829d290513a62748494a79b0ce414a93cca90b51ec65c83af19a91346268847ca9070cf43475355a6aa1412a40c4e525450a8618a830d0541340e2008d02a8ff0d3483a547d88c2042aa39c23d28e551ee1de83b11ea951e61de83af197151de1ac92d6a8eb15642ae82a0a8e715e436a547185ee1a82a37d0410d013b566fb8f2d055e3b529abc4e526ad519e0cf946684eb02c4013410b84ea042aa36c52b0a72177a0c1c56303054b9629192e4a8d704cc07f5469810a03b2a33c1a103f151967bc83bd198d518e20089d48d77139c35d817ca8c3136c26c891ca8bf136c26c8adca70b0cec80993850641517611f823b1c793bd611f823b1de9516e05a8170a8b33f8c184545789ce0d2c36ec5050dba05fa3efc02b21dd1f5698b817e8f8b1f543e283090fbd1d06273834b0e81515625786709e7b17341978f3c9fe31ecc7ef820706c23fc2a01c18f280512362469036a54f21ac95392b2a8a708cc026927ca8a341f4345544fa51e406c5d3544da0361a0a9efc62527bd4e26136944485774444676816a82f70c8415d824c82c705ec255811b02c5249e4939388a063155c81846f18ace18d230fc61f0c6a148c378544b8ac6071a16ec2dd151d4d9e0d28023003204c416c4c27984e19c20bcc11902f102e619f80b926cd4e6e1b0939aa8031724a0053e1a7c20a22a24c3290d0550667a28f432282187ca0c5447a7521b843889442a88b081419586a8a88719049d5544189ba40daa00c6270cfd4eae13682df27554f7e0808288a73f0d649ef9280a6c30d840e9835909e64d849cf82d0a70f40c42d890dca3b30cd48ec45d58baa2c744fd85cb165917562ea85c7270d1756a0089f886830d042ea543f845a16c4a1ec5630bad440e23d910308f918863108634a8070d64a0153ad83a60d849d6543b83a64fce1b0902c9fab0d347ea50e386a64fcc324811d21c550e629985390bf150de7ef87b31fe149de34e9276a86b0c94a15529b86b64a6a9f9c4eb27e50b7616e8ac4a8670cb45d35431833e06840fd53b5a76a2934a17c5e514854ed62f393b4a8430474a10542d86660ddaa15c34d284550a638e87b32501509e3d9928ea02b074c80a542586c2074c17a94250dca1ef49b188830c6e178c936542585ea0d64279932302fa02f408982b1a84a1d920bcc3510e1a3f7c1588179039202f4126542586364d82a11c2eb06d550861a9864921c64912825c55f2095507e2f18690a83b15740e2539b9fbe1ecc9cd831b1fe114be2ac859d0a5e18d2a0dc55d03c53fc61ac8ff0856b09b43db87b90e121c4435c8289056a04fc33754198a4618d2a0bd2532511505602891fea827156431a54118092146aa07c38106fa11e29e2c641278950361a69020a81713cc1ac817ca8130cf4319868ea6470d6499154078846134423f540585ce0bbc54d540386d63f849d454018b9a2c6a246c4bf091902ae10680ab2299249e08e8119124d4ffe2f180bd04a14ff629a852d0ca54fee1c9847aa7f3157c2ec526191060d642799260a7ef4c544e053f58ac617629f9c6490d311d0e33c8742a1f3090c87c53f188ba12d41c98478a7df155c2ce93ed8a5a1762093c1270242009a9f5d3e700e609329f4c45d02694f9e129824d0b1245d29ead3d510d54f9631990eca7c71b8436c8160912322444498026a73713cc1ac8fdf0f66))))) (q (q (q (ReplayFast.packedGroup 6 0x5ca84dcd9525d208ca41dcbe100b230bc9699130855b182438940c7818e2d740ff40c7818e54145ae831306320c7415685830b2e0b4441d912f06e6426a5cfc63f189d20eea7483bb076e44bc028831f06260c746158c1d08e611c49769249054608cc75242ad833e157406395050cf219dca7f853f055a0ec45cf883b2a2a545aa8cc64110ad545e8978beaaa2b0aac5d0c63f074d20ee18f831917d24f2c127883b18892e7e15683b10cee0c4c18c86750c9a193c24182a7074e312c5f543a7a11a4322156d12f181d031e5cf9505018e2d740cf8b430aba0e9ca7f82ac874f2ce42bf8067063e0c6418e85830b020b445a5824f168e434c155823d0df22864a798737090617941d342ad967219e433b853f055a2d2c4138ba1210b124c32648278afe019c33b864d210a193a156cb390cf20c6418e863705a2209c156551382be054c5c65511805600b45a7550f8b0e2d1aa80c6592a0211c45fc5505a25e2ffaa7cc675268654023cfc23d0f3e45b62f28a32907708f43cf85e51075209e18f83190bc608f41278641104d2e7e5ae858f03fd221e200838c855b17e45a34291983e0ef45a040c7863a0c641678b5d099e134c0ff8b95110e15ac2cb8581093e031c8978c4e818f0a4418f8319049e0c741678b9f018e53a4156916d17390ab61558759155253cc2f38ba8818f0c7c18c824f018e2e745f282ad091653cc2f38abe818f434c15586f90e6e031c5d4823d29e718fc50a40c78556122c0638abf027a198c2f28b9308e6308a5cfc31f0632093c18e82cf17b22e7c5fb82af09165412a74d12f1757303c1d88b4c910f067c18e8319059e2d740ff855d172a19e433b94ff0a7e133c269849f063a0c641678bab110e53a4a798b4b07623032a79c85f05560abc5cf54e996720ec45ed4bab863a0c6416783a9175644bc5f584cf09a6127c62782ab10bf18fc42f512f86260c64867c67518970dc434f4bab97b22e7c3ac8bfc910f133c269849f063a0c641678857110e19245fe8be905522eb25d0cba116820ec46014ba1875a0eec59e4b958cee4eea5aec1e703e2433c8978b5d18962e5418e8319059e133c26984970ca12e560218313063a2e842b4847108e60a8c0e38ba108e611c41d4831f06260ed45ca94e917de16f490a4b958cce2e5409e8baa97430ebc5d08bed0cce302c09e94ef88ea2e22625d12f219e07c4a778c4b075e53e2625c47129e62ff43338c4aa9e71984a795505847a2852a7ccc0d0cc22fb28a2cbff0cc2313a5aed12f219e07c40f384cf09a64514a82856929fe53e45ae8494aa170ee45dc54f9a28a5414249847329f154160358319063a53aca8484932a0a0b4482883af17da2e240a78bb4a28b0c6418e914505a24d24a77813329f25414a84c3b5075e3002a82c4cf063203840c554f98752010c18f8313063a15a41cc84710546071c05b82330b7a4b9c1da8c1b0cc253a2a77c3b929c753bc5f85145a28a53aca7194fea9d70ebc1dc8c02a9c7148c5aec587063e0c6412783a906260ebc1dc83b517be2fc46088c23180608f497381e129ce0dc45dc823316ba0da410e8996a28b0ea433b83af076a19340218313063a148c2c384bb228a54245ee8c171802183423884730e260a8c10981c6a28b14440708453228a08dc5ed8bed16e62ed41b4920ea42b078411951458c1a3122897c1f103ea0c4c18c83710cea1a7c61a50cfa25e07d4a75860103e22fcc0f38be1219e2e94a8291a4a19f19e40319215055244c42b581cb219e30ba897d4eb212e18040f881e706320c74a7c82cf29c644bc5cf9145175a0aac8d2514580ce48dc86491310472120c8a28ba8a25f15cc33c8063242a44bc0e6913117ee2ff411c94faa9c7079c18e831903e253e416794eb212e19dc5ce857100ca44ac1d283a317d2120c32b858729c553e62b894eb0c02542ca7c81cf2a0b0a9ca82550d8c924322a82d4eb212e0c4c8648483269205baa7cd50b03ce53ac84b83a50746120ca71950529f1538ea718be516e2109c0708bdca9f3079c0f894f8aa17019c0f381f10086067ca87806116e2542c189831906e254341b48085042e21bc0668126aa1f01845b8950b06260c641b8950d06d201ac0ae814f17be2e149a49051096a21bc0668128aa1b019c5d9550b80ce2f62a84c06717b9541e9a98bb2aa03198432f8bf0a9d71dcc0f881e703ea0c6418e94eb17e62f8403395010c6e1d6486982d1174a1be439b90c909064d245c78bf3029e2eeaa80c1f503ce07c43b994eb17c215fc0338c332a02073437c87372192120ca8395058b0e5412a83cbe1185e1db48f38b7901c2304aa82c6770c99540e291864caa0307d461981e717c219e411c823d29f630baa7fc6790cee067c1be85690a7d53de61b86c3180d53c63b78667187153ae33c94eb29e215c42ff823929fe540481794f6aa0319dc91b86f90e6e432424195010cc241bc60655018cce1dbc2a3866b2242198475c80291852306c6279345189553fe2b886790cea2fb42a390bf2242184c8118bef17fe2fd4a7ec69d08a6175aa7dc5870bf553c633c8677033e0df42b4853f0b0e53c2a7ccbd929ef19845f454f1a9e253d6335865f17f953c6a788bf117fa11c4a79c65917f153c633394eda9da53be3308c28a9db11c43308c4aa9d70c7c18c824f0ae253ac5fb876f0cce) (ReplayFast.packedGroup 6 0x8da8ccc3bd075e2cf215dc0bb018e0c4c0b7811105752ea61da83bd167d2dae97292c517525424035806d00d2006c06386790cee067c8cc82090aba084c5b5853e97534b1497280c723f215a4a7f821300d201b40358b6b86320c7c12685ff07524bdc8d48b9d17462dac5d484290c1e08ec52251a986320c7c12685ff23522f745b88be50852183c11f8a44a353133c2ff8319031a46a45ba8b7d267b183c98ec23d084e29128d4c5ff099e0c6418e84d304764c746178c170b0610a416c849f23514c7611d84cf09a610bc46b8a450236183c5208c13236e127a97bc3b516ea2f7402f8c16a5db031c82f91f8a58b038c96252e580860ea40638086a33330141d58c12a2e3038c0708096837f031c18f8313037e07142b18232a25f198432c8bed1076302a620cc450cb2310288dcb4108e22d2632c8b4896ef304461180e116ee2f7c02fc60d00be1c4a853c6fb0331426e11f89a297fb2fe43328bf096bb2fcc5f68b870c22448a0e5cbed180a199c60540c783962d7406381e5225e2d32598c5890cf210a4301824b16612e96239948a97030c4c18c851106e21952378c67921790a7685383a08397031c0f481e503962fcc33b84cf09a60a74618865d18660b2c3c48493028e2e9214ec0c703d207945f986770cea1bc414e8153171d072e06381cb29fe162c5c086670cd653b25c0c0c7039653fc2c581e52a022ff20e5c0c703ca54140e580c703ca426c5c0912f18992e06063911b053a2e0289cc6c120d7410c8754b818572054c0a38b8d170241ac3308b96a23719dc33a86f0a137072c605815f02a653bc6014be78cee162c16686568397031c0f281ca859719dc8cc41cb8cce5412063cb5d03960b2c59c80c717b60ae45ef909b0eea410c5f3509b8a8e19d48908bdd26862faa5f3c2cb03962d7459c80c721d62f6a063d4ff00a22d741658b39018e072c0f9805b0fbe2f7c5f383ed17ba185c8d7842717ca161c32f8be897cf0b2c06381cb16ba2ce43ef8bdf213600b45c284770cca2f9a84dc2cb018e072c5ae8b390fbe2f7ca7f81f30cee19d48778be3082a19949728be726fa1bc23efc56921362f741e881e126522d543ef8be2a13720ec5f38545077a016c8908779225201ec016847317092cce20b80ee8eb70ebc8d842cb8eb61dcc3008b5d018e0b2c0e5883b169219645a5909b054e0b1488d8b32a13719dc80f9211168d1d6e5ae80c70596072c2b986750eb62cf42b48b5b10762d242a286650b2a2d045a683b5167e1444a38909a96b719e433a86170c262cfc99e8b448eb72d7406382cb03961d6c5a4865916962d341d786770cea1b0c5a3869f05ea407a3adc83b018d0b2e063883b03960b2c3008773077a2d6c3ad86f92252016492f86790cea537c89c865916ca45c461c513983960b2c3008773077a01640638b5b0ee21d6c37c912924be1cdc864848322724bb4328858705e653dc20b8b62a5db19e433a802916ce45c611593f4a27319e42fc882718892d6e06381cb05961be489486010ee60ef441d87372192120c02c925f0eb62d6c3328b6525da44e25adc1cb09aa133c269917116b6308420b935aa2e353fc0e580c703e60bcc0dc92ed0ca2151432c858d224200a497b8c1a96b7426c5ad91210a8a2d9489cc41718712d6e60a841716b543ae2a383c917910b2e0e583bd0595426e752905f80a20c7c189909a8597031c33b867521d6072c16594df00b244c42b981cf054e430411c905f0cb244e40188b93a9722e4c36051398cee303480f8c08a0bf17fc6204b93a0862f2241dc6770cea43aa165c059039615cc0639131059644e460b861710760a5c14a8c41172615140168eb18b2a3ac4a5c483b80b244c43988b7d0ae6073c153883b188a454492f8b63082e30dc98e8773212e432408e8ba900de417a8a8c6bf212e4544864483b80b244c433b86750cb220ea82fc059082e023c61b905f263a03d43bc8b93225245c2976c5690cf219d414b81b918722d9420d85dea27344e40e552d386ce0bea875c2970de10b2e0e5873100b244c416587792252497c8759139a1724302875cb7d1b2b037c5b142cb80b244c4a7f856900a2072c06381f316ba19e433b86750eb60b2c2c38c3725d2105461185df0cca4df441dc6f118811d6e309931c859753fc86082390bfe16320e5c0c703e62d740cf8b4317c24b4c976883b22720df402894ff0ad6161c6198759174a0b2c37c875b16f243ac0e542cb80b244a439b925f05962d7c6ca8c1ea273031c0f98b5d16863014018883b25a62f840e586f9225252e20e5c059039630cc2be81cf2a1a1b1639c86c52971072e33c86770b0e407c30182a70472072a41dd2ed25a6031c0f98b5d16862f8402c8c2f22621be4894883b180a00c4a5c483b97c2016461791310df244a492f8b5f00921cdc2bc819f06fa365460f8e97085e44e45bc8ba521d620ea976d2d3018e07cc5ae8b4317c2016460992ed185e44c430786f90e2644a4109807b006200b46028b8f052a3a92976c0c703e6304c9698be125da07cc5ae951529fe209ca748c32aa2b07cc5ae8b431826067c298858718661d645d294e900a21e34875c06f005600b45af90eb171d53a65a18c13180a00c43c652ed97c23fdc5bc52d3818e07cc5ae94e10752031c0f98b5d16860c4c2b483bb076e307c609847303c2)) (q (ReplayFast.packedGroup 6 0x2641c680c70716159c5c48fcb009a06fc14a81ca871b0e2c3ad8b6b0cf219d42ae838d0bae301a2b3c38b018e0c4c0808567180e4c9c0b945678eb60e2c60082bb018e0e34602861112ee0e2c1c68c050ae20aec3ad8c0107d216fc29185670c8a3034379882717b51bce6058c05020217f43338b5c8c8b0e2c1c694f68b7f0e341c58c050b7e44bc60645bf87160e3460285430eb6300433c8677033e16fc29f858b0b0e2f6c99f8c088b7f1d6c1c6838b180a300430880c70ff10e361c5875b16d6031c33c86770cea067c2ae838d181a160c29f87fb0fe2171c3fc438d818e0aec1c5855d260e190431f83a717b50e2e3ad8b6b0576031c33c86770cea067c1c5803b0de61534322855d0ede0fec4c187f10fde0e3429f87270ad616042c189810c0e16fc62286390d551dbe322855d0de615341c5803b02021d6c15d80c70ede4f5c1c7883b0e4e2fbc84b8153167e010c1f182d7236e2e8c8958c1a8edf040485346458716040426986450ace11fa322c6f30a9a0e2c01d875b16d60aec06386790cee19d40cf876f18260fec4c187f10fde0e344c085bf0a7e1c9c303856b0c0230bc35590c50b0e2f84619864523491dbe2b886f307160aec30991228de71d6c5b586790cea1bcca1e8c148de70e2c08093d7071604043ad8b6b0576031c269847f0ace20ec379876f096a12cc4b78975086e25c23b7c2bb018e1dbc4ac863f12e612e44c584371309256631f897c8edf159c33c86750bae30b42d580288de719e433a85712246182c2eb8c3f17ea30dc34e86611d66472c014438b8eb62dac15d80c709a61dbc7e5847912da1bcc01b83fd12de1fc41c584b509721c9c821897d12fe18043ba863f169e2e2c4ac8571224a10fc4bd4b8b8cf219dc33a819f0aba14fc2c185d700512d3e15d8b4f172e256661982cb0ca242bc5f046f392da031c3b78fcb09a611e43ad8b6b057619d44ac8b8b0de60fec4b783890972410c3ba8b4f0d3a30d25a7c5710c2242fa379c0c71f9625645c582bb0cf22d3c91c82950a46158c6768c2d0426185c89087750eee410c381838f000244ec61b86f30c052d3e0638fcb16ca25645d69327169d2eb65fa866718592d960638c39264e2d925c5c5470aa230c24acc0c71f962e5c4ac8b8b17924c9c2a88c3892b348f42ae82bb018e133c18c831d09a60f8c90f85ad236e127c03482d312e606344ac91c90c922eb25e4c2bb018e2e2c9938b4500b600c48314b978aba0aec06386790cee19d40cf83fb12de1fc425a84b90a7e25f42c1863f0d3a313a4b6c0c70ede3f2c026875b063a25b4609923d21da50724b6c0c70ede3f2c3ad84d308f22dac5cb8c150ae2031c7e58c190aa20aec30985950eea410c5e48b3f12da0a547808cec92db2e5c0638fcb0576133c18c896d18260f8c90f94cb176d25b65f78c1506260c6433a857129e2184c3bb870306e22edc4b2c36912da25942e68268910f00dc4434b978cf219d4a1e4b8fa3ce30da5c5c55d0cf219d42eb8b60969f2d5c5b2866716bd1dbe3ad8b8b169e2dac15d80c709a611fc9eb8567172e1dbc5c74b4f818e0fec1fe8b91264e2d3a5cbc96f096a25f42d5863f172d1dbe33c86750ae21dbc5a791250c22175c5c8476f8a8e0aec063932717220fec81d876e97f319945fc475b8eb61284a38875b0942134c23c52eb81c605c25fcc66b17f1467e2428be8973b01b416080e117034f9c9bc475b8eb62e74a768b810cce2fc25c0d4ed173a1d6c8cf875b1701467e3338bfea14f134c23f4b9da9de1d6c15d80c7099e0c645ce8fcb25ca2ffc5cc8153169a0f7ca808b8da9962f0a3adcb8d10761d6c5ced2e518991d6e5c694e90eb64b946274b85a1de00a25b6c6770b164baa3adcb8d16da0aec33c867725ca5434a8285710eb61934327848309260a9c1618b8500ce545486485fb0e7208e48534b8597b62e145ce91b100ca467a3adcb8d25ca162c5f58587171a20ec15d8b6d25ca5434a829515054e1944241875b219154565c6883b25ca545c03382bb2a2a43343adc75b0e65545e3ad86f4aa2b019c5c6883b29be15c497282bb033254542ca87750eb7410c3ad55158bd23122a82cc05171e46c43938601212e54542b5858b0b0e2f84617806721923a5c24195050ca1545633b864d0c9e120c16190c917c1543615d80c724720a5429182fd0586209c5f54b8da9d22db415d80c70cee133c2698c1f180630a42b8883b184a54345c692390a46193486c864eaa1b19dc26984cf0f122f7c03391b10e4e180484b8e972192120c75c86511846541615385f5033153e6007800b058204d2382c05b0e0953de8978c04a9d353b4a7c94e90cb24b94a7b54e9a9d253b2a80c04307be0b5aa7ccb6d186a18dca70883b22891d6e6268c0f0eb62e6291cc04d247153de41d8c24a9df51c461254ed96da307c9728c34a9d318dca7c9144a9c330d4a45c65918992db65b683dd09a611e4a38c0c71f964f5a5b6c31316da037c0b8537d8bea179c57f4b6d899e031c2ae91b506320aec9a9831f04a62efc5b6823f085e28b29add35b076e0ec4600535b967e0eac59e42bb85760ea406385a2a6870edc5c5814d176d4b9628892e4a5ef016415652e58cea1a725b5c0c709aa107c993841c85770aec5b594e116860eec148847323532e3c0a68bba85772dac8cc83a90576) (q (ReplayFast.packedGroup 6 0x39425ecc50d20012f261a6836a975b0ffc72b4ba5810a16725d1cba3111e111444f4ba3886e10fc44b4b9789c622125c9c5110a162f0c8004b9186fa397a5c7c54707922e4a5c5c60d0e250afe15f91688ba3148c29685da8a3f457428f85d0970f01b42d64b7d8c02425c8e381ce8eef15c43bb8b7d07520ed47a380e301c234947298d73170e3b6c5c4c04323752e1e04580430efa05dc16b8e0096fb1ddc021858f16fa0f94905858f16fa0f947a38777235a35ca3bbc1e71db61ddc69280dd01c635cc8bb8f468eef07c478781e71db61ddc1da8f4701c2394c6b983690b26483a3bbc09903ce3b6c0f88f0f010a2df47a391e71eb219847ae92f91eae109410e854307fe1ddc4ea4b7d8ae2038c0708d251ca635cc0458b7d03ce021476d821702ea1df25bec0e31a4a03846b991e11eb2022c0308e530ae2010c5be807f170e2e2476d823b0e621df437b86f902ee1c0c39b8e0126220e947ab848326964dc40b54b899806162490181df0a82158c11c8f572622184c3819392970f35cc60181750efa408c76d858924052df66b98e53042e05d43be91bb1db51dde2c7804304263d1c1f291210c2e1dcc3bb90970e06072c1348d7300d2394c1b48f0f03e2021a5b5c05b005e42da5b3c5490b292d9613e863496bb0cd49284b5b865e172426d868296af0ff498448878a9a221a5a7c6cd0e560e424acc9591cda0ed47304b49890e12146f34b3ba2c211ea4c0c445087e2bca4b7c54f29b12596220844708762c4a4acc3b30772398a3f8c37906e20cdc34e47df8a92448215dc5b121ba175a0dfc9910b2625d2063c2bb0fbe1fc460881bf29fe031ca0a896517de0a5c60c86650cb625624b2c6630cd6256660d858318251fc606381bf0ad247e418f831312ca06fc3f88959018e505414b8fcb07aa26040df83d31676256433a869d12dd2cee06381bf282a1fc47e5829712b2114c11b83d307aa0c4c18c86751302312c4b74981970e055459d497b97fe25be3358c3492b3256422980c70fe23f2c15d81bf282a0a5c5f8823707aa544c5a04959857619d44b747f18576031c0df856909a61fc44ac496f8d3a30aa4acc2bb037e25bc1e9895917fa2fca4acc1bf12de0f4c15d897b057625624bdc66717f230924acc959186125be06381bf062615a48fc831f12cb4ca490a49598cd2307a15dc2bb018e06fca0a8313063a2e9215dc7df037e53fc0639415052e0aec2c5895921464bb40df4959837e53fc15d85850fbe031c8fc905f18250aee3ef81bf018e47e482f82bb182620ee1eb85a285770aec3ef80c7037e47e482f8c1b282a0a5c32c8c188577031c0df9415052e06fca7f85870b061f7c06391f90576417c60c8bdd1826305c2a292fa8fbf06fc06391f900a210cc3ef883b07b208dc0438069016e03aa41dc1bf29fe25bc2c5858712b220ec3ef8965057625ec5ec91e717ed25ee18f8319049e19ac33394e5184525be41d895929ea20eca7189598fbe06fc2b480c709a625624b6cc45090a308a41dc7df12ca06fc063941523f220ec1ed8c2d279a1f7c0df883b07b60f6460f94ff057625b45f9483b8fbe06fc06380510576021c034838d107625c24b6c96d17c2162c3318c3292db44fc8f38c330b0e30ba3efc433037e53fc2b4837d0cf219dc3ef8585218a25b44b783ed018e0aec915898092df25b40df94ff0fbe162c33c837d0cee15a4862858512f626044b78c450cc22fda4b7c981037e11c44b7498192ca031c6168c2f264e48bc5af497b818e06fc2b49239282a0a5c4b687df29fe16148d4896d037e53fc3ef858b0cf20df433b8569218a31044b7c05b12ca48bc89d854516c925b62198965018e2d1499380ee8fbf06fca7f85690fbe25b45ad860f168616045a3496d8fbe25940df94ff0576031c30b860f12da30bc61b896f17c925b60df94ff0ad60aec0638581185a2f849938b5f005642e430847fb89fa1a723efc1bf29fe1f7c4bd8965018e25b42c08587185a2f8461993270ff61e324b6c96d12ca06fca7f80c70576479c61b8c2f12df4c9c2c1896f188a00ac3c6497b863e0c6459c8b430b02093c98e8b468fbf0aec3ef897b1672479c5a3497b8b1e06fca7f858d12ca031c15d805b12da25ec03d802b12de4c9c5c7497b8d7e52f48a8496fa3ce2d8a4b6c965018e2f8c5f29327245e2d523efc58f12ca06fca7f80c70b0e25b44b78be317d24c9c3fd92ff17be1f7c3308bd892df06fca7f858712ca25ec15d896f297125ee2c781bf0ad2031c01687fb264e00a45c8866124722fd24b7c6bf0c0242e491b47fb837e15a4063802b2a2248e43fd496d837e53fc2c380c7282a2d2c3308b3b052e2d224b2c0c7037e47e42de831f062608cc0df80c7016647e24acc37b0fe11fe63fc91f8907710a42138b7c8ff72d7c5b3866116ad1fe605b82368fe348e423e47ef895e0654a50476f8ae6185c758475b847a1842379c5ad08fd19160709353177d184602c92208b7f0384a8345678cf243521c6c679063e0c642fc85ff0b1209321c5c60f113d06fe3ad8b6b0576031c33c838b1802159c5c48fcb071a30142b894df037e2d649938c070c2216543b98777212e1c0c2df9239052a148c676821304ca08e432284270c063022322ce97219a2f6c02981de8b7f2ed418983190cea2fb41b889648397018421490cc837f) (ReplayFast.packedGroup 6 0x17944094c3990422e9610d8613103920861be85370a52176c1bf8f4b0aaa217c7c293cb1f1e0fa41d48ba51f22208442f833706fa0f9423a816e974b199c32c8f1f005217f497d8eea90bf217c1be83e70a5214c45d2485f98722086410838b0d39208629b85290bb60dfc41085370a52176c70a437f87162e8c010437786ee19d440c940e86ef0dfc189831925ca0dda1bfc6750a6e14a41be837f10be176420e485f8716217c0104879818e086c002485f8a6e19d429485df10f2203c60a438ba79614dc29487d110be1a6c2868511225e176484a880f200230dc60a8427071544be19987d110be143434d85370a5244bc05d85d6a25f40047c6c31f1f1944ae1ad8c3aa247142c80050b7a7963e7c2138fce816f02dc20f4d399a72175a42fd2a11e0214dc29485db0f2a203c298853b208a0c641ad900109ea195c42f80289abf406c184488f903215462a88d5e910b019c2bf86d490ff21fc4478441110921fe21b843b110121c623a829e900f0654257887110fe139478092bd100d1c96392942ca14f0d4c83a495981aa25627e8c0d503153efea2688829e6f03549f348a787fa0fec683489b86fe0df485346618cc2226c7e0865d1e6d226e32c86671e8919867a18fd10cc23efa410cf95101f203c45388210b96226a81ac86b08ea435a681ce511a06399242fc64110bd3e36063822e9deb0df47a983af1f1930e629b8529068649cc86b85db17ef11d43474bb586fa2eec1d78bb4974f0df47498c931cbe00c497f48a382a63682450c329174d2276a448fe125a1224e5fb837d1ca222461d78e628f9f06543e7487986fe0df4219841d174521361be884d1cbd1a4e34983af077a32da431c11b1139102e205836a90a340d43af47f58eba141a144c4db09b2226a010d0b710f2008445185a510a20a243d5903709ba4a8444942898042228c85b88790b4a214419682ed0c4e0cd477a870b051209b4431835b0fe92066294853b0b4a18d2010d0b710f2228419a80250036004c010945b24e630e444888190b96448c85b887906b60cd43fac37105ea1fd2891c5310a76218c32790ed8c8200a286ec0c724054316059900ea16f3c0440c825f11411ec61758627065240dc93d87b1060a4dda853c0b5083d30e629b8529254230e2851c4392559428605a87a2a0c7406c441505f8d3a0dda82ac0b502e53bd6080838106fa11fc294853b0b4a3bd2700c34d1c013bd686b86349d630d0c0b942a386620a8a700c325285250aa6b3c67520012fce9a89278854709cc17882a2909b2fcc422c3af1d0115468008551281d17be3268b9e8aa30df41c0847f022215442f784b51ace21122f7c5310a7619345cf884c8aa3031c5eb819706fa303c2a885370a62009400d853b05062ffc70083a9096a47ac32687270e5a313c30090970af61874895874f175e04d416082a717d6019c0cc8e97047217bc3018c489c0319d46b386271115359e1be8c0f06260eac5d592eb1839357e1bf8381189a135a5f6d0710a0107160fa81c48fa31f44298852906fa2fb42cd4c318cea0dfc1c08c3097db11545f64d398176176267bc4f509291f463e8837d19ee11541f24cf78eee2fd643788890f6a085c909825d105d1f463e88bf506f1203e40788970b9a2072407c5c70b92203a5fac7d119ee34e41b8831917e934e61898bf499ef1ddc1be8cf68fa31ddc1be87d119ef0f943da8623042d1f4622a87d090af2d246f047ed89ea125a3e8c777207e037c9b787d1042e1fb417b82f5108a215c625c351288d1fb63f6877789621dda608c37f0702135c33a869e981710642ed4bfd86ba42823bbc37d0eee2fcc5fe477797e61dda5c8c21b266d20ce10d94dc8eef0df44198b9118220ebc7ab80e30eee184c60581e31039304660888331b0e3e849e58fa3085e182444f4c3189ee135a608c0e1172112762bb849c90672e440718833189614dc2988bf30bf23e8a419cc4b18620fe46088b9106fa178c0708d3903ea07bc12888331ae633dc6af8d670492019c98048338bc610bc77a88329a730df469c8f551b0e00dc030808b085e08fc82a4c4b875e2e4429b853106fa312c2fc8f5898970df430680e11ae63106217889e987349cc2ed4c318a6e14a443ac5db24e6175a3ecc875031e1f62608c01300362e441d4808698170df460583af29ae08747ab4c0b9d7a086c7d04c03843234ea5fecbfd1e8e0ebc7bc4bfd876a0eac7aa4b9186fa2e445f98bef877651ea5c9c3ad077232ea5c8c37d075214c42948b9128f2166c66a4b91875a14a429883a906fa32e41dc859b197525661b2818a8f6b2e443da84b917222fbc3dac7b50a6e14c444489590bf222142f28e6692b31ed4444837f07022e4c4ac84d6972713dc44287d10852109c9304b9188aa1ed429b853111122e445fa88850bf24f1a5c8c4550f6a22244acc8850a6e14c42fc85e5177d1ed65c887b5075e2fcc5dd47b597260dfc1c08bf50f6a2fcc4ac4bf586fe0e0428784d697272e445fa83ad172639da5c8cb9106fa2ed472f83b317b2394a5fcc21929b91c8e3919230893b019c11e849d22612fde1be83ab076a39525fac37d0756397a5f9c3a9033b14c4294859a8337066c0ce86a897e31ecc92c4b9397262edc5ec8e6a97df14c4294837d07ca2fb65d283e697232fb45c8837d0a1e2ed48004bed86fa)))) (q (q (ReplayFast.packedGroup 6 0xa04405480f90e24412140c0c717ae0a0c1408c4d08ea2e62405cc3506e6031c5eb8549101611c4607803d075e06d4377872d23d5202e61a8bff0cce31321b9c37317d619dc26784d310161e2424a480b9856202c4078bff17ce204a407c4cf06322e32405c013034219e433b83b9075a30d460785850ab614fa1b9cbff1856202c37a905903920c4c18c8373063e20b44078c49049e08f44218a1d06d22f0a421c0c717ae0ecc1dc83ad183a30d4607924925ce2da40d98c3e905f031c33b89432776439a416cc2b17fe204e3318c4e901f161c413858707660ee41d68c1d186a445c607480b8cf2019c91b913121a608e462494fb189d108e2c38826846b303c61f80c717ae0c7c26a831316d208d4211821f28c5201e07c91ab20051fa6174889c8fb3117425984788faf081c1b083208fa30c6c188829e8f9f01448fc83cb23fd09d610c93128153004c05482748f6b004c05690168eef1ddc6ee8c83027636923bbd09118c204e4639474185da0bbc4a945518026158c978453ba312000c8554537801e4472298c96513022bda220c3f9088210dc4c08afe8a5314a42988d3107f63492298c3ff08023d1a294cf7b1a760ff47ab44a5a4b23f6c64c437d864a526a0cec2db27350096252935680431d0411f9072803713e44ac4013833a004c1be802117ea0df401087d10a62004c294859b00362ed4891889280370df401087d1004a19d45ec801a804b0df401087d10a62004c294859b033a1a7c447850b09ee3bd4012843d113610d444b437d802614a40ce853b09fa0df43bb84bb0a6e1f3c27c85a510da359c31a85508a6f0674352884c86fb0674009886f172e0654257837d1112067443784fd0a6214a42cd93cb0d4e222c7468e810652182c302904686fb14dc29490390686435c93980b51016176c5fb8e6e803740d43e8401380361ed4009401b802611543e884b706fa1f5c61c8025003640021bec7d1033a3042009c19d0d4a00840098085279614c4294859d06fa3a34740860d095e39dc1ef889f1cd50df60ce81950fd1004e9e580130fb200841be882d100e3d040ca819d10fa179443948078b4a204a1bec807033a1f641d485310a76193424186a527960df47468e5f192615dc018805b240d201e41687d906fa203c417880707d520be1ee8ba71ced203e1d4880e905b1f644364813833a0bbc1768842901f06749e5837d0d4a3a3472f8c931cd6204c2bb80312155201e0ce87d907524f2c1be845107ba1a947468e5f192600c440347d989721f4200dc19d0a6214ec27b864d003642dc31f87d88faf133c28b4025833a203c439401b804a006c0988e6b1bd2204c43187d6901f063c3eb4013833a21fc009886d18621a7a009c87f105e0ea469a8021105a11441ee8ba30a6e14a40098ce710ea40e42eb8cef1e02203a43ac0df18b6183462040138a52004c1be8807006200ac016802f1a5e370c75680b3052a071a403c05b0aee10cc0ce802106fa01ec85586c1085e410c43a8e5f1afa037c81c880690eb14dc29494c721d621d47dd4ba3a7960df47de8cf11ee6016c912482da79614a41be83e922b603b406a882d1f32226c5d1482d81de20b405a8ba2905b06747358ef1047a0654416489f884e227a69ac87f08aa30e627b851690ff20bc1d493cb0a6e14a41be887f1872008422a83e922b63c0444d85db2566203c7e28f9523ce3c0a61cc3a9033a4f2c1be87cf1d1a397c649803100b601ec98191291cd61de41ee86c31d0121fe417819d10fe0084608c50d182121fe0ce949c905f1f44010886d105e06543e88021033a4f2c43e8873095e17947d8486d833a1a92417c19d0fa2008425786a51ced0676780819c90330d649ac84a710d91f16178906689f71394947438b86ae533a1c0cfcd047a3c1a1bbc0b304590a265f69296833b13ec1be8381033a206423c419d86ee400495084fb0b4a067481f80df105e0ea440780130a52071c07185370bbe0e2c010828909be10cc25083dd0a021d7c7f1887f03221f1434e91d890ff4f2c73c8c8d1d063554716856d005e4caa40ec35926b113ee0ce837720024a8419a85370a520e2c2ed868f103a14c486b8475207e037c07192ef0b3a13ec27c88810a6214ec327887e89f70e2c012801b09f60d7c8c687f105ea04d25d2c63f1f5d22061ad82f50fe121fe012801b025e126c27d471986ae1c6242fd26b16b520be0ce881d8716115a409d3cb084e3a3235bc6b70d050676950819c86ff12bc281419d871600841bf887f06fe14c429488130b420df40ce881d1e96204c1bf85310a7620bc0fb82f51996193c1d89519005120be1be819d103a3d2c409837f105e07bc66583b1066a39941b8835f042d20be0ce881d06fa3d2c41780050aaa4f2c7c78eeb00ce217c11e91310dea41649118d3501ba360c128930c90bf07e4417d3cb033a20747c7837d1e96204c1bf85290026071c0f981e904120cc47758ccb047a0ec4868882e903b14dc29485da902714dc29485db033a0dfc9e5837d1f1e3d2c7c283af261d06760ce85bd101e20742948013174a204a410c2f511c906761bf819c903b4f2c40e8f869017202c44085cb1111207640785bd0a52004c304881d0436204e0029409038d0dfe294801306fa0dfc42f83e91026001404281c29027217c1bf93cb104230e47c3821b103a) (ReplayFast.packedGroup 6 0xfc18e84d3034207ac5c3806d05ae03fc94640a780260c7c18980c7045a00fc26985ff0c0a16240f5924f170e01b405391a28c0b2f6c0638bc70a9208e4a8494da8b87185ca8489dc8adf0f344ee4521846a031c18f84d5062619d4117841d0c0a30045e38c05180e185c0cb854f04361d644ef89d5126a170c1ff8b590de607f459e8b6d005e30343ab856f0c721482379c1eb0de51d66a848c048de703745ed94d516e5181611a860509aa1074063831f062608bc3ac86f30ade15cca84876b07f6275410d8bd516da2f123b5cc1b16da2f723acc0c7063e0c4c1178235179e304c10d83fb07562752379c3af0c26153406386c5000a0fec81d85948d8b184c2a6803d04364b3a302c0c7182a2f4461686170aaa0f04302856f0ae600a45b68be28cab1554302d0bf0847108c3ba4235846a07b42d145ef843a2d4a2bdc8af128e12944b84567847a15e4140c059242e52ea11ac1af0502168c0fb92e5046a0c7c18c8567049e15ec9ad847326862cfc59c933d168d15ee18f8319049e031c1668bd3168e2f946228c17005e1e32140c67921aa06bc11a85a303ee19d42678313063e19e406382810bde0c6412784d3092a0b6c34f82cd0b8a104417b857a8bdf031c18f8313045e134c2678495168e308c4b682cb077627622e2c5c50bea179452445c59482179c590457b873615ec11e919f17bd15ee509942114090b369be916d14590b2e0638bd3043630da157c939126a0e6c49d42818aae1a742ec85d7045a10642894235899e134c5ca82cb058a125c1658b950b460bd42598654835f0abc11a8c350502031c5eb84cf09a60b342c18b6d172a0b2c5f582a7058a15fc8d284970dea06bc82c91b72452155c6078bab187e0eac0d98c1d01c62da2166c2af046a30d41408313099e134c627857b059a171424a849f17d606bc2f78c0f17560eaca628c1d01c605ca2f7d1a1169a0edc8e78c1c835f019c1578235186a0a040638bd703ee2d345d5802f076e156c2398c1d03c22e645b48219035e1b9c30081cd226208e42ff8c48835f031c5eb86770cea4d040d78b6518990b3616682af046a30d42d18235186a0a040638bd7063e0c4c18e81f7169a2eac1dd83b70ab630ac60e847108e607846268b99054a2da41168285043226ba166c235186a120c5cf82cb8cee160c32642af855e120c1668beb05962e7a166c235186a0abc1668c490b02120c33b85ee859b178c0e4831f0632093c3cf42af846a30d414082cd055e31242bb86050e721bec2e2921117d518ee2fa89708b8b133c26985c48c0b43241d28beb00ca091c5d742af80260b3411a8c350502031c5eb86790cee133c2698581055e1fac29f85410ab6303c211873321922fac2e2c24716da127a211d04323d50abe06382af17ad0b3611a8c350502031c5eb8973055f07b40fb8beb169a432401786c4846b08d461582cd05022db45f582af189208d461583b9018e2f5c2a492fa855f08d46158677099e134c1578beb0f1208d41668c2a855f0b341dc8422846b031c5eb8549050219dc11a8b6d17d60abc5a685c5075e0ed46078c1d25ce30fc3098605203e0a9c8d286f520b21bcc2398b988c0b031c5eb8c3f04360c7c189822f17d60c64624824f047a268a2e2c281046a2db45f580c717ae1524413858725f63122157c281046a2db45f58571018e2f5c2678319005e0ef441385230b0e312415792f3090619441628b8c855f031c5eb86790cea1ccc39b90590ef21d5c5b382130c0a176461f4235846a2d341de8c4f055e2fac2e282a7174117161de80c717ae00bc2b885490eb22e8432185c525e6426484945c58426163ca7083bd018e2f5c01785710a92065c33a86430c764bcc39990590ed606d42e2827d209630fa3acc6750c822aaa1b9c64113710abe00983bd0ae2031c5eb858f0cee0abc5b394e10c1a184c624917b187d0abe1de80c717ae016c017916a846b313c140831f06320abc035823503d60b3e16082d726f23cdc88f423597d6019c0638bd70a9219e418f83130eb21dc46248373181e0b3c60e80e316d208b411a930904920fe437385d125e91d662c783af1016303a157cc4f018e2f5c18f8313099e0c6418e84d3175e127c245880f17d60b643ac82af075e0ed46078c1d25ce08bc61f821b137d203e14081eb00da25cc04383af008a303a405c47129c11bce0638bd7007219dc33a81b5268209f48808c4c86e711c4a4542cf818e2f5c267831916ae2da406e935317850b3632f8c4e85030a045ff82cd172a313c32e8663189a20b461542cd97fe031c33b83130cea0c7461a897b0cce45146158c4d0c9e148c407428180260a040d0837317fe031c5eb8679063e19dc189831d059a30d42c2853f0ab2156c2ab9475189a2eac61f822f0506086c4d442cd97fe0dcc5a682cd028e2eba166c281059a4512140c2a717fe031c5eb8373169a00bc18c831d17d60b4416791a50dea4164918815f189a30ac1408493036a16ac2a48c3486e72ffc18f84cf06320c74269837300d201b40358b7f049a2fac5d782cf04760aa44178c4f093e122c50a437386e6202c40984d3105a210c8ac81ef0de5210e33b8319063a0b441678583210920b60638677062619d418e882c9027202c1b980c7062619dc33a831d102620b6438941290272e546278bff0cba3132405cbff06e6)) (q (ReplayFast.packedGroup 6 0x1dc0fe83bd054a4b9433c84cf063217e42ff85871fa2085c13142a5863e0c641278947054a18ec5f242a5818e01643c4823d17a63e4c6ca4291a6a6085c06a85fe845f0164a5d40ff835e017c117818d018e0a941dc82cf01fe2d2c5f48bd5188a0aec0338b8a81ff06bc02f82a5045e06341dc82cf086608d407f86510596124c14882af16ed0b2e26784d325ca125a07fc1af00be0a94117818d01fe0ee41678433046a4b9418f8319049e0ee4a85829117be0abc611823d059624c2167c677099e134c9728c29203e436483742cb899e0c6416282f50312265c0c788b8854b0a9411742af818e2f3410d82ae81ff03fc97294ea857710cc10d92e5055f539ca7542a5877206bc02f865925ca0c4ca7590df184908be0c6805f099e0c6411782af054a16fa157cb39054b18fc32083a6845f031c1178b39166e2d2c2a4882725f6543a117c0c7045e0abc15285490a8e150c5e392e717a10abe0638677099e0c645e28bb329960b14071901f16aa48b45f242a5899e0c6441392fb0b0e1912117c4cf06322f040709352831b017c11a81af16da06341578b4b054a2db45a580c7166e133c18c8b3529964d4c16091e3168e48b4597822f0eb2186c59e422f818e0c7c189822f083e0dca157c3bd00260abc18c84cf299601cc9a981a106264da2157c1af00be2db49728262854b46641dc911a84c72f0432f8bb8831b07ac26982a501c6098c5b68679063e133c18c80e1055e0aec74e849f031a53ac28884ba831b133c18c935303190aee12981d90bf10abe036831f06322e02152c06d03d60c7c18c82ce84c7004c0f58b8700da068418f84d506320c742698045173a45c488540a7a8b21c7a02fc05f0a42029a0c6c0c717622efc5dd922d16a1029e02f80a7008a098c0c682af054a07ac04342af899e0c640c58013008a03fc33c84d50cee133c18c80d501ba033421082bb03120e64404899913ae049c29181290bea26e430189d90cae192462242a5846a017c053856f04c6011407f82cb055e0a947fb8be10c2e018421491ae8597085c26a80dd08420aec4ea8bbd176e0ffc5a842af842e2de45b88b7516f6152430b821b00ce42c445f84a513ad063613180a7063e133c18c806d00d601a4a65818d049a01f42bd42a5982630545ee85490c265352131c1af046a017c05382cb0ade01b43b884cf00d603fc269807d04c60e3424b82ae84c701f42b7831f00da0c64034824d00d603fc063867906260c7423882630c06161c16c8473054a0bf2165c1af046a017c07f80a70ade44cc0f580450ee2098c33c831f06320b2c126876b01d50b2e022867909aa037421083990a4617e2131c31f063219d4127869f06ce098c2f782ca84c7304c6168c2f04361854131477197c20ed45ee476b8c06148c8d3438d871a086c1d98c2085971dac3b8878913462914165821b08562dea3c4c4d5099e134c11d905c8ee30e3460b909b16e917be06e85ef0ed7185c3098c148bdf135421082bb13ce268c11e8c37182e0ffc5b1456f81fe031c5e780c7000a0ed45e8854322421dcc84b81cb16de15bc06e82ba8adf031c5e8800509aa03742108b5307fe2752053c05f01fe08d406380a70a4217bc002906d179e15bc59b45ef818e17bc5d48549126a07f43b587750ee6416484b8757000200bc59f913b219a2cc45a3476b8fbe305430986558ae22d9a2f7cc13185a2d0c2a785c3876e2daa290c0ff0cf219d429040a781fe19e433a80a70a4315842ec40a7818e0e3420f852117a2029c61645218026107c15d804b018e086c30a8bcf079a150c890857100b643bc3b9913b235e00b4165842917062dbc047852103fa2f143f58b7d1fce2e6a290c6790b12108e1258602883f031c59b821b16890e3643c8c148577031c15d85ef17a10aee10d821916c103fe063831f062608b430d8f8c80bf08d4063805f179e304c60285550576084c07f8b4307862daa07fc31f0626031c1168213179e155401e80ff17c2424c373909707563adc06e8b78857708d402f8c0518260eac11a805f180a304c2908319099e2eec9a98217018e2f3c5ab8b5f007a19d41c682bb185d0e364ac9386857703749818b4280bf1484063805f000a30042aa82bb182e542421142bb9802031c00286790cea0e3459f83c90576084c2ee938727f20fe411c8c1924661c9c30090c1083d0aee1e480c7000a00f433c8675266a1d5c1fc86e70576175c30082390abe430460c841f8cb21daa1c6c38d018e0c7c26a83130cea107a02fc521018e0c7c26a83130cea017c2e18655071a107e20f9304871b03741c64655878219543b884cf06321e245df46558caa15b41e08617018e44945a980c7099e0c645d8878981ba4d4a32ac56d0782185c32a4771818e2f4c5ab8b628eb31dc45a345c3846a017c1e086790b861d643b890bd168d1dc60638b370a8e108a3acc23500be170c05383c1018e19e42678bb1042e256486582cd17a51bce12580ec8847108c36145c3818e07f41e0922a80bf185c0638bc70a92017c10c8b590b862f6c3798b3d079a00bc3b746f397b6031c5e385492a12535406e8b728b87031c5e3805f04322d642e18b3d007e18160f591ba8b87031c5e380a78c2e3f1a02fc0c7178e185c02f8fc71679017e18f8313018e170c1168617014e302407f8bdb01ba017c5b940ff8026) (q (ReplayFast.packedGroup 6 0xace3d9870d0a3a0acc26288628d3308542a8835d0d321ff441e835b06ba2094411826d068a046416f88170e1e49a240bc35b06ba209416f826d06561c249f046998aa20d6c34c8817094a216240bc02306b600641af812f0a7a14cc32786410232379a34cc69902ce15441ae835b06be0d1440b8841103e14f4299864f0a72006400f869b23e6180c06d884710b221742fa80c50c7e3662423c16704da5114408811f1029210642a88410d3647cc424884b023f17d4062811e902f205c0c8884e902f15441ad8345102d207e40f938910d1205e0b388472712205a34cc4f30aa20d6c1a287b7109a210432086990bea2122426c55106b60d1429c852b109a214c43487952542176a429c70f288521363879443108d205e0c88816908f06444304835847e08f46b442158c4a15441ad835f068a211c96582150ffe1f0c40188170c824a5c3dc871127550856423853d0aa20d6c299864f0c4a21ac1af835b06ba1894965883506da0854433825b10490856272819f0c8221341708bfb04292136411825b10a50856320832b05c24b0410a8ea0906b1f6c430883510f2213a423c551109a211c950946c908f0d7c1ad835d108d152e232854a90fb064498a4847a54214f4299864f10fa211c2e680290c4e190442048478c4e211a43ec8550fba21a441e88798656059c2798205258115462a886750626417c2a8805f099e21f2406c879103e206c2e3880c90fb11542f0487990f222942e5889890f317342e4889490eb087410d8d1690e7086c766487181aa0932437ce9f0432347a436c14f18b904de09b815102b605746304137826e32b40a78c66826f04dc0a68db890cb21944368141029a3682436c86518ce04e463c486582a2056c0a28c5c8f3f05640a08df689db13b408d879e90c708f434c482f8cea20ba418c65d1c9d1bb612088308daf19ac73841058dda1b5c082484d8ffe189c40f4843843a0864716482f8686404a2a8c33520250c0e136923484f30d841038253067e0c8413b827906061542416c43924e1203e0e990668f634c5c0be47899c9a391432f8e468c7b18f406bcac3101e0d0c56384db0f121e8c52e80d7153a06540b681010f61203e3c481708d77046c25386ba8f1318f456180d7153a06543c447eb86ca03540c247898f1223e43f58a1915760d9431e8ac301ae2a7443380b501aa2acc0c284d9086e257ca3f85e304a64e0418887b501ea05ba3f5c0d7153a096405989c28f133c0405a8ab301ae2a744e183270c7a2b0c0c987890ece1af435847898c7a2b0c26c84e701ae2a740c987ea8ee33f8464c46b185de4b4231ec63d01ae1ac47f7945b06860cec54e8a5d05d22b1c34f82fb0c4e11d47a146b181ae2a7478089c315661ac456385dd0b9a169452e82fb0d3e0ba479f46b1a1ae0d0c31e8bf70d6218f4286903921ae19d42bd87288d6340d431ec0d7153a18f478089c310ce1a7c17792c3207202943588abf09ea144c22a80df155212c43b888f9031e39142d292d28ee304a48ab46b18f1223e412c9213143118f628a84f709ea23e40998abf02361dc206bc0d711f20cd481f816f013204044078ac303224a8455984d90c7a28641aa84af25ae031455d463da1a20b6c25784d90322139c43285030eba1d7c3b08fdf0f661cf436c816102ca045c08a932326c6220c31c863d1576030420286310bd600c42a686b0901f035c47c880f06b21a6c56392a11e023f5c55989c306121e943d992811d662afa407c0d711f20cd4407819115863f5c9288517143217fc27a8abb157e04cc2fa811b1c49203e06b88f9066a494455d84a51431202e19a8171101e05ba06bc867066a43a40b7810f06be209c55d84f71586202c3ae87b324b2286406b918d09f204d40398abf1027507c128480b86be0cd4433882709be13e455f880b1576129c95088130a01209e0c593c1083d204e21b8ab2901f532431d936e901713649508ab28aa3081c126900f0aa208b23f5c505086e2aea36dc1650db60daa3f4c4f721fa004c0c4479f831e0d2c3ced3e302f91e3627a85148f13046c0ba848302661dc62418651095618fc70c476b831e22723accfdf19311b461a693568d6f189c175879c8cf3115428c467785824de2111c22304520c8232bc02f076e481a322c21d013d18ee0478047002518b60c5830d02e1177e27b834302de05c496190fd0312023c009438d871a16c431585de8bdf063c3f445bf89ea1dea2d9c4530a2d161e2ab859e8af716cc2b7c09307ed004e0098fe6872b004c1ca453f80264e62290c013270913560099450893f004c9ca41278026049a06bc01301ad125e00991de8843004c9c6441f80264da21d3c01325e10e36009917a8253004c0944373802618b218ec01320990c0e009928c8463004c11842cf802641f2165c0130a7d009e009802685770ed485681ca855f109c2148d8a854b013436841c58086071211ac4db09ca4d5c281830328dd06be26d84e50d6d017e18c81af00be08d2148c2e32805098e03580f51d6604d211ac313219d063603681ef0b5903fe2c281ef275d017e0d7823500be03fc0c692c5168506360c68b6d1866098c0638bcf005e4bfa0c6cbe100ee031c0fe831f06322eec0c6824f185e08f44a384b104c74b9460f418d899e0c649728c1f07760a4207fc05f046a06bc063818d01fe) (ReplayFast.packedGroup 6 0x45d411c856b0b120ef429d842f1d1508be41a8e74836708bc6ad8daf07ae39a49248d0b0066112471f81b3237e324430885c28367112471f92491a16022c1e9855b07f2105401486450d921b3c3c286ef269e3a2c8da81e9036638c2224d2491a160f4c2bf80351c624ca411b802907f20874a6143d79b5e11241ed83d71922170e0aa8e74889308bc21984490ab6170c0f790da8b8710cc07644499c7e00d471880ed01d607d41ed87f8845f36bc117806f00d2379c09d8c90845f08bc718844903ea07cc2e78c908893112441d8e74889308bc7188449192205546d74449902238fc0fa80e11cd20ecc224914b1d1508be6d780351c7e170c73486111cea05541174611a2b2324497181ed0b9f173c72645c39b5e00d471f85c31cea18441ed8155192118462e18e750b0a156c0aa8c9103de167a2e1c43307ae456464880ef0c3600a42a7821b0b85173e0af81531cea11cc6d745679cea11c43338e8e845f038464841cf81c239a201ac0670e5608bc01a8c91076e0ec41dd8e691cba39d49248d0b25b63a2c89886f520b211c49028e8e806b08bc01a8e5d075620f201ac22f07521cac2bf8067008a00d473483b31cea11c42398e8f1b5e4d04373860122ba073c6ad8069010e07dc3d3422f845e32442e7883c845f1cac2bf8067005e08bc734876d1a164974308854f0ace08e401491651d1508be017872b0afe019c8f38e8b045e160436086bf20b218044b781cd265e00a23b6c02f0eda1afc8f488388edb15fc03386012262073485c8e8a8e57019c73f854910821cac648802f0ede49743b68e688e5739fc420857f0b9e39a43c0924b216a1bbc309872d0e55210673f83bd076a324441ec0351cd11e0673f876d077a00d4648476d9a16019c3b68c910f021804996883981be356a3c0c02f0d7e01ea3b6c5490afe17dc39387730b2a184c395c02925ce495472e45f78c0203743988d5a8b9f15fc7fb8d5b0bee39fc2e7860a8bef3fdc6ad85f70c17037468545f7a3ce3a2c5ab8e5d07b615fc2e78e7f0b022d5c88a8e5c8b9f185c85a40358afe038c0708d0b1ab6086401a915d2986537437a83f91cba41648df87571cfd11268f3876d1cd203846ad43cd89362d244b9439f879a4c0a1c4c6671c9900961fd860b0ada0f042a38389084e16a4393872b212e1e143c0874b073e17dc2e7844906ae136c01248358cd63932415c2ed0c4e3ee43e5482586861a3a28dc2970a351bc6007800b026909e61b092c9040e09340eb86f104f1208e3ac92d08de30d84103824d0de2412240fcdb9027632b2111c0c7044517be19285ee8a63110429842a5818e0a9240dc05924bd205616f94209023031c92345bf896616fa2efc82f0bbd1f161ad87c4831b0f8c0c6480583d62e1a0e5c3b5039506de14281b6830313cc0c04421862e10822bdc0c723d90b86209857a838b15740e242b585c20ad2401d3c1271505ee1b0817a8fff07248fa47fd8326515a3f0c1a126cd1f2e19594008f870d449d54421863e10823acd39b0e3911ee230847a8817102c281467f8eb21d72301c8351b3608ec78241af895e06ba008c01106ef068c0cf8345867e0dda008c0110fc10a7e3e592d08023008c10a8011053e0e043e1429f8046063c4024011903614ac0d081a3002250c471a829f07523fa4725823d0ffa0e0412783610cfd004640d8023100a068c008880305e60d143018765070202f43e1881106964b44278938e8c07004440182f30ffe008c402834510361ff41a4836b0e3a3f7c3d98e01102a04ac3e18521a6ca4c8a008c023054e0bec00887fd054e14e429981a10a7a193c3208e3f047a180c7454011854e14cc00881a3003214f400f867f0c9e19041b28bc10a41206e17780231009205e01a908b2125203e39e90a28d0b205c40d87e7061a14e4295927328b6176c342880f06c2085240dc30d102e14e4295927328b608543fb85db06c2203c3424809a8ba20223fbc7f704be1f82342c5330a561a1240bd2730045203e9e882fa9013353411e8d568fcb0a6417d42bb88520aea3f1c2f3101d1f760d081a3042a50e412747d3831e4e423e5c71d1fbe1ecc34c47c9a082525a3e3c8431a0e087410d8cfe8f830864904470f89b64e9a383c4af20391a6699193ff110519fe40193150f8503a621980e88c6b3f8c79c455189ce12bc276c4db0a05131625584ec870306840d1836510e10d1619283270ffd0ace2728696853f519c0428808842b08543fe882b04be20e210ac1a5100a097440d41a584b2096c43d40238a7a15441ad85330c9e0acc10a835d06be0d140d080190046069417b812f0f8213cc3f18641023237cc11d823d253d06960cf8551061a08540d2829e856708542a8835b061a06940cf87e505ee0a7e088829e842b15441ad821507021f9210ac55106b60d741c0882510060acc262867b042a14cc295853d0c6a19fc1b68685a862519c042859a8cff0cbc0d0819f1e1221cc11e90630cfd0e06262867b042a15441ae835b0a7214cc295853d0bf6193c31a85390a5619ec2ec83810ffa20e42e490ec8703068432083808567131410a855106ba0d6c1af83450f861f243e587c704da081419782df0d0a190415946858f4a1a1495087d2898b08542a8835d06b60d7c1a286990f861f743e487cb0f8e0814136832b05be1904159870727c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c71f80590002397401886c7000e38fc02c80011cba00c485480071c7e48dc11c8e9700ae00a48b293bc80af0004a638e5c80ab0154003c0011cba001c0f78c910762015c6d780011cba001c0f48e310aaa07bc648803103da39340d0805b24ba342c0c686c120864164919896f266e05a41fc8029042639a48b793031d1506360008e5d006247a40a3822e82d3000472e800703d238c42aa81ef1922016c92e8d0b006225bc99b8029042610648b780df1d164ccc6ad4057800e07bc64881ed02a63932003c0071922015c6d78153027639341238de6800f015c6d785850af638c40b48d0b000e356c07583e10b0e00a410f80011cba100401d92e10d9e1bbc89381b71d1d001e0b48d0b000239742bd8e310aaa161402b8daf0f2e3a2c0038e6907c2161c01484010ec61e0c3968e28800f08640008e5d0c1e001a0b4c0e3007e39a40b48de700da015c6d7813f1cea0f8c0434169800239742bd8e3100ae36bc1238e4d0756000490d8e5c80af16140d08bc100ae120c0e58c91031a01b49d780411cea4b541b08b4901ea4dc416380270462062c10684cd064205a404b41cb83b6379c0e58e31247a051c72641db80e60a9471881cb800239740e58e69078600c402d807b24321b020e5c1cb239e39d20e5c1cb1922015c1ea8b488397015c0c683e11cea53145a440578396015c0ed8c9107c220120edc2471bce473c0a48e7480af000472e8057292a4b540368c9107620a7202bce69000239740e5923d1c62091c6f3858500ae324440283a900ca076c6ad842907421ccc82193d923a600a20edc0011cba1e5c06e8e8b1a16183c213913c80af39a40008e5d039648f47188555048e379c2c28bc100ae0f0c0ed8d5b26fe090c15f925d02d2342a0edc077017a03b20e5c3d31ab6076c0e58c910b0a161c01480011cba0ec401891e90d821afc82c909717223ad4718920d1d150f4e0ed81cb192216140008e5d00e21e5c1528e8b1c62161c01483b100b615dc5c8909907490b4e01883c32605076e0e58c9100b60ea40008e5d05a601c43cb82a51d1638c42bb85550cae49740ed8e6885a7072c1d4829d0396324472683dd02be39d214ecd5b1922016c0008e5d006239a4214829d00f5072e0d0806d00824b5411c81cb298a03d41d483e1004e033c73480891ab601841e941cb80da4b5411c8585275e0d842bd8e31008206840008e5d1bce0b4c13b80270112072c1d483e11cd201941e98d5b011e2d5c68543d38852461c1d041cb831a39d40008e5d075a126c4b9400187a632440e58e7f0002456471f40018002072c73f84731cea0f4c64883db089253145a4849b1bce00d4718923d0ffe3932224c1cb1cfe0f4c648841583ea0e7a1e9c001039639fc23983d31c6248f473a8e4d08ee0f5e3348e8e87ab091c0af8e4c87a7015400081cb1cfe11cc73a815f1c9a091c0a48de6873f00d4718422f9bce18ec6ad41cb800211cc00084771d1e06ce3328e7480ab00d471f40518ad248e2000c0551c62072c11783d90002356c0348051010e06cc73f81cb045e11c474780551c6207c41c4438d9cea0e3441a422f836639fc0e58e7500aa38c4117838d86f60e32117c22f1cfd0e363328e8e839732440e58e3f036639fc6d7802d077a0e3473491e70ede3a2c2a285431d1e00a41468e92871b06cc73f83bd039638fc6d7802d00aa38c41c68e8b170a15a402881b31cfe105497485b11cea175c3328e930d0e3a3a1c6c5730eb5072e0d98e7f1b5e00b45c280011ab6072c745824b0b12441a0e5c1b31cfe36bc01680551c62072c1cf8e68839701449748e750cca19ac7478e4d03ca146a02ac0011ab606cc73f8daf007200d471f80551922072c014856107a61dd482c924b0eae4d0468582131d1e106c06f838d1cd20e7c74543d3992239fc1de87df00b639a47c981db81be342a0e5cc911cfe00e4309896f20b21dd41de865480ab39fc02a90590eea1f7c0e74055a496182a000c1b31cfe0004718854903b6015464883d51cd2072c8a1912080ab076c1d480011c6200d471f81b31cfe36bc01c805523d23e4c1eb86c12252342c01490590ef2158420d87572682084c747838d1d1615b43068b6683b7000471880351c7e06cc73f8daf0072076c11c823f1d160f4c014861312de41643ba844907ae3242224c1b31cfe3a74726857116ce0ee42b343d7836639fc0008e310c263f1a1e9c0011c6200d471f81b31cfe36bc01c81db047e3a2c2c482390a92158430d8d0b0116086440b83f90732002c02281df20a63244100813b0582379a0edc3d3192201540ed80290c363f0c68543d3808a0f5c1e98d0a87af152404582750432205c30983f920ee00a21e9c61b0052076e309803392de086c96c4001836639fc6d7856903b60004019802d1a1632441e98e3f0e621be439b81cb1cd20f540f043d38ad2014405e81e700da4c9c86e80290b12184c745842f047e4d3c1eb878b07521cdc86641db8ad2014405e81b31cfe076c64883d303ce01b486e858900c23a2c217860d047e0f5c1d490cd23c21cd46858787264e4d3c01443d783ce1fe407592e70f9e29121e9c1db192215a40d98e7f1c7e1cc437a86f90d961cdc0e58e6907aa4b9c11b81e100520fe4685808b0c89076e0d98e7f1b5e054c09d8e4d1bce076c9328e3e83b70b040f2807303b6) (ReplayFast.packedGroup 6 0x50dc38e45f782124fea0dbc651036d095e21082568317159c0c545e18cb61a022e7c18f2869170e2d3859c8b5b0a9481c45a78ab2155c412441fa1ae13e422e810f08c64b1c094841e88c713e423145a189f2159c231c18708c618b22c3c8510a0515eea4c8fea8a771f0c388853a8adb11742b68633281204443d1861b08fd15ce27c919706be40e486b8011031115b622e8633022212d423e4463814a04a2163c4f9058d042e2318123021515a621f85008acf03440668026812f151c1b181850316048426682a5012e14fa2a3c0d116111516068822e8a87136c3e490368a7b18fc29e453f83b605b2295c0d10a550b1e19a835f058d14f6176866e8a771ee49b1453988a6188a29ac69b0a2910c67f780b5086114ce2298eb28a5703340ed8fee82d313d40b4452180be135a28dc3990fb1135621c8744893f115427b85e0893317943a2444986524b42215c0cf01a6076a211c7bd2525107e27c927488330bbc0b08c3d0cdd1056312867287af5024319938287ab0d840e9824f053e0c6c16d936087a73f7c3d98520843f0cfc8624097854a474404b41cf839e087a1e6c067075a454c8a79254873f13dc0938188872b136c9299296871b0d3419494a109b60dac3318669188652021c4c80709ad0e0637882d686ef49cc87085d125650dce06a8250863b179455142cf9bfa12146fb41e783ce2e22008c0110c750b2e00887e8858f004441342b98022202a152c0110f6902a600880a880270044009429d80220e52140c0110a7d090e00884d48463004424f41278022049a117c011083d04a60088128842b00441b941db80220c720d1c0110461068600882ce833f004416540278022009a031c1912945008e11181c2803f018c2d340118022008c0d1819f068a0e0410a40198b4a0bea008c023054a1a7c295853906ee0a942ec829d00460ae429981a1003214f40cf801f002250c40fe81db0bf2090c28b84f50c9a169417d87e1061a0d84a2d80db101a08ba121c0e30501076e12181da85030ddc0b8830d0fb9004614e85330a56166c04283a90021069605a845101dd0046295853906ee0a942ec80230a66068429e819f0022069410a87dd061a0d84a2d864f101a00a47648f0319de15f414042b9804614e42958377054a176434f819f1d1238cc10d8010854b1a14417429d8346067c01187e7068a1fda011c3770045090e0ca87db031e076a117c1a11f2a3f146cb8f0308561bb2113c18f2101087e4538d0083d3022c40b41db8f9a064443b41cf9a06229c5d641cb85da189c79d41b78c8200020d9c63f000105a622e84b3093101860a581471911015e0268480807712dc88c40358c7e4a042558c26804b07fc02181fa800f3bdc3438efa8003001c73f80011cba0ebc0128c910002397401a877922521c1201ac0351c7e001c73f80011cba1b0c7458589007600a42d88423000e39fc0008e5d004a32440188d5b227247a201dc0071cfe000472e85470c2615c42ca4035800e39fc0128c91000239740188b8e804b015c0038e7f004a38fc01a8e31007639a41ef838c807700940b48e3e804b001c73f857100ae001c73f80250c1a184c30b8e8b005239a474985b107be39d43328e8f0abe1a1ca7e4025800239740038e7f004a151c8868594804b001c73f80011cba00dc01d803d1a1636bc71881e71f964c9c747802907120dec7478bc1044e466c74580071cfe015c0128e6907be06ca012c0071cfe00040128e5c80af015c64880011cba001c73f906b0eea1ccc0008e5d00ae32440038e7f0a8e0ae402d8571224239d41d28e69090612ec2888e9280af000472e80071cfe151c02b8e3f0ae206dc0e581cf0e661dd489086c31cd23a2c3cb8e931ab6144403083a5090612ea0e7c0011cba015c71f806d039616b46d7803b000e457c73f41cb836e015c71f80071cfe15c40008e5d03ce38c4362802903d639343338e8f1d2648643ba87df268a39a20dbc0071cfe015c71f8e75036e07ac41a41b79cea06dc16b83cc836f001c73f80011cba00fc0218d0b0f8238c20c6c2771c3d015e01a8e31000239740038e7f0a8e015c014856325f63a2c2d881691cd206346ad81b71a1608ac60541b78a8e1cc437a9043230106360e78169800e39fc2b980011cba151c89086170ee644942fb8d0a80af000472e80071cfe15cc2a380570b2a1dd482188871a1617dc3b94057800e184c73f40558a6a176a003c0071c7e0e7c02b816900aa32440008e5d0aba010c0c68e7507c6072c6d781b706f6021c2d08e8f00d216048d88d5b23ba3a2a0dbc0551922063473a921f1bce0f8c02b8169000e06dc71f41cb80aa32440c68e75243e379c1f1805702d2001c71f923d036f393416a9226831b06dc6d7923d031906de02a8c9102d206dc9858e68836f06dc2c08e8b00aa324402b80071c7e000472e84271d2e1ccc82191e507f60ff401494b71a1506de0b4923a831b39340b48fcb07ad015e0b480011cba015c1d68e7482d301546488007082a38fa02bc0011cba0eac8e78e6880ab000472e83b100ae39340038e3f02d20154718855d03e6493484e8e8a82d3001c71f839f0df244a437a9043000e38fc02b8e4d0002397491e81f31b5e46c474794111036342a02bc0011cba05a402b86f52086057c73a81531b5e11d43568e8e82d300041d88e5c80af)) (q (ReplayFast.packedGroup 6 0xd843f144199796081c1998834872b0d2c3d8431783221aea05fc317032a106405f8317146e0d241ca891509ce0a2c58a856d14f205f6a1183d30e3902fe18b8419017e05f421d8a2b0692138c1458af9109a129448541ad89ce21dc28140bf862e065405f841910a60c5c0d68a37122a2c541a484e70517136c32b41ad817e1064429831709c606b41a5828b0fbe195c51f428b869632647ef871d284609643588329150221a44f441ad91aa518448e83490cad05fe271843f12362c7c25782ef0696040e26d8704817f10644298715122a139c18b8a37069222341d4817d05de09742b68a79064a508c3d88fd50e3a1c7c2258117022a17cc2f68fdf0f661c243a4874702fe520405f86390d5e1aac08181ad0c520a2a38ac17d08320c5c38a834b087e28f464c8fdf0e3a15b4a118a7e8e2b05f421f841910a6246a382c3290815106618b819502fa111421b8a45062e05f4429834d083119fe19385ea8833136422284370832248a32bc3290bd712bc32b4395909a1f2218bc17d062e19cc2f5817d025619fc21b8add152a042c1ca8a628cff2b9454b839510b106be19785cd035d0c5e2f5817d062e1c1450f88ff15ba2b5433f85508e0b10dc57289010aa21d7c7f18f390612299443489ca862f05f42f5945f062e287c56a84e3095e1f6a18bc437062d17ae0be884d0bd619ce0c888ff086e24022f5c84d0bd62b5447f84a5143d17ae0be8437109a2404510845b86b2136420cc4af070e08fc96b4387895e41ca10ac33d042a1a2a18bc12b108d06e60dc8adb086e2b8a0dcc43f088a2b520bec775037205f418b88550fbe0e1c1a584e70a0a1d9c35e942308320e34505441989ce14143b386bd069621a41c68867134910162e39448870f1f7c46a88df069a139428287050ebe1d9c45c8fe30d7a02cca2494230b7a23349d288a8862f05f40dc8775062e13642b684af06fa280a18bc17d062e0d2c27381b90eea13f4282947f0ec21d9c35c86bd284615b425782ef0ee61894339860d14110c5e0be81b910aa1dd446a84d9069a139428287670d7a508c2b688cc82fb06e43ba84e5143e1364282875f1fc605f45148705132e28a479c886913fd05f60dc885511a20d643ba84e5143e1364282875d1fbe05f408a81170ec21b643af935520ea15d436e8829090612bc31c856d13fe0bb4510802b8e7a059c26c83ef018217ac38b845b0e2a1acc3a68103070e05940158404837321543ba88730372106418b946088330c5c26c84af0ada0df44734317895e0f4c3fa41b990e621543ba84e528fe14142fa875d03720f4c27285050ece1af43e741b98eea21cc42a834909ca14143b386bd284609643b086b90db21d743d9838b07a613f446488b711da12bc94b81b90c7a0d143b9827305e60c5c3e8862502021062439c8550eea21cc26c88ff094a2b52439c77510e61394282887787a61d72439c77510aa1394282875d0f6649644804125824a0a92431c863125d21c68408a9490d302cc3d14057815e078c11b805690cf0c9c43048638652218625782ef293d2176193834d26e921660858a6490ab21343ba87c989fa1a8408587c890a713e408680d1019a08bc29f830d015a062609481888eeb06543ba485189f2117408692c701a2037c29f484d89fa21342d0410d89f2118c056862c821713e4085810d015a02942b38129030d043627c810b021a213e2b3862c8eeb1dd409581911202234447f84e3095e13643c0c3570bea2fb434b410d867604340b5477589fa06443ba8a9511fe12bc42682890b42517a3bac4e509b21dbc27287810ee9168627c8675256640e496182e107121682426c6a106864b0c87485a0909712bc14448498bce2b8a423c707152d21060e3804d00923ac241ec5a70b3520ee25a8e60907335e411e8d628e4b0ccc3924835a8fa08b2417c557283520b617e8370904f149c813481b8c1a399a40bd01d1425204683b84770d1d06363048f7c824b04940c647cd83fe1f340fc480d8c82295a405c63d00c623b2403d11318be320c0ab8c888fff148c8ed47f98fee3e143068f8e8fef18243098f868fd33b1c0f147e791520e2c45b47e18466158c11647df89b6136451f47dd888a0e2a3edc50317e21d723e7c38d12491f362ae859a8f9304ac17d878b1c9d1f0602290768f6b0d2ca1147a785f61e2c72246dd89ce1b722dbc5b70f2f02541fb478b85de0b9c1768a528f0f0d343ae8ffb0ecd1dd634b87750bea4a5c5064783869a1e061ab948e8eeb4a5c54b47738d4a21aa3b7c4af17d90a3e11681e30aae3a1a13dd07129490156147827b104a149c02a4211803a03dc108441784aa105c41245df86c6177a3b6c3650bbd17de23085f68ec70d8495c475b8c822afa3abc64112b50a2627282888e574ec43dc470f8bca2b7a362c6c514911c1626d850520820c2237cc641137d1bb632094f28dc7190455746cf8b8e17244f146c98c2224ea363d40d123d1b1692c8b20839f073c68146c39cbe1b062888e52836f06dc55e46ad8bc6429a342c1b715811a06171937a8cd70cd41ae905e8ccf12bc031439f86c60e7c04790fc8ccb435c00890388cc717d421b925a8bd313c42f480c519321b8c416465785de102a32ac60928fd193e21f85e528fd18ee21f94cc89db1c743ae87a506d613b4334870e8c2309cc17993608c17) (q (ReplayFast.packedGroup 6 0xa241bf809b0466031c9cb85b11ffa1884816943b05920afc98386608e9b049438e45eb869a065443041738f920024015817303221d32173c5a514c505ce015801b0f92002417388ff09ce05cc2f581b9294905ce3e484af005606e40b942e78f92002401582e70e9b006c47f42e781660cfc3e48009095e139c3a68a9502320d4417388d30f391d363e4802b24e609e4a2f80bd28ed1c1e1718a568bd71d747ef8871210217ac12f8ab28cff41045ad46778c7a10fc5564673904222c20b9c1730a0d18d631a875e8c9f1c1c47945eb918242044dd42a38c4a0a8a284c5cb15e1002600484f912b200aa20ac4e5069a17aa202c08501dd088e46485cd125d045e4f885c713dd02e61b090c6801302e400481950445026e19f80b3201e0dfc2eb40098ece1af43af8fe30eba1ecc05c809b0012045a1bfc33f040e02cc3f0411786fe06541a6811728461d3a1bfc4370ced045e2b681168513081c1a24117869a065426c8863080a0a2205cc7c90012026c05c929911dd026e08b81950136088e26c8161895e4d7208bc09b0f9202e626c84af09ca140c33985008137026c08b875f1fc613642028009005602e4939825f032a136432788c2817302e412f88ca822f026c0ca87670d7a0024015811710ba49cc4644117832a136405c84e5069a19fc0ca828b119502e61b0833f040e02cc1a2900f04f2088c06780d304ee02e4013409b8ebe00243e4809b1fc61cf408b890924e640e445e890101321f8a08bc3091e0222f204dc0090f92241a031c0cf01a6009a004c4d909ce06441bf874d0322139c3ae8fdf210218f422287610d721d7c7f1873d0f9213640b08509080a097c3fe8117022a00244e28801095e0bbc20a806309b203043188403006e026a20ac5bd0c26105441240098ebe3f8c0c884e70eba3f7c840863d09b210143b386bd0ec21b6439e802b09fa0cfc10380b3068a403c3ba8eb1020200249e78772801316f40c8834b2846136422287fd09ce3f7c84084af107e064426c8a590c62100c060803700111dd60c8834b28461dd4803896082c31d343e4819109ce1d747ef90810c7a13647e98a9680131e2c0b08165022e045400486bf076201ea3fbc1d3228e1d923a6c19109ce1fdc3a648078d4a1fee95985d104291fde015819102e71d74092c3611fbe1ecca1b8699062208340eb81db024a05ca3edc3010e82393a3e4c02b09fa1f443e480490fb51fd694b88ac809340e41ae90330ada01223f1c5cb0c61012617e80490fbf0d748198781257e01f40698251049a534410785f88fb713f4335802a8fa30d743e7d04524e61a723e4c02b06ba1e040eb812d01a60934128831b041e0b643d8c64b0bf118e610386388f030cd481f90e90549106605984188513136414447758cce297a3a7d29711c11d3626c837e8cef111449142c79f7240da05fc6271e7900ae01580bf0cee1d340c882c711a91d363a682c7017d1d3633b802b0322246c27d87b71fc61d34939825b11811d3648d891d16b63c0446047498b4a239a33bc0bf058e02fc01586770e9e111427284d903221d2481c9273013222e42e588d70c621cf43af874c8e9302fc33b802b03221d3c46f85c71e0222e45ad87ad0e7e40fc04c87488e9f064416388dc8cef02fc16384e509b219dc222876f09f51d3625785008cef00ac0c884d90cee10dc4914677895e1394280875d0f6619da3a4c63111ad1d1e21b884a851323ec2578289086e2492382c4370f010c0e08983028d671acc39746bb810207f231cc33501660d14a29917e8a630d5c9c4445b80fa07f2151d01d1e7223cc47381110545107e396874e87a7246c21f8914805717fc01583d3146e28f421f94a50eba1ecc7f5929711aa04ac50843d387a6116c92c84a50f7a1c6ca5284db087e14c448d841f163d116e58984fb0bce12bc3de8e710e3612d429894a487a70d5c1e985f5070d0f4e1ab8b130bce0e1a0d7c4af206a39da015c45b0c720f4c21b802b035e291a22dc0bf0c720f4c01582c7086e116c0d789248c730f4c01580bf086e18e478089f08c733c0421b84d9058e230c2a884af0ebe018c7f18d450c710f4e25783d3005613f434e84b51ced018e03189bc8cef496449146399e7226b22f8c5a505f90f4e1e9802b0ff5110635d823f047a35921efce67047a38e21eec5c70b96232a1e9c4fd08ae39aa015c4af00550f4687a8fe8805700ac05f833709fa110422b85ff1e0246cc32b8e611cce394423a82cd104a174441e8890805700ac1e88445086e13645228923035b12bc0d643d1888a10dc26c84af0256407455d402b817e1d1c3a483dd095e141c3b086d90eba1ecc7ef875f0bfe136424184fd07a20f7c1ad8d450fe20b6c1e988dd106e291450484e728164c8c2f8936300ba045431c802a87a712bc283875d0f660f4a1efc7b30cee0f4e92c83d312450f7625785ff09b2120c27e83d10e0a0d6c3f882f5071617944a443d1875239c41ef83d107ba323c72c8e7b00b615c401892068e9315cc05f4747895e20ea38ac5e511ad1c161c585e5102d1aee776823b1b0919de46e80631431198e193832913d1195e02788108c770d5c331441f896a107a1ebc33d07ad008e2b18022882f18543fb4137826e201a024c049082d18a6271863a80c3050c0304551832215422f9c195286917b60f586768897) (ReplayFast.packedGroup 6 0x8cc11ac8f3102a1d22119c91d123613f424488c116b61e943d984fb0cd62352117c00900ba08bc26d8b190466169413c422f80ba002411a84a7292e1d743af87b31fc6491411782c90c7a2ad41518a9485930174a4b87670d7a1d743d984a7059213ec1838add147e1b442f986371306112c540430780ba525c253875f1fc60b2415185a500ba150c53142c995b605cc58f422f8012017411a94970eba1ecc922875f1fc613f4117863d156a13ec5ad8a1124ee26ea117c23300ba002411a94970eba1ecc1648b1f09f608ba164c23300ba002411a94970ebe3f8c3ae87b309fa0b2427d8b5b091204544cd42c989fa150c53f82f10d3a0dd211acb19162e2c3c3148f0113c508ce02e80090466136ca308b1f1632046c9ce85e5162908ce02e8235094e0afca4b891b123a1d7c7f1823311fe0a8e1a694490c1241ca119c2bf00ba525c3af8fe3094e08ca11ac00900ba245c1ac8b1709fa08d434e8ad7070e2d742f38a3884f32a04046881515690326922811d019108d60b98b188467247431f82a3046908be08a8a3e837312bc2c341ad857e193a093c2a502e102362a38097019a08bc29f81db061e02b41528127011905fe46e825f1171058613981110f464f9417983d680bb01740ca84d904663c0402e800902fe065426c8161032a136442e81950df212bc368417f82fe017400484af04e60cec0ca81b904f20d843a1836709fa201c0ca84d926ba1d7c7f186d10c6e06b4225893b0612263a0d6c1ad133d09e64cf825f149106e626c82590fba27d20b0c7210e3605820bfc05d032a1364004817f046606e426c8195082a0c9c93989ae82ff01740ca84d9001205fc119c4a70c7e1b420bfc34d09ca06540bf81b9832a1364192841482ff0a2c545416586b605ec3f840c98c921d5202ec4d90012139402e80c902ca11140bf84a70a021d743af87b3060e491454b417f95322b7c3b48f010f6e273439e8fe30b960c2431892b515d5059631e8ae9102a169453540c980ba139426c80090192151c0dc816502fe129c280875d0ebe1ecc7f184fb060e288406a87eb04f204842d6837c82ff15b408a8a2282cb151c2728ae915c6129c2768a2701aa1fac13c812113a20a9495e903915e1032627284d9019211140b284a7057e14043ae875f0f660c1c4804165888a139426c890303220d64a56936b07161b7483a86370eba288c05e85e31fbe502c089901512cd032648382bf15d1017627284d9001201740c8817f019205942228f010466129c280875d0ebe1ecc3a8873d09f60c1c9228a13137a1fac2e58113207e0264204863f098d08ce004817f00ba06440648f0106be0cd427e823301aa1fac92891b326924184076807308ae0dcc12685b9204644d42fc85810d3a209486f847507d508ce0b2844509ca13643b783d282cb139426c863d02ca129c92288150f7a1c6c28084370b4a2a12064c4e509b2002411984450192129c280875d0ec21ecc35c84fb248a233c1ae87f50c423f6447040c9801213641198445019108ce31e8929094e20542d2880a82ff01740c88009062e05fa0d6c309149505fe41084e509b205fc22281ad094e14043ae87610f661ae46a2863a835b2084459417f904222da02ec33509ca1364004805d062e05fc222936b07161d743af87610f661b640d684a7060e491450987eb21a2044c16d8ff9236506b6272936b0ebe1cf43ae87b3088a13641c582330fd60e341d391b3207e172c830809900e618c41b986ad156d05fe18b84d90c7a0d4c2f5831702cb18f426c87471641045606a809680bb1394004817f035a4dac3ae875f0ec23f7c39e86d90592111426c838b066a139400484fd0cc2434416d87d100ba032642588f480bb111426c838b09ca3f4c84093232816216c4df805d022a172ca668ac12072435c04c81010812101c25783f102ca032401886af0da5198650a908111b106b626c863d06a606b42f5c4a70c924d5a0d6c4d90cce24a20bfc4e5001205fc9b5875d0ec23f7c3d986b9104217ac6a281ad116618ee31088aa8bd7208422284d90bd60afc3f346218c7e1a44176860d28a917ae22284d9071623647e98a4082ff139426c800902fe208425785030eba3f7c3d985eb057e22da2f5c929035b1a640eb878082ff136400481ad094e0afc0bf88dc835b24a40d68a4889130d6c3e7430787de40648108489060e1c5a1d3c9bf0ed227aa1c6c0d506be0ccc1038bcb21ca2ff41c6902520460e9c0f29372846708cc3b48a408bc34d24072456d95be18ec05e809689db136438243d3a52e08ca1c6c0d527d61faa1becae50612272a18bc5470f010b2632881b2857f0d6418b4233942a496455b417f8c7e524a0b9c329069a1394a50838d09da1c7c3d98fe30bc2520205cc2e90e0d026e2f2939c80570c9c19289aa801300ac00d81730012026c17780b924e605fc19383250ada26aa0bfc17f032a0dac430871d1fbe0f4c0ca84e7210219da05cc00902e6026c05c417f868e0d2c47940b9832a13941a6828b156a4c5448e409b89fa00ac3e4809b24e60d0c33a8173032a00241a686a510d64acc2af85db041e02e40bf832705de21845e4874d07a505fe0ca89e713c226ac257843f06f9026e0b9800909ca0d3404d8663046606540bf828b162908ce2f5817281371f2427e86a700560d84103833f0166)))) (q (q (ReplayFast.packedGroup 6 0x190434a87b90f7a1c4437282b70302072405e82510bc6030410b8085025b53442fc40c38cea06dc19b809106ba435c05c80550642080c19581650186179409640c3865640e404c80c3033610e4096cab9025a24820cdc5cb0656066c49088f709de1da496087b70986203a0cdc5cb0656059c441835909e61edc3dd819b0d524b0437e873d0f2609c455c8221080e18641f781a903560e3c2c885af083d059648c8ab1025b059c27992c0818706dc19b90d105b6172c060c2c90b2612c43c787910f661ae444186710c8223da05cc091017217940db83372536261a05cc1b7066e4a6c4ab903901320cdc33a897f0b960cac45a87f3130e059c441835908721edc3dd80b90dfa1cf43c980bd0186030420382c902ca080c11086a90352495413786b2812304b40468091036e04b41af8337105902460db812d048a0cdc94d8091136227944d089ed138220541ab89f3017202f48cb4091836e0cdc096835f06e20b6c94d86750ae6435c81c844500aa02941908225012220942dd86251006076c26f80d100fa463403981fd0b1e096c3368a16825b085409688c6842b08544f289a106aa03144f64215892e06dc19b929b04ae091410a4257936226844e0834f0c821ee438887c2842b06dc19b929b0716220c32087b90e221f0c1e941b784d60d0ca2d81b704ae12fc2e88a9b0686501435286410d164f5410a4257953629a416f83430d4a0bec320868b06ee08568a08f44836f06dc1b09039014a0d0ca2d90d70d4a4a9c34583770856076c317862b03ae095a0dbc26b07e2273a024c2150092042c0838547036d08560248215081215cc0db4409811a012210ac049042a0cf604682fa842b09ac53482ed274506de32893c50001012602488c7036e4fdc13589cf284a24f20dbc4151341012619e81b70092085490088b4867b012410a81b7088a1f7c45a41b7809204b612d88da809308540db8049025a480498a895c836f04b498a838a809304b410a833d273e01240db433d825a096c50b8c4b140d09162f3942e825b08541ad83370cea208486b9039014a0cf4868840903b610ac0eb812d02f6094418d820f0f620912204d39f13150cf610a8821092d0856135890527861024135890504e60cf4135842106c21d0c9cf8ae70d4a21ac3fd821520aa192c0ec829920cd108613583f0881309ac4828a690812312c54d440984d6102448286a50fb60fc457085e51fba3a349ce80bd204a408c08987650842192c2444409920a4e7c5734347868e063c340426b881209ac8708b1a8983083c81744bf867a4f4a24bc25b12991026135834304be516c4f243a785de13121c5c25b142d0916190824505b109ae1b3826b071650142048ac3074e24aa204c36707165014135825f1382231c1d3c6a50c8221ac2d090d70ca21f947a2438b84d60e2c12f808d12550e2e135808d118d09ae0c7826b07164c54561438b831e09ac12f93f684d709ac1b383f90d4a0e9c4fc8a8d04b20cf41398a4d06c20e2a1d3c26b031e0e9c12f89b10c2210221d3c18f04be0e9a1c5c7430ff509ae135832505d20d2c0c7836b0e3a3f7c1c5825f275218f21c5d04f044e2702135c38b06c20c941b383f905d20d2c0c786750d4a0dac38f870906864acc435862b0ba218942af849704d64f82244c3610fed112e8be82d8888b0d0c95b884087170c94174834b031e0dac38e87b307162934a068a42871705d41c5825d16450e2e3b8838a886f1d641b54415894a27b2204c25f12790fc612d8a2487af3a241b48f3e87a726c412d8a06874f27b42f489a0871b09744a6438ba5a20dac1a488da870f0cb47df437d9fae3aca1bac32f09ba3efa1b9c08f01b50c5e1ac83079abe4a02181d3bf06110b9e1f785e509a90b2622185930c310a8e31b877a818b179c1f784390189062627c8188818b03143a2427989ba4a72083c33b23e2041c09342359abe4a22117c32726bd06be9d092a2835b00048048e730cbe39f2088c60f1cf50326a428bef172502e61f784d480130174004822f035a06bc05c819515ae2a5440a90d70222298a05cc05d001208d40648ab3152a169427280b914ae0c947ea85e51559032625384e506a6192406484bf26ad08d658b8ad724e608ce12f89e2835f01740d681af032a064404688fe835f06b411784fd0d4a06ba0d6c22f00ba00240d68233046a0d7c253833709ca017400482a304f21ee43a982c9097e4ac4089854503090b2602e85a5059109e631f82788593129c272863f04f21ef438d8501087e2ab440a8a7884f3491480c8aac846b2c5c5578b0f087e17943b487b90e222abc1a986e3109613043a285a5017a29ec181918c846702340d6c05d001208cc13c805d035a064411a41ad894e13940d684bf273e03244794279922e21f45574233845e08cc02e8279032219ca13cc05d04f220848d99039014a076c16487bd0dca207445842c989f60b2421581d710250b269cf88d484f3246c0c8939e84670174004882112f908be02e8009045e06540c8823315ae23fc0468a95102a0b9a119c05d001208cc15182c9094e09e455a88150b4a2a0213cc4db09ca3c0413c9245155a26ec21f885e85932c645578f0106a62c3c4f1902120362d6a151cb17156620542d28a7e84f3136c3db87bd1fc61c6c5ad8501087e2782119c08d045e064402e8009122e) (ReplayFast.packedGroup 6 0x9ac492410d816a02ac046945b1fde393c29f92852599040e00382e9064a4b4438e87b309ce4a8c31b8fd50bc600841a58193017a0e5408983670b4a13f435283670fb6393c80a82fa800f15b400340e9a5764f7c9f840078372001a04eca93153a125c4db405d891a2732003c009004203a402e8007013a2bc454f890902324e742f28ae4813b169400480b51d6213f435282fb0f1612bc43584751e5d0176870805c800f0234003405d80362baa003c0e900ba002401084fd0d4a12bc0038af112122bac25a838b04f62b92003c0b501560a9c11c824310d64acc758856b03b2189423b84750856076c0298f5f1a7e001c6c6808b006e02740cc40e98012205407490e1153d03a60468815094e169402e8009004208e427e86a5098e21ac959834104860d0c22286250ad6076405580b520aa076c23a847700a634fc76080071ebe00dc2aa900c804315b4004802109fa17fc07490e10d463a3408685c481d317fc00480e9004205cc27e84e1094e205487086a31d1a07ec174834d0206023450d41fb944e179451040e98ada17fc00484fd21c202ec3518e8d0bce17d4138825913dd039e08680e6804300840fd84e502e615b407488d083f715b42d2802103f6238c12e88ec83f7139401080e90ada00244809259061e1ef438d8507094e12b448184b511f903a619282e906be3f52010c02102e6139c004856d01d207ec25a82bf064a50d417487211faa1c6c16684ad0a0e10ec2238a44857f0024273856d01d207ec25a8a21143a10ec256857b144d07ee2b6817314460c9417485c51fa903a60b985ef05922062010c5a501d2136c15f84a5001215b40fd8a8314ca12d401084ad14e107ee2a880e9894a1694004838d03f6131425a835501d209745934355950a29c427d84ad088e5262074c009016a3ac4080835509ce0c94174825d10ee064c19080bd095a1b6c283807701d1131612e8b2083f712942d285ef023607ec9ce438d894a15b400484c50ae612d4138838d1596220c25694988ae715b456f44c58ada046c138939c896b02d422884b48373136c27281b887eb02ec004427b84f63faa1a7c67f09890cde188914c830302d4219834f083e0fd40c08337125112d620f83f5030312d41c985f703020f9a2a8c6350aa115b695080088ad3161416a454780d604c22a1d11119da05b2276c191032a2422263ce01273e242221fc06b01d90d7e1af84ed11b90e36263838c887710ec21f8a3289ff3e6474684ff1f6114ae2ff8a2120f2289a284c63f0ead064e0c987d486170ca426d84e70616195482344898c9212220dbc865036d10661b0926c81230cc4048440981a610220dec4190c7102be05781bc814705cc503405d87f20172050c0a30006028224bc4e1092d13b61af871489c7138c10e8d1489c7300c75f44d98b9a1422185c4db0615090e1a192b30ba6090a211c6e5084513567c28f49080234ca24cc35909310f5644185e307a9131e223843f15950c8657f84a5146505fe190817e898b138c2b444c389ca0c3c28044bf9c22121c7c044a384363c7a24bc4a305e112365758b5b15d11226395924488432d6ca1387a4881727d436789f6833b0d2c19384e70a06102c210819d0eb9108619384e70a061e1c12f863c881f1194207409da982027220fc45121050fce1f985f885334fc414c92ba882b171c851440980fa075403a4407872611441f243f189163822158c2f305610f4e1e986090c1a3e821e9cfa70c263e8a0dec207067206f21c7c8a318f10e36568843b15c50e2e569844715e10d7e2fa85e712450d4e85d80ee80430d54010434f869e244421d8922869f10fc223890c866f10fc48f43218642097412c88c88643241c12d88bc861f241c21f89008617183c30a8fbe85e3136c5ad844724d50b26513843f144105ce164830b05e20b240b9830b254227fa185d0a100110bc602e8a028593002495085a502e629ac27d87b71fc600241458a6d16b602ec4d3428ba1c20022073d45b1fde02d4186808d0a5604240c293b301cd07ee2f38a84804b07ec012944a84e317d4424417384e216940ca800921c205ca138c5a500120b2487080bb032a138c1a4828b04e10b2687087ef150d09c612c89b484df18fc3ad426b89b6525a0b9ca0b09b605ca12bc0b501d508c6313866f0f321e6c3a88fe3091908961aa927e819f14948c240ab819e02aa086c52b0219088618791c0842b32bc724814d1b7508160379065267506de6d48d9d0292317a0d5ccc9077251920d4c04f0731066e00693208303020c03f802682fb25a41c6899082cb0d2c0c7817c818b0d640624049a4e60122096c23121ad030e0679294818309644a640498b4a01244c88049151a0bb44fc832b04d62bb419b929b158619041a9826d0186293410280c112562c8c2fa90e30ae62ca2061c8151652006c29d892a818309b40b3830b0f8501262d28048817302e40ac814318f902e665881411bf50246178827328ea167498385830f8901260db92a10091015622894688093024402489b100aa270440a864113e6006c29d88c680ab06dc0248337253624f2024c1b701220d7419b90d10092006c3f580b905fa435c222805520c24d243a1812d270102e60468049836e0cdc024809121a20d7405c82fd05b6435c22280550e86030c4758a7d14b60d6427985cb0232)) (q (ReplayFast.packedGroup 6 0x3d0a1b2c2ed0461061608c8627030909162d2811e830b0ca422483950c621c7a04bc2b900920afc3518097048a17fc35680bb0b59025e02486a301aa0d9402482bf00363c0404b81850d323fbc05a85e08d5b1ab435745ad88ae16b47cc46af8bd6097426246ad84b6097c1aa46a98ed2161a352c25b094d1a662ea85dd08ae3e542d6c43d088616b2348c9d716021f2c53842bf857e19cc12e82bf057219cc12d8682857f1a4478082be8d230ae412f85028d073c044e346818c2a3e5a33fc59312e519de02580ee8ce70ae4331466fa0721a7a073c45301cd198e33982ef0cee127c3379213069a29043318a2c8cef19cc337849f2426097c33b839b1e02267a33bcf01133119ce909849f143a19bc511839b144119be4288eb28cdb012427046678092177435185d51d1108c6275863f095608c2331c593006919867be8eb91f01197e1a582c88cab148c9f6464f8c9e268c2e68a3c8c9f17242e3899a8c93382c78e813d1b8d18ee3bb863b10da31ba31dc153212236721c7c63b071e057c0ab8c5c8c7731cc6fb81551b3d0fce82b83f28c7307bca4a43dd87ba23042e4891c8447088c48d46358236047447c4631897a4a0a315c0b91c9518a62558ba4842b08543148c8d029e31aa314c15302b236b215cd1d905721886024869c8bf30bbc17685a509f517de02486a6888f125c253825f088d105e20b87f90c1e185c7da44ed8b92131220fc38b1932107a159c3c30bed047e276811f11da0ae41594007800e4ed2122c007048905f6003817c8183001c0604049800e012215dc007057506fe00381be8bef001c98f45f3800e249a2eac0070ba917be003921c8bd7001c4d045d3800e236a2ddc007149d16e60038b2c8b5f001c58e45ad800e2c42227c007089d1136003844c8b43001c50b4591800e2a9a2c3c007153515ee0038ac48ae7001c581456d800e2b9a2b5c00716511546003890e8a7b001c482452b800e24aa283c00715dd14160038ad88a07001c5674501800e2bb227fc007136113f60038a7c89f7001c53444ed800e2a32273c007151d139600389c089c3001c4fd44db800e231a266c00713d9131e00389e4898b001c4e744c3800e27e2257c00712ad12b6003894c894f001c49e4497800e25a2246c0071325117e003897e888f001c4c8443b800e25d2210c0071649107e0038b228833001c55c43f5800e261a1c6c00714750e2e0038a4c86ab001c512434f800e2c6a1a0c00712410cde003892c861f001c585430b800e2bf2182c00715e90bc60038a7285bb001c51842bf800e276a08fc007023e2a3415f8a6b1fae4e7c16e411f800e2a340c78a6b066a3f5c178851724a22a1427a8a091512047c7d58a5c85e3001c546818f14d60d649508a7f1fae3c044d9869b15220c1c16eceb315110afe1b38a6b069a0acc47682bf15120b2694087bd0dca522215fc007056623b45468eb30966117422a8a75150a001c54684f514d60bbc0c784b1094a4db43d38e4514121c7418092d1275a0c9c4d942b394d6001c54692131412096478089b28517209c815427b816650ec19f81d884e336f41d78dc684d746cc34f4243831e0a7a0ecc207287e403a0dcc00715de07640dc84b315d507ee7d88eb91f6507660ec8aeb037306e4a5a8ad283b3001c57784f5239906e60038aef08aa12e488741a18f9a168a0cec30d23f50656437821b043a343a0c9c58108310646245800082e7172c87640278152009c19b81708207001c45a40e9800e0b7204ec50b09ad01762e485c7139100265708007800e06542b680090176017407481030cf6006c06a809d139a123456f8ae90f4a1ecc3b480971531027600480bb0b4a040c26d84a7013a29ac4d3834f14c902760818009017602d4074805d12b2133440a808d083e0272074c007001202ec0c888bd2142238ca2d83230206136c4838b5b0f4a1eac3d787b30e161c6c0b989031202130c81084ad02ba0c1407441738206001c0c8890716b61ebc38d84db094e130a02ec56d0012064c27280bb020619ec27e86a300ba289c295899708a2287425682f080bb00242ff84fd0cf61a8c7f78173065a136c1ab827105661edc7f186830b7a017421984ff08e652fa02ec357001209c415987b71fc61ef438d85ff09fa19ec35184e50176136c7cc850110a2129c02e4193801202ec0c984e50206001c0c88907084222f20c9c00703222342074c0e9042d060613881fa821b14f43cc879b0f661c249578694820715b414584e5000e13f43518af10012516c85084ed01760c8c53689d315ca17940818a9f102a09b4575801b145217fc62387188207001c04684ec8043068422f4007895e040c00480b50ada008405580070b4a13f41458181011a1a8ca2d853f021a4a14171895083030fd408180070b4a064c0c088ba8327040c14580070b4a06740c984db04be2a420cec3f50516040c00385a513660c2c4da41938206001c2d28021033a060612f88ec820715b400385a50012040c2b680070b4a0a2c53684db09ca140c3af8fe307ea269c5ad8a6a8207129c2568a67096a2982003c103000e0ba41b38009004213f414586a3021a13942f987210e36064c24184b50302141428384db095a244a0c9c0070be61c8438d871d0f660084004836705d213f414586a3021a040c0c9892904d624ba0c9d40d0d8e) (q (ReplayFast.packedGroup 6 0x9c41da83ab1b7d048e0978123152504be9508aa10b222aa415f821711e204bc34d8aab09ba171c78089b9065e0c747df412f96ba283c9508aa1057e04ba0f2c0ff04a104be47885e91545048e554825f1e0226e206ac34d014d006e123833d07da0cf412381ab003501cea69839880370b04039812322ea079414c81c90036447c828812f01aa00748d982fb22820a0200dc2c100e6048c829801b0531048e19e8299048e0b0403981c907da162c0d580d502460a9407740d582260b6c097821701fa125426f84f50aa2164484086e10e22035415b433d85320b0403981eb067a13a427c90511bd50cf622e8298863f194455280008533091c18f83ed05320b040e4811305b60d2c19e857286970b043288299048e0c7c1f68aa50c46085c000433d8912164218fc2c10bda04cc175d21305bf015400c4299848e0b041d481ab03d60e02081c497031e040a101c34d060d001e313867b04fa080c1aa800705d6023435085a105f61904a0c42798d420cf472742038572174c0ba8007066a4a841c684dd282e168494d84ac800f174c279832d06aa0bac0c780071fa906fe3208586830b0ca419784c482cb07bc12840d7a586118a00cc5ad048a006406b816505be4a8419a816f03a2040413c417986a2059c28e820302f10596122801901ae05941c58185102a006c2b541858b5a0914280801901ae0b7c295818f0309059678084c304b2140208ac04904fd006614c801906b61fc200cc1150a0200640c7852a822b045402481be822b0a6447281150a5616b408f832d0a020d2c1748299086e05941c5411580920c7c08a85de863f0d8c14c903286370bb408f429986360a6400cc0190a010a6618d85010b5a0ca429582db031e1dac224856b05321c7218dc04906350a667ef8125083d06fe2dc831b0a020ca435385f91c9e0bcc0df80190a561dac968856b0e3a1c7c14c8fdf1fc6199c7f88516803304ac00c856a86371a747d5424d863643e2106c20d008e0d74126831106e217c44b18780835706ac1db85e0841b0934023835d06220dc42f8824d16ba143c18f820f041a114c1fb84d708ba011c909813308121e02225c081214910fe01486090d01104627187c702ba0652126c78106ba034c12685a5257e40ca161c14118d50af62939502837b09342608250808f0d740238335206646cc16182bd0e8610ac817825082f722040bd80470c6e351495081bd0572040c9b187b71fc61044a20845e882313fc18484fc835b0bb4257417b809220842464047808e01240bd856d05ea1232023c0471fae06b2023c04708aa06b60d68780808f15b417a817b06ba30ec208856d05ea168c0bd835d1876351481f8781254241148d9842b008e4afc22581ad04a201ac288850f204610fc9a98399019110fe73684ab096216fc58344118b2625e20d6c0d3087e112a0bdc17b0cbe2d7433d826b24261e04759842b08964dc4076417b8ada197c2298b5d08aa017c208850f0a220dbc909867b207e09ac05280df01c605ec10783f709ae442423780c9042e06b232fcb5d0cf61a72225c56d1a8a4afc069844a8adb0d84819444f889e15b44a089828adb17242e38936889f074449f85cd1329112e1b0844a87fb0ff483f9179089d146e2b6851a8c732be42e589de8adb1f640278fe4880b07dc31c8ed286070bc4313830e81ab19042c840a7864e029c1b540558572015478086ac812f114420240558cbe15b418180d5012e3c04266940d0f6e3f8c45084c700aa129a2b6c30305723c0426243038572006c12f856d060604542c343038cbe0ae418188150a0a19c685084fa8cbf0ae4024850704be3c04270463182364e7214dc29b1311187e2f285e712910a6e14d88b68bc317841da8cd48bc30ecc0d5c1ab077651922efc0070bfe1a8c7464517883e228412e838c816f114c05b445b9ce2323c0a48de4888b3794738814b1c95108e1af818f03010e9e1d3815d0286385a1d3cf2b028a37ea1cac01d07ed0df677c848b1bdd0d3e24284871c39089611283b50d2504ee6f18c8d027636b2164c4f3289d0aee2848000837f168c0df8e80836f21940db415f82be37820dbc1b7057604ec0aa8de08577322409f8c6e846317a456542258d260eac1db8cba833f159c8ab40218042067a0e8c5a503a205fc56d834f0226532448d811b044907460bf8adb023e07441a7869b163e0bb4118822586fa2c5a0e8c1d1123605fc56d834f1fae145c58984f5162e2d7451e8423044907460bf82b915b505fe1a7817f02c212cc58b417f869e05fc48d9213147a3c0412c89e682ff0d3c589817f08aa074458b84f5031e0d3422e936d0e3a1694a11811e83a30e6c57b417f869e188c48d8513069e0d3427a82c9162d058600c848306ce058431e81330c6a0b8c32185a505f619446fe416180323c041b382ef03a240e486b80a502020e9c1a680350b1e05fc45b81d302c2076c222845a83a30bbc255865f125e0d34275863f2556189c1224019872a00642ef8395003218f408e82e30956190c1a192c3090619441b385a521d2047c17d856703a23cb46b6870d206a14443cc8f23057619c200cc3670d3e0bbc1b385e1011a18f432180191e891786241808d0ca10e562418367009217e435385a5011a16e408f863d05f6189c1ca45ad809216e20d7c34d035d0e563218f450c3e) (ReplayFast.packedGroup 6 0x39140a48ddc87730cbc7a5428d9f063de43098f7b25f23e0432c828d1efd0ede939869e876b42341d041fb89ea07ec2878660876719fc4c643af875e39b41978e548763011403943af86a20cec72943ad86960cec7a743a9853222da03dc3a900f50eae1d48594874b0ea422643a387520e921d0c3a90745029e1d483a080f301e4053439d878e029a1cdc3c9014d0e3e1e280a6871b10f4053438b886a029a1c2c3c3014d0e0e1c280a6870312a4053436b877a029a1aac3bb014d0d461dc80a6869f0edc053434b876a029a1a3c3b3014d0cf61d880a686770ebc053432f875a029a193c3ab014d0c861ce80a6845f0f3c05341d7845e075a18fc453231d0a6e14d845a861f0f041fe430b89ba1052159c03105650c1e1f0919080ab198c02a43058ce60152181c25b04be288a060c0c1094d0bc612f825d12610b9608f8bf313a10b8e1a78e1309163e920c8c19110ad0b7610d854f0476099438086ff0efe180428f42cd8bca0fd2111c3dd04450afe008813684e301ac9d9918b026104f6138813d0c750326053859b01910ade0a6815119b10ad65248161144d0a6e14d815b028a31f214dce170282336200bc00f002e021a14cc593014d075e799860f1e3904460eb8110812b02540754281897211c423a812f825e029a13cc3db02fd09c61c7881f027e0524630426d86be046c2e2426780921a6c33c42558c3e0a6a123ce090c1e385a118c443014d08be30b860d1e410896483811b15d104f609e814b028e319a10bc3e32321075e30b881a837b399430b8e78835f18541fd81d08223044473141ab88c211fa0bfc1f50b4505ee05388451cbd05e61cd80a6800f001c2dd4169816a03ba0b3c3ed0356029a095c3e9044a029a092c0c9014d042e41286250215048e275863f09564aaa086c4b1014d042e17684ab0c7e13ac08640a782164a8405381af11fa085c091939f1599048e053810b0a66140a085c123014e042c568412382163c044ee82b9122205a457b410b82160c1405385030572154410b81250216029c2818123240210ea092c2dd0bd20c2a091c10b05e2029c28182b90aa2085c182812b024a1e94024830f065a059c0bd835d20b6048c16d826d02f1059e05385030f660ae42a8826705b904ae2e38280824b042c84782808217042c09585a5024a059c18494331e0226a2092c7ad0e7e1e940958125207e026415c810b02fe1374851890d0f663f7c09282b9042e4a4ca059363022618dc117417f8f66049415c890b1fd62bca095c125057204ac4898af91e0205a44ef41678b4a423c5374125824a029c564812b15a6042c78085dd1596029c78089c706121eb439f87a5035e23f40b3817f09ba13c421c83ef082a100c2648e6501320e0c22c851102da05c419d810f08f2095442141af814e091a0bfc0a702fd04ae09280a70d3604ac0bfc247042d04ae05381250d362b240958a1d048e08c447e412b824a029c34d8ac90eda06bc47e410b824a042c34d80a71592172c341410b9e02042a092cf01024a4a9c15f8217014e3a342f282cd16ba2b2a092c2bf042e3c042ee8e89021718e42e385c913a9029e08580a704be04948708f01014e0afc45f81af13a9042e1b3869f1e02042c80280a7069a06f4177836b0e3a1c7c3d98fe320421694348410b9e02029c0de90e106ee4a9c41e8e8d0c1a3a02053c10b122204940eb8aff09de114c0bf81bd02562c3419480a7068e09e2095c10b122204940eb845304e205fa085c299024a06f41b3921302560b342ff812305c6392c08582fa8533058458242798642277409193ad12ed09c60d7812483af04940b09266837b085c0de81d6824b09c4024830f0652154409287d30ae50496024830f065215441488123042e0d341b385f906d61c7409282dd094a0c2a138c04903ae0d9c2d282ef04f1075e10b81d7011a048a0ebc27103ae085c9098f01053228d412c89de85330c9432082e5069a189c15a9243097a1adc0a8928684e3190417282a706ce1a842d282fb060650620ebc2170b4a3c049098a0104b226a20dec2bf00923c043b689dd04b228ca0d7c16902ea085c18f81bd03ae09f40d741d782d2075a0dec1bd03af3c042d289a8837b05d410b84b308ba13d49b6871d0f6a1a0a0d7cf01138e26a470089d882d305a40de87b72512048c0d7850304be00620d7c821087505a60de8175042e1b7ca0581130f6e13cc1ac85a5035e075c1839289014e1a54091863702d22b3419a929b12e5075e38f86df02ea085c53b94350532326458041af84e206ba0dec175042e3f8c18481bd1fbe1b9438e87bd03ae0c9c9cf82b715963fac56842b7809205d410b869b056e47cc2528afa863f1a6c8f9912b063d0c9e0ba8217064e1ac218ec45d0a41075e1878175042e059c2d28a77286a2b4c14c83350a62048c94d8978837b3f8c18481bd161a06f40d7c175042e502c08984f30092169408f82ed0656207458284f5096605a429a8637035e2b420decfe306120a047f1830904be096c0ba82172816044c99180bd05324e7c9d48123068640e487482a5056e2b3450e816906c2075c0de42b7841a1a6c8f98a2e853328d41068ad285030124187427182ea085ca05811306b23fac9b192810c6e0c2c117c16915f5029e1a680a705b60c2412c822f04be1e94091939b1465091e15f8ad0825f))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc1e080290802408c12881cb01be14441d2428b803208ce2ad85590fb108c62cc83830462169c34f4231803243d40f681f70aba156c2ab85590b32163c22c88270fb2072e13784a91d9e3c2c11e8032826b00647eb82f50ca209bc1e040038b320c9c2cc85590aae156c0e5823303a20a2c02f84330aba000c0fb81ed02e612240768231069e006464b8ca304360d1c0338713197232fc28685b709ae1f64230872918c604e41428c75023e01bc1798134800716642ac85570ab6072c11981d10516157400181ef02e608c41a782ed992e0bb465440038396166411981d10aba15642ab855b05160e2c001830285cb086c1724303905e15742ad855706060ffc1e7821b13dd0c0e7558d29043227ba001c1f901ba0c0c0018d771cae3b7c2bf806723a90c0e7208ed11ad615fc033823b2166063c36a4003800638dc74a82ed86d2086c14182e50532047a001c1f901ba0bb47138d4f0afe08ec3d0800300650bb60fc80dd05930da4164888485cf180491b42c9847208ec1e88838851710cc7b6838507fe07dc0f78d2b1cb63c5c77180dd06d215fc0338d131af508c61a78c8483ab0d6401a41cb8866156c2ab94bf039616641188f0100560e34118825f15a900ae01589c88397075433d8599071a08c42ae855b0aae1564780844910420a2c01481cb03ee05ca0e5c2990396203214cc2a11fb107562cc82310466075402485ae83ab08cc0ea8599071a08c42ac92cb162908ce219855b0aae52fa0eac599071a0754024842083ab16641c682310866156c2ab855904661a240ea423384661a7c2ad85570ab21664939868f061a0c44811838d0532097c12e899c8533093c3b180ff04b318540b942338b4e06e20eacb15229216ca0b9c327069e32f207cc3f10a220eba062cf0101aa043c04e903f0572026407c81730b4a03120b9c9eb13c623144fb873b061503e681f91b30d361e5496583770abe11dc23a82670a32038c06440c581aa027415c810f1e0217740b980c51042194407c86cf0052096c3764173841a027207ccb1902e62b02062c8b312fa25544c7894b06560b2204ec10f018a035478089cd15ae172c12c8903013a40e438781d4813b031412c890306b203540878ad70466031412c890309e60d6406a810f15ae3c044e685cb15be179421c809d01da1a5c3dd89670f26021414c8618813b03540628f01139a043c56b85cb04b2240c56f85e503aa0d0c86b845501c6027407c41d586ea06e207cc65725661444092843b1d7633a204ec0c51e02273406a8adf01c6043c12c825b1446259c2f285dd0ba2415c170867504a2075415290f701f2027414d425981aa031478089cd05d60c0a119c0bd05ce2b7a087c453016a031487092a10372428406a8f01221e128426440c586ce031422990e10d3e443c8dc8430818b043c06a8f0104be27ac06288c504ba0c12062d40d0f7e1af43de86e5018a063c11385cf133e26fc36489ae821f0354780823281ab3c044fa85a501aa2cac0878ae905da096449442ed85d6130212ccae9023e27d4195818f0b9e0a4412c871d0c7a29244c687b307a9043e34d8fd70961035608780b503a2169408f82ed1e0227d418480d50f4a2ba43d9820d0d89043e2d2811f207e05c40b68ae9061a0c44084810f09be24a4261818f0c16173a26fc4f7109d035605a81d104b20354524818f05d624a2264c9cd14ce20ac4b380970531130e78089f509830964524422789e2089a224c449162a172c4f844bfa072177225ec96b031e22da1c9c39309720c7a258d0350a3112a67de8fcf057a40aa245c12520ee11ba244c327069e33121c2c385199e0cf47a7447f9eb20d5465f44798d0e3882237c46f06a20dac66b446f99c20d547d04463991a0cf472b445b99260cf472f445999de0cf47b8444d9e06365c7e293251c450e6e1cd8cd7197a0e3c670439b87363d5c1178f6087370e6c1ce8fa0889317242e389e08887074459385cd13dd10f621d8cd7065e32f221dc33d06aa3d5a21bc32f1ec10f0e0029491007a32da1c2c385069e33021c2c38507850e5e292839707ed0b0e0dc805d086e274209dc13b0586053409c8c7a85870b0c6d144378b9213640e844358a2233540a88c8a883f0d4464442bf81ba0afa20acdcf029e3ca2206c14f02a204e46fb43f187e20d2c1938e5488131ab400c44039e3a0cec78643fd866e04642bd43f5a54202cc14743f19ca20cec73143ed867a334a1f4c2b91f5604ca1eec4871cc10f3e2ae855b1a21048e09185048567185415942738aee109c3078272879712fc24283f0833b067481643c998a20cbc62a43c7865e32121e2c32719850f067a8833d19a10ce60498338877b0ef41e043c3864e333a1e0cc850676322a051c0a306a20cbc7b340a39f4a0cec7ae4007800e028a1dec36b067a39521d2cd2d065e34f219cc40d07ed0b3e84683a284e70e84139873485633fbc8df42738e960e9211fce61069639b2116ce6b064e397a091cf01005700ac0e840558c4e048a015c25d06ce0154460818f13360bbc98a89bb045a1ef43df86e50d7a4c8ca0592d1017a044c49b82b1005508b6a0689e083671944678814103661a1205cc0b90c56323c0a38de4840f081c11f823b1be1081e6a4823d1a9502be167848709163cb2011c2730672081c05783cb06c2008c11643bb9906) (ReplayFast.packedGroup 6 0xf7c00982330809004e1b482690286053c3048d371c1e37247a680370802191404480128367099430492371dd906c60d981b129663c32130c23921ea3e3a119c23d1e41045e001802b0ab6166408b81ef036b0fb47a94117805602340018599022d06ce01e9337094648c410d8f90832f3c3419e8caa822f1574002855b0ab215047a98ef1295600f40da86e70c0215647ce85571f2a157400281970a823aec7cc85790b521aac30e8f9f215e209a065c6091e0a3b2c7b988331b3501763048fb1065e3dca015c1b301c640fc08b81b301c620bc03e80e1019616640f7808d0aba156c2ab85590bee114c28883090822169c0158511046604343608f0f1db60da4164805d037108ce11184010fb2120420590f70702046c67e41178366038406581ef011a15742ad8379022e17e414c8f18822f06cc046837901c620bc07080cb0b3207bc2ae855b0aae15642a084530d1208cc1308299022e3a6468c8d610afe100410e80372985045e141821b036200ac08b86e708020c843008d1d22ba33ea14cced71d4620cc6b7426188a61a241bc80e304c2086c10e8d1084c300ac08b81790fb2102a119c87500563dd42008d1b19f220cc68b40cb8b3202342ab855904660984065832f1f5214447e442618aae02340d98233053207bc046855d0ab6155c2cc80e101c609841bc42998b4e16642ab855b011a08cc14c8f13065e3ca42888f3e8533155c0d981ef0d3e0a647818239047a43d47e242998aae156c2ae81b303de3c0c7b88ec9071648da130c511082204347ab8ebf1b12537477942338092045435385f91e7d06ce046855d0ab6155c2cc854104c2115c1fc81b3053208cc657833d1e2508ce17294a704650b9664e833d1d5508ce65e815908c506ce13085570aba166422b94a9009202342ad855905ca06cc17682331ee906ce02480191e3232a474d86a7005e25bc304821b06ce1bac78a870303650bb6024855d0ab60bb4270821b0d3a3ab2176c019011a15742ac85c90c4e13fc2fc869d27910b96130855d0b32115c1fc8541065e0b94145833d19350b962cc855d011a098400c81cb06b90a2e81e8b9084c31664046855d0ab60984250851105160b94176835d8c120cf465a8ca1192633c41b4821b172243d497e86ea85db1b0c78c815919890b9628885570ab6116214cc5570ab20a62145c2610a2216642ab855b0516116214cc0cb067a33aa145c2610a2202341bc85990ab2155c2ae855b071a0a2c19e8cb51942324c1b4828305c90a2e28884a10d860bb40ac8f1884c309842cc855b06e215641ae808d0aba155c22980df105e0a2c1c184e302b232e464d8cd707920a0c20089ab053200aa145c599051509862cc855b06e202342ae855704c20a2e1aa808d0ab61664145832f19510a2e2cc85590ab619a41ae426187060e9462c8cb91936335c1b4821b17221b9c37587850e064d3c130828b19b10e960ac8382871b0e34679437186e2322419e86c286e30d541e3435d86e20d721c6c33d1ee90e2e01e8722870732b419e8f0e86eb0d541978cc486e30d541978cc086bb3d6c19e8cda86134dbc87f868f0d3d0b1e1ae83711d76402a0d9c28b04c102362ac855b06ea06cc1c185110fb20b1c04681f71972330429385230cb6193466142c7811a156c2ab859906aa0b1c7ab8375039606ca163c59906aa0dd42ab855b0aba06cc046830907061444753802f04364bdc4b782c71eb10e0e024869d06eb02340fb855b198a155c2ad808d06ea3dc2163c6e70c020b1a1bac08d0aba156c75685990aae156c0d9808d061200bc4b786e70c0248dc926823921ea3dca184c1ed1dbe3b940f681f719460d5476d85110032182475d8ee0811b166419e81ed03ee15742ab85990a820cbc0468375192a329c01e8308811b1c9c0d9855d0aae16642a0808d070600f41c8438383ee327464d83831d76327a1c1c6090032144465043758aba07dc0338601246e44c411c90f5193e00f40fb85570a8243d41848ce8836707b40fb80030aba156c2ab8599000a0f0c118896f0dce18040d985990ab6000c0fb81ed0aba00141e18557046225bc3738601067a32dc76c924d246e0a2c7a6430992de1bbc396808d07210c0e1818f4706aa32da181c33d065e331a118c2311e950bce19e8f4c836732dc65281b3058f48dc145c23921e908ce95086a68397144431041b3867a32949088ccc811b16642ab800303ee06cc046804907f208c420085d50166072a046c233011906ce1fc808d0ab615643ec859908ad04d602485110d1102362d3808d0ab6155c2cc81350d3e0a2c0d9869f0b321824163863f01390b1e2c78ebb09510a2e0fb845884630cf466541cb867a314a0d9c3f90baa02cc417413587f2000c2cc82b905ea04cc09a84bb268e17cc22b8e08826b023415c82f5026616640f681f7000615742ad85570ab2083429385230ca614942a085fb036604d41c241b38366118c0e5814104da33a20e5c33d18f506ce2e38609053614440d98e24826b001421f81970c3a04d42e585c1266e1b9c355857d0aea3bb209ace0d1cca0504665408d83ee000c2ad85590b32006404687d90269023604681ca83ab189c163408d85b6163c145808d04622ba40ea89068463006406ac16101a9072e00c8599070607b40fb80030aba156c2ab858f0a46149c118828b0ca6)) (q (ReplayFast.packedGroup 6 0x5ac26e81a082d74a8400c816b0343096c263416b85ee05ac0c4d2a10092175433e87ad0e7e006481f809904b60c2c266416b8032189c12d84fe82074a8416d80190092123422f81ff0b8e13742d28049091a163c257852f0c4e0754742815b19d5030602484ad05ee001a058c0590812025c0608557067e02cc058810281830cfc05981e3016348f40b54059812e0124058818903e60164a54937304f60ccc00440598032012402c866d0182097c0dc40c18c422d7202cc09700b2188416d8b5d05be136c0c282430989016604b818903e6000c05880190b92188476482191a8e33bc781823900b2166c2c0825101be030202cc05903660b9c35f4189812e0b6c0d0862116ba0762058c2db0092155c05881a1031234e40ec90310b6a3fb20d0c2cd003102c62ab8049016240c42ec85b51fda0682058c049016249dc00440b18f5250ea04bc0b1034a07e40638115012e0704115822903760394004806304ee1f5a0e0c04927ba4fd42da81a18ec6002204bc1150162459402486a3034a025c94580070bf23d0411e8ed6812f02c402486550bba06940d080b5012d069605881a5038202ec0ff41c18092070485085dc834b02c42ab80490206177432a81a50b3d040e0248d3904160d12058c0b103f2040c8fe84a70032096c82d84ac8247012424680190b8e172422f94a9094d040e05885f70bf207e416f81031c9d02c609180bb02464284091855d077e3a940e3804d089602c422880492052501a091c04904fe048c2fb85f90469048e00c8049042604542fb812304c6125c24685c707ad098e08a928b0426048c2fb801905be0124004809b04f613742e380071e06097411e853d070e13ea113c04927dd07fe02487ff23a507a659981fc837f35742db80ea81d3041c180400985be002429e85871e0206fc074853b0ce1076602486a3088e0cfc05980bb031207647a040098012006412f81ff0f7a1b9478082df09b6089c27240098012026c19482df03d108d602485dd0baa3cfa074c09b05be161c29e8505046a1312060ccef069e3e5204dc04905be0cdc0dc8421031e030400c83fd0135030602481b90842030416f8337031e12942dd86110919030602482df066e06e40c7804909ce030421081b904c60064074901084c7012421082df066e098c02484e701820b7c19b81b905d2208c7ff829e84c712942dd4261808a19da119c0810ced07fe00c940d0d5101360fc81ff009a48fa0afc2c50b7d051e0a3815b0f3d051e03b83bb028e057a118c1ef0ad2166a10fc34b1e4d08561cc8397221107be2d18003205506d624481b481cf0d2417480e683d3002420c82910681077e06f81cd885605b20d8c12701ca0c4c19c912d05490626059833f05120dfc91c816a82ef019c1da417585d213fa094c3751ebe0cf466f40e7831e4c6206bc3a7088903560158511011903467b4833d19cd02b60d880e7015903361758305129d02b62d280ac81830c941968506815b030406882b901660bac0bb80ad019a24cc4a2825b12d502b6056839f014a07bc27b830d0312200c1fb93fd0575033617580c101660bc40568177014a03342a29156819b04a406a40c185d6033478080c102e9033627b80cc81a306c427b80d7019b05b431680d1019a076a06bc1b1015a0e7c06b80dd01c643fc8ab826302dd035e0d880ad014a07bc15c839f05f20bac27b81df0bfe1d0406b866503d202e43048c7081af0ae40d887410686435c17c80ed01ae115432885a30cae14240e6833d196507a605681e90acd077e0d880ad05720e7c17c8f010e82077a0f4c38905c207a20f7c31906260b2c0b741e9842a32bc00881411bf1077e2ee869f089e3cfa0b9c17304610736654836b1e2106c6780817782ea0bac0604127a1d2049a0bac2b9092d045e0e6909f074103ce0798347077103ce7bd83271ead010e07985a2804f009c1f080430b0203ce001859a80874c2c013c0e303de03cc070802b03be045c01380430676363a021c04300d6038c0ba9087067635045fc8ec282eb010c03580e306763504798808b0afe053c3be8dd302ea11d487b8fb709261974014404386763bf2013c02b03be01ac07180e11aee34a476f8f610e621bd482c924b1d56010c8438f131ee2144422b814f1b8203d401341178056038c07081e7022e0cec6bb8d291d56152410c81e907f24b747b84117822e14447dd40f382ee06c40ef821f0676386c0708d8f01c635040f38ec301e6050c6e988051e61087e07080e31aee34a470281e71d5603cc6e0880502863c4a0efce57067639e20d8c58900da021422a93af03be011c0d8417781c603840bb81ef810a115481f81b082ef05dc19d8e791a82363c52a8efd011647ba0bbcd771a52395c7028edf011615fc0bb877c836700bc03d41b1888e087c0be4197867a3d8208bc0490d3a3eea046c08d06760c9c7c2408d9ec20d2c7a5402b80560d4421b402b9eae0cec7d040139ee60cf46784003811a000c2ae855b0aae15642cc802b000a045c00981ef070a08c40cb82831d760224304811f29060a847ec869e81130bcc6664013811a000c015855700263c7c2ac8f910aba00142ad8f4b007a48c437386011dd6019c91b913104c1004e2a085590aae156c001808d00561574002821b03621bac38186cd0dce18040fc8081204606cc11c844101ba) (q (ReplayFast.packedGroup 6 0x89c0b581a100aa08ac101809d02f206e2101c227018906e60dc811b120102760b58e6b045a11c41a7834b1d22324c74081ef042e0c4a02ac16b04c60154735822d069e0d2c6498e81086246fa02ac18f02d608ac1318f010b4a40d4062843100aa02744928203118502761b3809c80ab0bbc0c78367069a0c0c02a88e6837305ac1318f010b4a40d406284310372063c492836511d106e648089cb03720c5c56a409d82f20272189c8310001096686b8473025505ce1fb872881130964044860902e50c2626b848f01fa04820c5cdc7029e3c72090c2710ace151a020d371269201041b1812103150b9e173832706963d92181c91d031e06e2176c34b1c0500fe00283f1025603ac04a803f0c0a050c78e42e7875a3e2215bcf8b06763d42085c33b1db102567a48ee929ba3602003c007039602540d6805f0e52042a04ac2e1012a41ea085cf0121ae1772003c007030a3c042ee4007800e0b9c085828f076e038c25f410b85ce0124003c2371bb241dc2b0861b0f820adc0db800f00160c0c176800705ce1aec16093e902150c0e0c2836f0fd21772179ccdd06d63e92176c1df04be11e215bcdd90f8204da085c1cb024611e48c940078606072c179800702160c0c2d181cb1bb2040c18482eb220e033417682b685e7168c02440078606168c0e582f3000e0c4c63442f385e6056c0a68dcd0627376402442f3991639b40aa82f31bb236aa185c537036d0c260e5830305e1042e18185a3039616f4085430381c60be678084be85ef053c6e242f39cda0e7472a42f186d6107a117c2b71cf639c41178c8e85db179c63842b7856e37546e8822f18d90ba6130907685cf040c02142cd83760492147c2cd051d0b96181834706060b941938cb88447088c0c782c285470cf466c4115822a0a8a172c34f06050aae1c7860d1ed5090677e8d8f04823ed2154ced505520aac70c42cd859a0d1c1978f4885bf0cbc6da42cd86a20a3a165c1bb03de1252164c64f14a10aee23783d30c2618241aa8ce285230a441a3832f1e190a8e72983271cc10a86150834b06a23df2150cfa3068e3e1a14fc369254a348214cc2f11266096c4a242919e360c9c787428f851e3d1c1a58f54851f0c9c19d8f78800f10d4003410f821e001a144c4df000d035606a800685070e4c003409d813a001a07cc0f9000d07ee0fd800685030ec4003427f8fda001a138c271000d09ee3c6800684f30a04003407380e6001a134c51b000d08361068006833f067c0034265863e001a131d1b9000d097e265800684a7460c0034243893e001a11ac539000d02de05b8006845730e4003403b8076001a114d26f000d089e9548006841716fc00341ff8f2a001a0fad0fd000d07b68f9800683bf443c00341dd9fae001a0ecd157000d075e759800683ab43fc00341c18c46001a0ddc4f5000d06b62868006834b142c00341a18972001a0c9c4b7000d062627b8006830b1a6c003417d88aa001a0bac453000d05ae28c800682bf145400341258a26001a091c50f000d04561a3832f1ca1042e003845308aa01242458dd90c36003c0db813701ca14dc0af93da8207174493987fe818b031400340fb8e820c040eb40c985d617fa05fc0bf04a103062c083f2817f155c98340b3800e114c07783e307b60c7a058ccf7000d02ae1a5836b19a10266003845303a23c044e8809901c2038c81c817109b217741868311004e094a04ccf0113a22b8c175890709e202641ac800721ae04041a18f0108a611542d2811f0656043418d80ab0c4a11d4058868d0216143c06282a3255502c631785d1019102ae00383431e02114c22a868b104a144492b80488133001c78089d115c6114c0e883ef08662bc40ef80e5013202fc122409b9cf234142008e54812f001c25c805e812337fc19d8e0a80b312cc003404987d6049200cc03d226d00261dd81472961001e7808049000e19ac04840078032001c004849728b63fbc04880ab250a076a00cc009003201242ea92a109da06e2003c0490bba0024003801905be06e429e85050d46061426e80591f75024620480910032096c0608114812317ac02484e10012131495084c709ba169427f8627031100261b3801905be002422386ad04be074c26d818f0c2205d404b40598c1a3efa003c00701220022003c059000e07b408a4091800e01640e9809b1042001e024869d00b216148e9924101621c9402c858501624904021906923a602cc00c86a5000e0244198925103b9001e02482fd008e001a059c01927923fcc0d682351e7e114430a8f24816301642c2817d0b3a0dfc223409b80b2490400c80b30d59016602c80fb013602c42d1811504f20f8c1bd923d090102ee0ae8dde813702c407d855d0012026c84e80ba81f702cc04d40bba7e605f2059c049067e02cc05d828e816301640fa808503ee026c0f7810301f60d1204dc059013602c40fb810380921a741bc800881630b7c04d8059016204cc24185a3044e082400c80490d4a1a740918f030afe019c91b909f074502c602c85a307c6089c04d82df0092188405885d51c464edc24d85f281634a84223409b80921a7404d80b100b2000c0fb80850b3607bc0c940b19f56111a04dcfab0811025e04d818505be131414f84da80b30064024809700b202c40608335020607cc1fa816b04b619b20b5d2a10032) (ReplayFast.packedGroup 6 0x5f40689023035205b2068c17d01a2168c071804881a305f475d804b01ca05d40be8135049607f411b80d10ac6035209ac04b01ca05d40be90f501aa034411b839929a2002c09d819a81a300540be8049019a072c068411f887a18240d8405d80ba3dc41978fac8193032409a804b207d0346068819719c1037e025817505f103560ba916324e644d2066c17d019a035401380e3073503563098014819b0054309801502fa030c0e582ab07a5030e3068fc4813b3eec04dc6130c123ef204cc3d301aa1824309832f1ec5005604e801502fa3aec00a80c302fa012c0ba81d1013203340e580df004e026c14f8186813700540be804b02ea074406180cd0396037c064802701c2047c04d833b1a02353c0b28e371d3a079c11c82751c4d0596398823b0dee1c0c988411f802a030c0be8175019a072c06f802703ba091493992a681bf3aec0f040cd802a037c17580cd01cf05f475d40df8bfe0052061c01502ea02b608190568133077404e8015013217fa04ec01500f305d40be8079204606a203cc04b02d900560ba817d01be08dc03c809d002a039c06182eb023e04ec056411f8096011408f40c3813a05d40be823703ba012c780816d05f240e40b8847303b6091418680c308de03840b289d1031e23220b2c46f09c610441a8880504823ed40fa8d8e81cf037c02580e7009e05b209dc18903fa08049a6905281cf012c04e80df00f200540ba817d046e0e6483b852503c61f1c07388c903120bac4d1813b0f2e159c2308520827704ec404411f82da042414440e782ea05f406f8237009641dc0f187c713de07744e8809d002a05c43d1853f061a0c8c08f80c301ce268a00ac04b002a11b40b6401582ca05f40ba800b002a0e641cb856520ee012c23e817b0a42048c1018fbb06a23eb20bdd077046e017c0bd8123042905ee73b8e811a1a38cc96f8e8882cb05f40ba800b002a0e641cb813d834a119429040df813a05f406f81cb02f6027406f81cb03ba012c0ba817d027a3c0417c903904463eec19d8f70827b05f404e80df0396078407081a5009618b206fc09d00960124070813d019b05d402582f902c901e60be8175019a069406f81cb020614b404e80590302038403c83f7003a09c40ec804b02fa07740ba81d1030e3c0481c80c5044605841128e2280f301e4066418781360cec72f4079834a012c03c846902d906060be80e383960782066c0cd0b1605f40ba81030a460274071816503520e641058045061505960be81dd00960ebc09a802a81c7033404e858b0a46038a09ec1d502e1038e0be81750416038c02481a9073206dca7c813681c706240ba817d01c2061c0208271001e0e6423d40cd82fa033407180e10279038e0ba852d009603943cb809d0a4605f42c6804903520e640da81b7026e0b1437840cd813a012c07181cd019904d681c8244819b03840ba81030a46012c0be80cd07363c0481c82c8819b03840ba817d073208dc0cd81fd0199038e0be810d013a16341288a4502fa038c0bc8a4881c718dc52281dd144e148c0ba817d0c961e0c17784ef25561894134409d82ea06e4081858503ba012c0be809d01c204d4128817f2322038c09ec10d291904d60dc8585013a0384128817502060774025817d042e072c0bf860301c7078c51389a305de065204ec175037214b402580e50f2e05f40ee809d034a037c0e581030b0a0744290813508b6004c22c813d053e038c94882eb03c6110c2fa82c8827b012c0ba8181033a0b0a09ac1750206119c09a40e382fa05d40ee81a501be072c081845b08b20ddc12240df8a5a148c1cc8465001a017c7b7409d837205d4291817d013a09ec09481a9073206dc0af81890a6d02760ee804b0cdd025e29b813c80eb03840b2404b82fa01d40d2804b01c6048c094407580ea025c0e583390a5a038c025817d0372078204bc3390a5a038c025817d0086012203ac09d012e01e4269804b01c6037c0be80430b0216141288075044e072c24783e908b2180c00986090569089e06f817d008616142c0804b01c610f40d885a90c12089c0d8825104560d546b9948d03e908ae62b8ca3085e1272113c251065e0cf4a468c5903eb10bc52241b188fe0cbc1514075813a05f4021858501be038c03a852d036104ee75781f4813b012c071817d077a089c0e5809700f2134c02580e302fa0274247822b08b1027611381cb012e01e409d84670d120fa4116824508d20272131c603060909160ba81ba845b038c11381cb012e012c0be84588277089c0e5809700f2038c1158469027508ae0be80e30096037c0ec817501a2077478092b30445034630980d0844f012c071804883c3034419d836b198906e60be8042812f3c040be8175000e057c81a85dc809705f40f085250672012c0d28465012e135a03cc17d0a41012e0be807906d605f40f085650c3605d492480e30096122c03c82f10a4a0ce43098203046e06e466d8b411936442463382850489080e0ee81750312048c34481bb9e02088a0dcc17d06a101e6071817d009605d4924848b03c2149419c823701be01e46458cd516860e040a88c69221206ec062407986aa01e46c38ebd12de1b9c3c2934f20463e8a0dac1bb063905be2f182ba813b08ac0b6816f01be075202ac16b034201541bc85a50f0246cc822847306b60bf403e81b480ab)))) (q (q (ReplayFast.packedGroup 6 0x1941398eb91c95032e086800b028e025c03f81c1019610340a28d9f019a042409382a506860be40dd8df8819b002c0eb820d0bfe035c25585c48197043425a84ab0189025ea5783ba809b160402181a1001649cc8b7804d0b0201c402183e7104a0d0c86f407183fe07dc8349483060101362c08043001600ec2c0804324e645bc026948320d20214a4381f9001603bc076808f00e204b2026c581008649cc00581a10382032c0e2855d24820efc0e3804d012d032e2c0800b0196170c2ff86f303f1032e2c08043010a475a064c4851e51030e0ae841506d20b0a057c1a10c3502ae0058168813f024409c812e8137026c07a8120813b01b40a183f0813318d455f81191251024604883270131026e097814f07e102661768090810f381c1fd8e1080f3040c2ce406d80f2100a00bc0170016095c00b800b0342017c2d1809b0096002c06e854b0255005e04e81a1001601540038059013e168c046812b002e465404c808705ae0374036819f012202ac7a48d811dd220cc2d28f010a860012055c3b302360ea204fc1a10016098404c805f00961194051409d8342002c02f804b013a027c232826101470e64292856f09ad027e0d0800b00aa027c2d18007011a07fc780844e813f06842d185a506021d0403c409d8342002c04dc0ef232a026600583528097002c0254079864e01e2045c2611fde46f203cc34b1e2101d606291b321ae3c047f78161058500be017896f0dd206ca035c06b1b6e05646d3406b829a054c721405da1ae11d4412404580b609ca012c025008a01741a582b680bb0114051802503960cec7bb4045808a003202bc61305b901160008025001611cc02e805900ae04e40a7834b08e201147918f9b1c220b5c0f8800502420a1401c934101e2041202ec34b1b95015e012810d05e602ac0e5836b19e900960868fa5004a339419e8f670002053402b4025986604347d2802500163e2c1938f670f82103c025c1ad00a900960128f8b064e3d9c0868fa50096015e2398dd68097012c70e81390001012e0868fa5004a3e2c1938f6700524684035861508e6375c00080290202053c79a81eb210e3bfc7628039006608ec3238d90804b04347d281cb1f81004e1e0834f0789003e0058054801b00340098045004a0e6400a80c50016070412f8b3b26e2003c025834b057a0f2a025c2bd05c5009600a80250702043a012c0b50016003c0098015001a01140758069010e00940f5804b047e08d40a18057041a0814704834b1c25015e00590e103bd009600580eb046a00540078057004a08342ff820505421714171834b0795009602b800d0026011400580eb00d2021c114800f002a08d47808fef0b4a516c9b8802504420bea02bc013002a08d40068045001603ac03480870ca2015c10682f5040a45ca02bc00b0cde05aa025c21f1e35003e75d800e80570054062400f801a004c8df8235002a00ac9b8919101ae0314009800d008a003c0f791bf046a0054015937123220b54005838107960df4025860f047a0aa41638a188097004c0068045001e0b540058191070202bc1e5837d06d2183c1548a9c8057004c158800c802b002c0eb4013801603bc006826102ce02d48de400d80160b94005816b0056003400980dd04ca001c29481d101e6185475d818c8027002c0158013002900ae006800b05ca04540ae91910521004e005828f008600ac0868013039202f42c08251291a0abc522860f064e3d62015c02b021a004c0e480bd00163d1c11d800d009614b42c0858304a23df47c0842f148a06347c18f7b02fe46440028f1b0cba53747bf82130d0e4fe2025c043001901260a78e60805702f40134013817a004c015834700160cbc76c402b8016009c147800b2385009e00580ec8027002c147802700263b6a013c32700160a3c0098ee6802b35cc1938d7e801f01b48e2400d851e002e005801502ea05f400691bf008a4b9c1cc800f2046015a007c00b02ea00348df92e702fa00540e5800f021a0f4a007c079001b0054025817502fa00340e58007001e00ac04c80c901f1003e0be80271d76003a013c17d00271614021400f82fa002c006800f060e072c0ba800701c2012c1288013004d00de0c885c4804f05fc0f18411133a05e44cf400f8396003a009c00d00160c1c0e5812301c205f4a46880902ba05440a282df040e0104007c45d0595003600580e1002a05f4006800f01be015c02e80430b0a098c0be801500ae002c10b805f0b4601d403e8081008614b40d281ed01c205d40098131072a0c22009c0430b0a148c118844c801f00340058175015a009a006c00b01c2003c073800c801f16f402580cd1a86364c7b4808b043a100401b854d169e027a006c00b01c200540be809b008605fc2c280ca801700540ba817d01a2002c00781cb001a1824009400d82fa05d400a80d10016003c00680430206072c22c400f8252001c08f400d801601240c0800b81a200540be800b0ab6158415d81cb00ad002e068804b01ca00540ba817d03520e64006800b0f2e41ec296800f0396010c02bc09d0136030a007c4d11fea0aea005c17502fa06a41cc800b027a003c0da80d5036e40ac06880150262062415c83050a42057c235800700ae179c12e825b0c52273206ac175036e034400a817d026206240af800702de08ba068c04b02ea) (ReplayFast.packedGroup 6 0xa9c11c8dc9092202c499c8dca807b002c009802500aa00f46558f1b1c86012c878403d8016004c012803d198e398402582f6807b002c009802502ae0574643804b1b4d007e009800b003e00f402480559bea02ec7044049807a004c005825f04fe007c06283dd090e050c78d403d803e004c0058049009600f478d90f11c85012e00581c1000601fc00582cd21ed0126012801f0026012a01ec00b007a01246e2403d8016055c0ae8da68057002c034401f8006090c02a85ff0026007c005800302ce02140158f0104be02c401e805700b22634638862880b3000c0058013003e099c02a85ff07ca3c0420b90f3207d015e14c84bc80ab004c00f800b0056097c05880030016004c0b3807f010a004c00580e9008e04cc1e580c4807b002c844402b8016004c00f8167005600f40058013003e059c0018085001601540eb81c10ca2011c1628057085e10b41af849918e1015e70781451ccd01560eb8eb8807b002c009801f02ce17f431b8f791dce019c0158367007a07ec092403d8c1a51ca015c00300fe0214074401f8026000c02b800f010a007c01e802b230a160c2ab805c807b000c042800b23ae3df42178d7f01ba40fa015c00300ae0f6c0058013003e3d1c01580670afe017c007808501a20bfc13e82a70d3e475c9398f7d041208f400280550aaa00f48fb401f8006015c04180850016007c002855d1e02070a00fc02b0006015c042801f00b20b149db4059895600ac03380030afe0e8c39c86fb00ae0214009800b00b244c4153825f23ae02c42848f96803f019c001857f09560e8c39c86fb07b6002c03583cd003e37fa035c4ab00ce000c2bf83a30e66410c1ed800b00d600647a8406b80ce000c03582a700b101ae0018085276d00ae02f800300ae0214009800b1dce01ac0158483090a3bbc16293b880d7002c6f681451c7101a612f80b080bf000c02b800f010a01fc07f858525aa474c023805d80e21a7a02bc013004a002c663805718ee051464340598afe0b3a02bc01300ae002c012801300363294033857f00060a9c16280df059d012e0058cc7195605746434043800601fc08340258026009400580431c12056c6ef40438016010c03b8167019a012c02bc0030016070401d81328097002c00d82a7058a012ca4881f328fa5052025c00b00663b9c97f8eee8067016c019800280870094005804b02b2010c6ef404b801600946fa804380ee002c07680ef002201aa019d16723490096005814102923984009c1a1000500360578166800f002c0ef40038026003400380430006040c02e4017a0720d0c05282868027003400380430006040c75d80d5002e002c01281f70112003c34f81ef03ee004c17a805904dd0096019903f00660de4006805f0006001c021852d00960092019c69f001d0096052817304d5000e06a80070006010c296800b002e02d421290e11a71001e006800b002e01640034017801a005c0368033001a01a42398057001609840398399057a0092036c06900ae002c13082e90732408c20b403380d208dc02b803304020034239800b04c20964039800f0d3e0bd41374033801a01a42398057050200ca034c00d08e63fba025c04b0019015e00684730016022a02ac6f50e6606641d18ee7090a3bba020c0cd02ce07cc91e9415052e11f201fc069025500e630986151cc500ce0058033002e08cc025805f08e611947f780a302d900ce005800780aa017c14781ad002e04ac0408057000e023404a806d03d607c403e8041024204bc0d589fd00ea001410d803f00723d2476c861300ce0ab40198f4d047616dc6b84075851e0154095807d035a010402b8007011a185403a407d80aa015c003808d051e017c0d680170256027c0488615035e07441ff807d01ba0d2c693407d80fa03ac394809303b502461478055013e02440958017012a01b40f881eb00ae001c046805f035a001410d803f1e923b643948065171606fc7a64095851e005c095808101c20fc201fc28f002e01541f88057000e023409581ad00be026c06e81af0676069c10d8095007e07ac04880410315026e046828f025603ac2a6808106760c9c26a81d105161fe400285b703e21ca4184864880af0a3c00b812b00fa015402f81ad07f2026c0f8809d00ae0c9c2aa828b007a0e44046872f01521ad412480e480af04ac1478017013607c404e81eb00fa0fe402a805f035a02841a5810b01ce1bd482c924b1a4603740548d7100ae0232073c0a102560a3c00b809b03d60d2c0858067246e44c411c85ff1e990286095828f002e026c0f8809d03d601f402a805f035a3b7403380e70072028437a9237226208e42ff8f6281430fe4365905912de02340548d2704320282073c12b051e005c04d81eb1dba3d240f8809d07f2015402f81ad025e09e4020872905ce02442a980e70dea41649118d2701ba104c6ba808d0c2a0b72073c12b051e005c04d81eb1dba469400f82a70ca2009204ec005064e0d2c754409b851e005c095808100da027404d40a98152104c89640e59a660cec69140e384964c6a070c1430137026c04840df99a2121466340d98342101a04fc09f07e1031e063941501b247e206ac017001903460fb8300819b0f9c17240cb8c7e171204bc10d028e025c00581d70196390c6ee8085019a01941398e4b204642743c440cd9c86)) (q (ReplayFast.packedGroup 6 0x41a007c00b000e03bc0768011000a0d84160801e800b0834005800701da034c00780410009003e083878a800b001c01e80030012064c099800501720114639860f0131002600d8008800f001c00a903f01ba003c02381e4801f002c001800707c60494267803d007600548d9937100fe40fc1528335020e0f6c1298f01010a003c0c293ef083a001496a801722e6035c328801d0c0e032c014401781ee0db417e8211019e0b6200ac003000e020c03f8085001e1a7c00b85c2801b06840ef4007800e000c03f8780800f010c0008003010a00f400580fb097900060058021004600540008e63022200bc73d40018006001c00a8023001a00042ab80bf01ba02cc03c4007802a008c003800b190e323c307802e802b008c0068239002a001c01e8003001602146438c8f084e09cc00c8065190236c46374023800600043d4905701b2040a010c0010b1e008c01080030bc602140028617002a00f44c68631116d008e005802d01dd008600180850042001430b802e8043002c0018027004a0f6412f8083001a018c06e8085000a185c11c8015000200f468482751c5e060c93e80c700460084099829501ad009e0018085000a185c4c4842700550096001800b0b1e00c2006c0010006003401280850aae461403f92d5004e005401e803326e204cc098827723560b42019c0010006003401280850aae46141f185ff004e005401b80d6804b0094002403183420f92012c025001600342ff811100060214017c42713110096005800d0bfe04447338e7b004a39641878d0901ba00ae2f78d56804b000c0068085004e17fc72583d90dad003600380010006002c07680ef190e00940298273191e4594006803e804f17fc00a82db000e00f400580271cce00ac45b88b311520d5c30b803480570054015811b018900ae01e8007002a0b6c9ce802784aa0d7c0b185c4804b00f400580ed06e603ba003c003001600ec02d8049005e002c03b80ed0002009c069916501de00e40578025006200ac0038de51c7a00cc08e80c480930014139800280730004017800b00ee03b401380d322ca001c02d8005000609cc14d4027805e002c03b80ed000200ac00380ef011e00f406d8039004e10ac0db4027801603b401e80ef011e036c025800b01de02bc2ab82e10b62009c026804880970d842ab93f3049e083c05a85da8073001c00181a1007101262eb80b70bb1010608382fa8073002c03b80ed007a03bc04780db00060f9c106829d05f6051a017c00b00ee059c005807701de00bc000402b801601dc0778001005600b6016802f815e04aa016c00b02cd00ae00380010b0a00ac9988146805700042ab800b00ee03bc076808f007a038c00380af22b6001401282d30171001e03b8001000606840034027801603bc05780c10255007e87d824e800f002c001803b0016097c0b580ed01de023c01e933b002204cc023847d0d0e1a7a000c0130002001c644805b0016001c009801f0002322473782b31ca603bc076808f007a000c0178e2b03ae009c008806f267604cc0988da904720a9c1b0802d018e074c03d90c31c75009e003801300023224005825f0082051a003c0010026000c0058007036e009c0a481471bc6059c91e805b005e376a013c0010026001c63780611906007c6468615001603bc0db80ed011e097c01e800302ce09fc91e8065090e31fc139821b05363ae407185ff013227d41109372800f00040098006803f002c00080ef01da004c7308c87029205546ef80111b4d000600280010852005401e801f12464e7c590401f80060214005801f004d000601580131aaa18540018085002a354401c84271aae3ae40008d530cb646746ac403989562c82015c013001602f400180850056009c005825f007a22dc931939f0c6e02c44c6402b8026002c06e8229000602141ed81cf000a074400fd1d7003d009e01c81bc804b001400180451cb1008618a836128d5007e30786151d05007632881d1013209bc04380288037002c07682bf01dd001e055800b01da002c066801f026e002c06681670ab600f4015806f026203f4013801f000611f400e80250036165c17a80db000e0134010820f0ec5006e00581670036009c01e80250006012413387c50a5d01261808633000d00ae0158027804e0054037800b02ce00f409890f701fa16ac23e403d8486000a012c13327b603f4058401f8016013c16681a2803315fc0338116800b007c00980030016097c01e811304fe00640b38085000a121c4c240058006002c009801902ce02141f2803d00ca007c7308f79028604e42b88f1b1b8a0e840288737000a1de42a483ab051a18347be40198016004c12f803d022609fc00f8025000600646638e6102863c6c06283cb023a17f4773857f02ed006601e80650226007c00980250006002c0a58145090e025c09f8c871b4e029c1ed923d0e6639440029043003100f601e80490016004c7048003004a31dc042825f04fe007c25589848093007c00980250006002c00d8049198e3b9c042857f002a012c7c081770c862612024c04902a2000c012800b190e02140258001090a005400f8984809700548aa4049804a002c02480ed01de004463240498026002c0018083009203d416681208093000c00f800b0026006c6d980670afe0e8439c86fb010a097c0bb92372262) (q (ReplayFast.packedGroup 3 0x322004c00b000640e481f800c800f000c05a8282800b002c00380ed007a0014077808f2676000c004800f00060d9c005800701da03bc047803d000a036c029933b263600ec13685c50956068412394731bdd003e005800701da03bc047803d000a4cec0008003084600260d0829a800b000c0d0800b000e03b40698005020e0022002c00f000a002c00380ed00360932004c00f000a083400387630e820022007c005041a002c00380ef0006004c008830103a650ec3b1820f001e07a42ab85db08360f9a007c00f000a083400883010ec60c44009800b000e000c0db83e7001611dc34781de8023002c00380ed01a6) (ReplayFast.packedGroup 2 0x14001800b000e0004083807f01da034c2ff4007800e02b40024001800a17fc10680030342001c002800b0002059c02681de8003000c03f80850016068412f816b00120294003803b018a3c04000803d03b6049c86b847d220606ec14980290186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34740 : (runProg 6 (evenMask 217) (s34740,get4 s34740 0) p34740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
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
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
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
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h20 h24 h35 h60 h63 h64 h72 h78 h80 h88 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s34740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4321,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u88 88),Z5511,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1943,Z6540,Z1943,Z1943⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7355,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u72 Z179 72),Z4556,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1321,Z5623,Z1321,Z1321⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6780 u80 80),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7478 u64 64) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z459,(R Z5260 u103 103),Z459,Z459⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5766 u103 103),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R Z2456 u64 64),(R Z6936 u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3546,Z7625,Z3546,Z3546⟩⟩,⟨⟨Z750,(R (R Z5386 u20 20) u120 120),Z750,Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6172,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),Z7146,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3813,Z7801,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4364,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1120,(R Z5534 u103 103),Z1120,Z1120⟩,⟨(R Z1974 u110 110),Z6636,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u113 Z2928 113),Z7390,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4696 u120 120),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1355,Z5663,Z1355,Z1355⟩,⟨Z2242,(R Z6805 u64 64),Z2242,Z2242⟩,⟨(R (R Z3313 u124 124) u127 127),Z7520,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z550,(R Z5287 u103 103),Z550,Z550⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5824 u103 103) u120 120),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R Z6991 u64 64),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3618,Z7708,Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5426,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z6256,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R Z2678 u124 124),Z7181,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3866,Z7818,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4422,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,(R Z5560 u103 103),Z1167,Z1167⟩,⟨Z2041,Z6692,Z2041,Z2041⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7434 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z315,Z5213,Z315,Z315⟩,⟨Z1394,Z5696,Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z6845,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,(R Z7551 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z570 12),(R Z5325 u20 20),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u93 Z1535 93),Z6004,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,Z7022,Z2522,Z2522⟩,⟨Z3680,(R Z7729 u64 64),Z3680,Z3680⟩⟩,⟨⟨Z931,Z5449,Z931,Z931⟩,⟨Z1830,(R Z6344 u80 80),Z1830,Z1830⟩,⟨Z2737,Z7252,Z2737,Z2737⟩,⟨(R Z4190 u20 20),(R Z7842 u64 64),(R Z4190 u20 20),(R Z4190 u20 20)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z4494,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z5598,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6753,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3061 60),(R Z7461 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u72 Z386 72),Z5235,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u60 Z1417 60),(R Z5727 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2383 45),Z6869,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3463,Z7593,Z3463,Z3463⟩⟩,⟨⟨(R u12 Z588 12),(R Z5361 u20 20),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u93 Z1590 93),Z6084,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),(R Z7094 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3760,Z7754,Z3760,Z3760⟩⟩,⟨⟨Z986,(R Z5473 u103 103),Z986,Z986⟩,⟨Z1863,Z6428,Z1863,Z1863⟩,⟨(R Z2786 u120 120),(R Z7300 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z4254 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4330,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u93 Z1076 93),(R Z5517 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,Z6556,Z1948,Z1948⟩,⟨(R u24 Z2844 24),Z7370,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z194,(R Z4576 u120 120),Z194,Z194⟩,⟨Z1330,(R Z5639 u120 120),Z1330,Z1330⟩,⟨(R u35 Z2203 35),(R Z6786 u80 80),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R Z3205 u110 110),(R (R Z7482 u64 64) u80 80),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z5266,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u29 Z1477 29),(R Z5779 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2461 u64 64),(R Z6942 u80 80),(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨Z3564,(R Z7631 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R Z5393 u20 20) u103 103) u120 120),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R Z1733 u33 33) u42 42),Z6196,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u113 Z2614 113),Z7153,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3823,Z7805,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,Z4377,Z35,Z35⟩,⟨Z1139,Z5540,Z1139,Z1139⟩,⟨(R u35 Z1984 35),Z6648,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R u60 Z2961 60),(R Z7403 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u72 Z277 72),(R Z5194 u20 20),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1368,(R Z5668 u120 120),Z1368,Z1368⟩,⟨(R u60 Z2250 60),Z6829,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3317,Z7525,Z3317,Z3317⟩⟩,⟨⟨Z556,(R Z5299 u120 120),Z556,Z556⟩,⟨(R u29 Z1504 29),(R Z5853 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),Z6996,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3633,Z7713,Z3633,Z3633⟩⟩,⟨⟨Z900,Z5433,Z900,Z900⟩,⟨Z1818,Z6280,Z1818,Z1818⟩,⟨(R u49 Z2682 49),(R Z7195 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3875,Z7824,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4438 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1192,(R Z5573 u120 120),Z1192,Z1192⟩,⟨Z2051,(R Z6700 u64 64),Z2051,Z2051⟩,⟨(R u63 Z3018 63),(R Z7439 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z323 u8 8),(R Z5218 u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1401,Z5708,Z1401,Z1401⟩,⟨(R (R u45 Z2312 45) u61 61),Z6857,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3372,(R Z7560 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z5332 u20 20) u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1555 29),Z6020,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),Z7055,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3690,Z7742,Z3690,Z3690⟩⟩,⟨⟨Z936,Z5455,Z936,Z936⟩,⟨Z1834,Z6369,Z1834,Z1834⟩,⟨Z2749,Z7268,Z2749,Z2749⟩,⟨Z4202,(R Z7847 u64 64),Z4202,Z4202⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4506,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),Z5603,(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨(R u106 Z2166 106),Z6758,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z3068 60),(R Z7466 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5239 u103 103),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u12 Z1425 12),(R Z5739 u120 120),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2393 45),Z6874,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3489,Z7606,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z714 78),(R Z5368 u20 20),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u24 Z1623 24),(R Z6100 u64 64),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2558 113),(R Z7106 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3765,(R Z7758 u64 64),Z3765,Z3765⟩⟩,⟨⟨Z1019,Z5479,Z1019,Z1019⟩,⟨(R Z1867 u99 99),Z6444,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2797,(R (R Z7306 u64 64) u80 80),Z2797,Z2797⟩,(R Z4272 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4338 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,Z5523,Z1091,Z1091⟩,⟨Z1957,Z6604,Z1957,Z1957⟩,⟨Z2852,Z7375,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z226 65),Z4602,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1344,(R Z5648 u120 120),Z1344,Z1344⟩,⟨Z2222,(R Z6791 u80 80),Z2222,Z2222⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7487 u64 64) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z5273 u120 120),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u93 Z1486 93),(R Z5791 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2478,Z6949,Z2478,Z2478⟩,⟨Z3575,Z7691,Z3575,Z3575⟩⟩,⟨⟨(R u12 Z784 12),(R (R Z5408 u20 20) u120 120),(R u12 Z784 12),(R u12 Z784 12)⟩,⟨(R (R Z1737 u33 33) u42 42),Z6216,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R u60 Z2633 60),Z7161,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3828,Z7809,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4390 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1144 u88 88),Z5546,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2001,Z6664,Z2001,Z2001⟩,⟨Z2990,(R Z7409 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z286 72),(R Z5199 u20 20),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1381,Z5675,Z1381,Z1381⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6835,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3325,Z7540,Z3325,Z3325⟩⟩,⟨⟨(R Z560 u76 76),(R Z5313 u20 20),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1527 93),Z5960,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),Z7009,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3642,Z7718,Z3642,Z3642⟩⟩,⟨⟨(R Z905 u20 20),Z5438,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u35 Z1822 35),(R Z6296 u80 80),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u113 Z2708 113),Z7207,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3879,(R Z7829 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4452,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1197 u88 88),(R Z5582 u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u72 Z2069 72),Z6721,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7445 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u72 Z331 72),Z5224,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1408,(R Z5713 u120 120),Z1408,Z1408⟩,⟨(R u109 Z2322 109),Z6861,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,Z7578,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z578 12),(R Z5340 u20 20),(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R u29 Z1565 29),(R Z6044 u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),(R Z7075 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3716,Z7746,Z3716,Z3716⟩⟩,⟨⟨Z962,(R Z5460 u120 120),Z962,Z962⟩,⟨Z1855,Z6384,Z1855,Z1855⟩,⟨Z2757,Z7274,Z2757,Z2757⟩,⟨Z4216,(R Z7852 u64 64),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4520,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1261 29),(R Z5609 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2176 106),Z6766,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7470 u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z406,Z5248,Z406,Z406⟩,⟨Z1440,(R Z5748 u120 120),Z1440,Z1440⟩,⟨(R u45 Z2397 45),(R Z6880 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3496,(R Z7611 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R Z5374 u20 20) u103 103),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6120,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z7129,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,⟨Z3774,(R Z7762 u64 64),Z3774,Z3774⟩⟩,⟨⟨Z1029,(R Z5486 u103 103),Z1029,Z1029⟩,⟨(R u45 Z1880 45),Z6508,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u63 Z2804 63),Z7328,(R u63 Z2804 63),(R u63 Z2804 63)⟩,(R Z4280 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1107 24),(R Z5528 u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1966,Z6620,Z1966,Z1966⟩,⟨(R Z2861 u64 64),Z7381,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z247,Z4614,Z247,Z247⟩,⟨Z1349,Z5657,Z1349,Z1349⟩,⟨Z2238,Z6798,Z2238,Z2238⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7500 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u12 Z518 12),Z5280,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1492 93),Z5805,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2487 u80 80) u110 110),(R Z6958 u64 64),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,⟨Z3596,(R Z7696 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5421,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1761,(R Z6232 u64 64),Z1761,Z1761⟩,⟨Z2670,Z7168,Z2670,Z2670⟩,⟨Z3858,(R Z7814 u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4406 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,Z5553,Z1148,Z1148⟩,⟨Z2033,Z6680,Z2033,Z2033⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7415 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u78 Z290 78),Z5208,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1385,(R Z5682 u103 103),Z1385,Z1385⟩,⟨(R u106 Z2279 106),Z6841,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3333,Z7544,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z566 12),(R (R Z5319 u20 20) u103 103),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u93 Z1531 93),Z5980,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),Z7016,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3651,Z7723,Z3651,Z3651⟩⟩,⟨⟨Z920,Z5444,Z920,Z920⟩,⟨(R u35 Z1826 35),(R Z6324 u80 80),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u113 Z2720 113),Z7241,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3883,Z7835,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4482 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1203 24),(R Z5590 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2083,Z6741,Z2083,Z2083⟩,⟨(R u60 Z3054 60),(R Z7449 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z343,Z5229,Z343,Z343⟩,⟨Z1412,Z5720,Z1412,Z1412⟩,⟨(R u45 Z2331 45),Z6865,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3434,Z7589,Z3434,Z3434⟩⟩,⟨⟨(R u12 Z582 12),(R Z5353 u20 20),(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6064,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2550 113),(R Z7079 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3735,Z7750,Z3735,Z3735⟩⟩,⟨⟨Z980,Z5467,Z980,Z980⟩,⟨Z1859,Z6408,Z1859,Z1859⟩,⟨(R Z2782 u120 120),Z7285,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4232⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4536,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u93 Z1293 93),(R Z5617 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6772,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7474 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5254 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1460 u76 76),Z5759,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2421 109),Z6898,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3505,Z7616,Z3505,Z3505⟩⟩,⟨⟨Z745,(R Z5380 u20 20),Z745,Z745⟩,⟨(R (R Z1657 u80 80) u88 88),Z6148,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z7133,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3799,Z7797,Z3799,Z3799⟩⟩,⟨⟨(R Z1036 u88 88),(R Z5499 u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1924,Z6524,Z1924,Z1924⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7348,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,(R (R Z4300 u20 20) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4322,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1042,Z5512,Z1042,Z1042⟩,⟨Z1945,Z6544,Z1945,Z1945⟩,⟨(R (R Z2839 u103 103) u127 127),Z7356,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4558 u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1322,(R Z5626 u103 103),Z1322,Z1322⟩,⟨Z2189,(R Z6782 u80 80),Z2189,Z2189⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7479 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z473 12),Z5262,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1468 29),Z5774,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2458 u64 64),(R Z6938 u80 80),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3547,(R Z7626 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z768,(R Z5388 u20 20),Z768,Z768⟩,⟨Z1712,Z6180,Z1712,Z1712⟩,⟨(R u113 Z2603 113),Z7147,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3816,(R Z7802 u64 64),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4370,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,Z5536,Z1128,Z1128⟩,⟨(R Z1975 u110 110),Z6640,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2942,(R Z7391 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4704,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1356,(R Z5664 u103 103),Z1356,Z1356⟩,⟨Z2247,Z6808,Z2247,Z2247⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7521 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z551,(R (R Z5288 u103 103) u120 120),Z551,Z551⟩,⟨Z1500,(R (R Z5828 u103 103) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z6993,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3619,Z7710,Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5427 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z6264,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R (R Z2679 u120 120) u124 124),Z7183,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,⟨Z3868,Z7819,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4428,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1186,(R Z5561 u103 103),Z1186,Z1186⟩,⟨Z2042,Z6693,Z2042,Z2042⟩,⟨(R u60 Z3009 60),(R Z7436 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z318,(R Z5214 u103 103),Z318,Z318⟩,⟨Z1395,(R Z5698 u120 120),Z1395,Z1395⟩,⟨(R u45 Z2301 45),Z6846,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3357,Z7552,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z571 12),(R Z5328 u20 20),(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6008,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2523 49),(R Z7026 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3682,(R Z7731 u64 64),Z3682,Z3682⟩⟩,⟨⟨Z932,(R Z5450 u120 120),Z932,Z932⟩,⟨Z1831,(R (R Z6348 u64 64) u80 80),Z1831,Z1831⟩,⟨Z2742,(R Z7256 u64 64),Z2742,Z2742⟩,⟨Z4194,Z7844,Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4496,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z5599,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨(R u109 Z2122 109),Z6754,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3062 60),(R Z7462 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u72 Z392 72),Z5236,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u12 Z1419 12),(R (R Z5728 u103 103) u120 120),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2384 45),Z6870,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3464,Z7594,Z3464,Z3464⟩⟩,⟨⟨(R u12 Z590 12),(R Z5363 u20 20),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u93 Z1591 93),Z6088,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),Z7097,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3762,Z7755,Z3762,Z3762⟩⟩,⟨⟨Z988,Z5475,Z988,Z988⟩,⟨Z1864,Z6432,Z1864,Z1864⟩,⟨Z2787,(R Z7302 u80 80),Z2787,Z2787⟩,(R Z4258 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4332,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),Z5519,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1950,Z6560,Z1950,Z1950⟩,⟨Z2846,Z7371,Z2846,Z2846⟩⟩,⟨⟨(R u1 Z195 1),Z4584,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1333,Z5641,Z1333,Z1333⟩,⟨(R u35 Z2209 35),(R Z6787 u80 80),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R Z3207 u110 110),(R Z7484 u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u106 Z495 106),Z5268,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5781,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2466,(R Z6944 u80 80),Z2466,Z2466⟩,⟨Z3566,(R Z7632 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5403 u20 20),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R (R Z1734 u33 33) u42 42),Z6204,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨(R u113 Z2616 113),Z7154,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3824,Z7806,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4378,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z5542,Z1140,Z1140⟩,⟨Z1987,(R Z6652 u64 64),Z1987,Z1987⟩,⟨(R u106 Z2978 106),(R Z7404 u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u78 Z282 78),(R Z5195 u20 20),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1369,Z5670,Z1369,Z1369⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6831,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3318,Z7526,Z3318,Z3318⟩⟩,⟨⟨Z557,(R Z5303 u120 120),Z557,Z557⟩,⟨(R u29 Z1505 29),(R Z5858 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),Z6998,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3635,Z7714,Z3635,Z3635⟩⟩,⟨⟨Z901,Z5434,Z901,Z901⟩,⟨(R u35 Z1819 35),Z6284,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u49 Z2687 49),(R Z7196 u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3876,Z7825,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4446,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,Z5575,Z1193,Z1193⟩,⟨(R Z2053 u8 8),Z6704,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z3045,(R Z7440 u80 80),Z3045,Z3045⟩⟩,⟨⟨(R Z325 u8 8),Z5220,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1404,(R Z5709 u103 103),Z1404,Z1404⟩,⟨(R u109 Z2318 109),Z6858,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3373,(R Z7563 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z575 12),(R Z5334 u20 20),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1556 29),Z6024,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2527 49),Z7064,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3691,Z7743,Z3691,Z3691⟩⟩,⟨⟨(R Z957 u20 20),(R Z5456 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1835,Z6372,Z1835,Z1835⟩,⟨Z2750,Z7270,Z2750,Z2750⟩,⟨Z4206,(R Z7848 u64 64),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4513,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R Z5604 u120 120),Z1254,Z1254⟩,⟨(R u106 Z2170 106),Z6759,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z3072 60),(R (R Z7467 u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5242,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u60 Z1426 60),Z5741,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6875,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3491,Z7607,Z3491,Z3491⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z5369 u20 20) u120 120),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R Z1629 u64 64),Z6108,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2575,Z7118,Z2575,Z2575⟩,⟨Z3767,Z7759,Z3767,Z3767⟩⟩,⟨⟨Z1023,(R Z5482 u103 103),Z1023,Z1023⟩,⟨(R Z1868 u99 99),(R Z6448 u64 64),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u63 Z2801 63),Z7312,(R u63 Z2801 63),(R u63 Z2801 63)⟩,(R Z4274 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4340 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R Z5524 u103 103),Z1095,Z1095⟩,⟨Z1960,Z6608,Z1960,Z1960⟩,⟨(R u24 Z2853 24),Z7377,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z227 65),Z4604,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1346,Z5653,Z1346,Z1346⟩,⟨Z2225,(R (R Z6792 u64 64) u80 80),Z2225,Z2225⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7488 u64 64) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z512,Z5275,Z512,Z512⟩,⟨(R u93 Z1488 93),(R (R Z5792 u103 103) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6951,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3589,Z7692,Z3589,Z3589⟩⟩,⟨⟨Z787,(R Z5410 u20 20),Z787,Z787⟩,⟨(R u106 Z1749 106),Z6220,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u60 Z2645 60),(R Z7162 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3829,Z7810,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4392 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1145 u88 88),(R Z5547 u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2030,Z6668,Z2030,Z2030⟩,⟨(R u106 Z2991 106),(R (R Z7410 u64 64) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z5202 u20 20),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1382,(R Z5676 u120 120),Z1382,Z1382⟩,⟨(R u106 Z2269 106),Z6837,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3327,Z7541,Z3327,Z3327⟩⟩,⟨⟨(R Z561 u76 76),(R Z5316 u20 20),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1528 93),Z5968,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),Z7010,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3644,Z7719,Z3644,Z3644⟩⟩,⟨⟨(R Z906 u20 20),(R Z5439 u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u35 Z1823 35),(R Z6300 u80 80),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u113 Z2713 113),Z7219,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3880,(R Z7832 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z88,(R Z4454 u120 120),Z88,Z88⟩,⟨(R Z1198 u88 88),Z5587,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u72 Z2071 72),Z6723,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z3049 u124 124),(R Z7446 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u72 Z332 72),Z5225,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1409,Z5715,Z1409,Z1409⟩,⟨(R u109 Z2323 109),(R Z6862 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3384,Z7580,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z579 12),(R Z5341 u20 20),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6048,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2531 49),(R Z7076 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3719,(R Z7747 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z967,Z5462,Z967,Z967⟩,⟨Z1856,Z6388,Z1856,Z1856⟩,⟨Z2768,Z7278,Z2768,Z2768⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4524 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),Z5612,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2177 106),Z6768,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7471 u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z5249,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1441,(R Z5753 u103 103),Z1441,Z1441⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6882 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3498,Z7613,Z3498,Z3498⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z5376 u20 20),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R Z1654 u88 88),Z6132,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2579 49),Z7130,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3793,(R Z7765 u64 64),Z3793,Z3793⟩⟩,⟨⟨Z1030,Z5494,Z1030,Z1030⟩,⟨(R u109 Z1905 109),Z6512,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2805 63),Z7330,(R u63 Z2805 63),(R u63 Z2805 63)⟩,(R Z4293 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4354 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1108 24),Z5530,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1969,Z6624,Z1969,Z1969⟩,⟨Z2893,Z7383,Z2893,Z2893⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4616,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1350,Z5658,Z1350,Z1350⟩,⟨(R Z2239 u99 99),Z6799,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3306,Z7512,Z3306,Z3306⟩⟩,⟨⟨(R u12 Z519 12),(R Z5281 u120 120),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1493 93),(R Z5807 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),Z6968,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3613,Z7705,Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5422,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u35 Z1770 35),Z6240,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7169 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,⟨Z3859,Z7815,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4408 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1154 24),Z5554,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2035,Z6681,Z2035,Z2035⟩,⟨(R u60 Z3003 60),(R Z7416 u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u78 Z293 78),Z5209,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1388,(R (R Z5683 u103 103) u120 120),Z1388,Z1388⟩,⟨(R (R Z2293 u76 76) u124 124),Z6842,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3335,(R Z7545 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z567 12),(R Z5321 u20 20),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5988,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2518 113),Z7017,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3671,Z7724,Z3671,Z3671⟩⟩,⟨⟨Z921,Z5445,Z921,Z921⟩,⟨(R u35 Z1827 35),(R Z6328 u80 80),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u113 Z2726 113),Z7243,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3884,(R Z7836 u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z4489,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u24 Z1205 24),Z5593,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z6747 u64 64),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u60 Z3055 60),(R Z7450 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z352 u103 103),Z5230,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1413,(R Z5721 u120 120),Z1413,Z1413⟩,⟨(R u45 Z2332 45),Z6866,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3437,Z7590,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z583 12),(R Z5357 u20 20),(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R u93 Z1580 93),Z6072,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),(R Z7080 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3756,Z7751,Z3756,Z3756⟩⟩,⟨⟨Z983,Z5468,Z983,Z983⟩,⟨Z1860,Z6412,Z1860,Z1860⟩,⟨(R Z2783 u120 120),(R Z7293 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z4234⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4538 u120 120),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1304,Z5619,Z1304,Z1304⟩,⟨(R (R u106 Z2184 106) u110 110),Z6774,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3158,(R Z7475 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z446 65),Z5256,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5762 u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6900 u64 64),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3506,(R Z7617 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z746,(R (R Z5382 u20 20) u103 103),Z746,Z746⟩,⟨(R (R Z1658 u80 80) u88 88),Z6152,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z7134,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,⟨Z3800,Z7798,Z3800,Z3800⟩⟩,⟨⟨(R Z1037 u88 88),Z5501,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1936,Z6525,Z1936,Z1936⟩,⟨(R (R Z2835 u120 120) u127 127),Z7349,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,(R Z4308 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4326,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u29 Z1044 29),(R Z5513 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1946,Z6548,Z1946,Z1946⟩,⟨Z2841,Z7357,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z186 72),(R Z4560 u103 103),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1327,(R (R Z5628 u103 103) u120 120),Z1327,Z1327⟩,⟨(R u35 Z2197 35),(R Z6783 u80 80),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R Z3183 u61 61),(R Z7480 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z5263,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨(R u29 Z1473 29),(R Z5775 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2459 u64 64),(R Z6940 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3550,(R Z7629 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5391 u20 20) u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1725,Z6184,Z1725,Z1725⟩,⟨(R u113 Z2605 113),Z7148,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3818,Z7803,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4374,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1131,Z5537,Z1131,Z1131⟩,⟨(R Z1976 u110 110),Z6644,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2946,(R Z7394 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4714 u120 120),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1358,Z5666,Z1358,Z1358⟩,⟨(R u60 Z2248 60),Z6810,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7523,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z554,(R Z5290 u103 103),Z554,Z554⟩,⟨(R u29 Z1501 29),(R Z5830 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z6994,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,(R Z7711 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5429,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z6272,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7191 u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,⟨Z3873,Z7821,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4432,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1187,(R (R Z5562 u103 103) u120 120),Z1187,Z1187⟩,⟨Z2044,Z6696,Z2044,Z2044⟩,⟨(R u63 Z3012 63),(R Z7437 u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z320,Z5216,Z320,Z320⟩,⟨Z1396,Z5700,Z1396,Z1396⟩,⟨(R u45 Z2305 45),(R Z6847 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3359,Z7555,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z572 12),(R Z5329 u20 20),(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1553,Z6012,Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z7029,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3684,(R Z7732 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z933,Z5452,Z933,Z933⟩,⟨Z1832,Z6352,Z1832,Z1832⟩,⟨Z2743,Z7265,Z2743,Z2743⟩,⟨Z4196,(R Z7845 u64 64),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R Z4497 u120 120),(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R Z5600 u103 103),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R u106 Z2164 106),Z6756,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3066 60),(R Z7463 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5237,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u60 Z1420 60),(R Z5730 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6872,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3465,(R Z7596 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u12 Z591 12),(R Z5364 u20 20),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u93 Z1593 93),Z6092,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),Z7099,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3763,Z7756,Z3763,Z3763⟩⟩,⟨⟨Z1017,Z5476,Z1017,Z1017⟩,⟨(R Z1865 u99 99),Z6436,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u63 Z2795 63),(R Z7303 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩,(R Z4266 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4334,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),Z5521,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1954,Z6564,Z1954,Z1954⟩,⟨(R u24 Z2847 24),Z7372,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z218,(R Z4589 u103 103),Z218,Z218⟩,⟨Z1337,(R Z5643 u120 120),Z1337,Z1337⟩,⟨Z2212,(R Z6788 u80 80),Z2212,Z2212⟩,⟨(R Z3208 u110 110),(R (R Z7485 u64 64) u80 80),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u78 Z502 78),(R Z5269 u103 103),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1484 93),(R Z5784 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2467,(R (R Z6945 u64 64) u80 80),Z2467,Z2467⟩,⟨Z3572,Z7689,Z3572,Z3572⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z5404 u20 20) u120 120),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1735 u33 33),Z6208,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R Z2626 u99 99),(R Z7157 u64 64),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3825,(R Z7807 u64 64),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4380,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1142 u88 88),(R Z5543 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u35 Z1989 35),Z6656,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2979,(R Z7406 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z5196 u20 20),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1370,(R Z5672 u103 103),Z1370,Z1370⟩,⟨(R u12 Z2260 12),Z6832,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3319,(R Z7530 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z558,Z5305,Z558,Z558⟩,⟨(R u29 Z1507 29),(R Z5864 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),Z6999,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3639,Z7716,Z3639,Z3639⟩⟩,⟨⟨Z903,(R Z5435 u103 103),Z903,Z903⟩,⟨(R u35 Z1820 35),Z6288,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u49 Z2688 49),(R Z7197 u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3877,(R Z7826 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4448,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1195 u88 88),(R Z5577 u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2055 u8 8),(R Z6708 u64 64),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7442 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u72 Z328 72),Z5222,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1406,Z5711,Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z6859,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,(R Z7565 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z576 12),(R Z5335 u20 20),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6028 u64 64),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2528 49),(R Z7069 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3703,Z7744,Z3703,Z3703⟩⟩,⟨⟨(R Z959 u20 20),Z5458,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1837,Z6376,Z1837,Z1837⟩,⟨Z2754,Z7272,Z2754,Z2754⟩,⟨Z4210,Z7849,Z4210,Z4210⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4514,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),Z5606,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2171 106),Z6760,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7468 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z5243 u120 120),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5743 u120 120),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2395 45),Z6876,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3493,Z7608,Z3493,Z3493⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R Z5371 u20 20),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨Z1639,(R Z6112 u80 80),Z1639,Z1639⟩,⟨(R u49 Z2576 49),Z7126,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3771,Z7760,Z3771,Z3771⟩⟩,⟨⟨Z1024,(R Z5483 u103 103),Z1024,Z1024⟩,⟨(R Z1869 u99 99),Z6496,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u63 Z2802 63),Z7324,(R u63 Z2802 63),(R u63 Z2802 63)⟩,(R Z4276 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4346,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1096 24),Z5526,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1962,Z6612,Z1962,Z1962⟩,⟨(R u24 Z2856 24),Z7378,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4606 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1347,Z5654,Z1347,Z1347⟩,⟨(R Z2236 u99 99),Z6793,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7491,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z513 12),(R Z5277 u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1489 93),(R Z5794 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6952,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3591,Z7693,Z3591,Z3591⟩⟩,⟨⟨(R u12 Z796 12),(R (R Z5413 u20 20) u120 120),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u106 Z1753 106),Z6224,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2651 u20 20),Z7165,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3830,(R Z7811 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4402,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,Z5549,Z1146,Z1146⟩,⟨Z2031,(R Z6672 u64 64),Z2031,Z2031⟩,⟨(R Z2994 u124 124),(R Z7412 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z5203 u20 20),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1383,Z5678,Z1383,Z1383⟩,⟨(R u106 Z2270 106),(R Z6838 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3328,Z7542,Z3328,Z3328⟩⟩,⟨⟨(R Z562 u76 76),(R Z5317 u20 20),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5972 u80 80),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2515 113),Z7011,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3645,Z7721,Z3645,Z3645⟩⟩,⟨⟨(R Z907 u20 20),Z5441,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u35 Z1824 35),(R Z6312 u80 80),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2714 113),Z7238,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3881,Z7833,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4462,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1199 u88 88),Z5588,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u72 Z2074 72),Z6724,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7447 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u72 Z334 72),Z5226,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1410,(R Z5717 u103 103),Z1410,Z1410⟩,⟨(R u109 Z2325 109),Z6863,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3385,Z7581,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z580 12),(R Z5346 u20 20),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1567 29),Z6052,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),(R Z7077 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3722,Z7748,Z3722,Z3722⟩⟩,⟨⟨Z968,Z5464,Z968,Z968⟩,⟨Z1857,Z6396,Z1857,Z1857⟩,⟨Z2780,Z7279,Z2780,Z2780⟩,Z4220⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4532,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u93 Z1286 93),(R Z5613 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2178 106),Z6769,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7472 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),Z5252,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1444,Z5756,Z1444,Z1444⟩,⟨(R u109 Z2409 109),(R Z6883 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3500,Z7614,Z3500,Z3500⟩⟩,⟨⟨Z724,(R Z5377 u20 20),Z724,Z724⟩,⟨(R Z1655 u80 80),Z6140,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2586 49),Z7131,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3794,(R Z7767 u64 64),Z3794,Z3794⟩⟩,⟨⟨Z1031,(R Z5495 u120 120),Z1031,Z1031⟩,⟨(R u109 Z1906 109),Z6516,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z2807 63),Z7345,(R u63 Z2807 63),(R u63 Z2807 63)⟩,(R Z4296 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4356 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1111 24),Z5532,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1971 u110 110),(R Z6628 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u49 Z2895 49),Z7386,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4628 u103 103),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1353,(R Z5659 u120 120),Z1353,Z1353⟩,⟨(R Z2240 u99 99),Z6801,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7514,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z522 12),Z5283,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1495 93),Z5809,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2494 49),(R Z6970 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3614,Z7706,Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5423 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u35 Z1771 35),Z6244,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7173 u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,⟨Z3860,(R Z7816 u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4414,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1155 24),(R Z5555 u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2036,Z6684,Z2036,Z2036⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7419 u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z300,Z5211,Z300,Z300⟩,⟨Z1390,Z5693,Z1390,Z1390⟩,⟨(R u45 Z2297 45),Z6843,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3339,Z7546,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z568 12),(R Z5322 u20 20),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1533 93),Z5992,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),Z7020,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3672,Z7725,Z3672,Z3672⟩⟩,⟨⟨Z926,(R Z5446 u103 103),Z926,Z926⟩,⟨(R u35 Z1828 35),(R Z6332 u80 80),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2734,Z7249,Z2734,Z2734⟩,⟨Z3885,(R Z7839 u64 64),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4490,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1210 24),(R Z5594 u120 120),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6748,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3056 60),(R Z7451 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u72 Z380 72),(R Z5231 u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1414,Z5723,Z1414,Z1414⟩,⟨(R u45 Z2337 45),Z6867,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3460,Z7591,Z3460,Z3460⟩⟩,⟨⟨(R u12 Z584 12),(R Z5358 u20 20),(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R u93 Z1581 93),Z6076,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),Z7087,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3758,Z7752,Z3758,Z3758⟩⟩,⟨⟨Z984,(R Z5469 u120 120),Z984,Z984⟩,⟨Z1861,Z6420,Z1861,Z1861⟩,⟨(R Z2784 u120 120),(R Z7296 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4246⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4540 u120 120),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1307,Z5620,Z1307,Z1307⟩,⟨(R (R u106 Z2185 106) u110 110),Z6775,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7476 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z5258,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5763 u103 103),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2435,Z6925,Z2435,Z2435⟩,⟨Z3528,Z7618,Z3528,Z3528⟩⟩,⟨⟨Z747,(R Z5384 u20 20),Z747,Z747⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6156,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R Z7136 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3803,Z7799,Z3803,Z3803⟩⟩,⟨⟨(R Z1038 u88 88),(R Z5504 u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1937,Z6528,Z1937,Z1937⟩,⟨(R (R Z2836 u103 103) u120 120),Z7351,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4328,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1070 93),Z5516,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1947,Z6552,Z1947,Z1947⟩,⟨Z2843,Z7360,Z2843,Z2843⟩⟩,⟨⟨(R Z191 u76 76),Z4568,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1329,(R Z5630 u103 103),Z1329,Z1329⟩,⟨(R u35 Z2198 35),(R Z6785 u80 80),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3195,(R Z7481 u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u78 Z491 78),(R Z5264 u120 120),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1475 29),Z5777,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2460 u64 64),(R Z6941 u80 80),(R Z2460 u64 64),(R Z2460 u64 64)⟩,⟨Z3563,Z7630,Z3563,Z3563⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5392 u20 20) u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1731,Z6192,Z1731,Z1731⟩,⟨(R u113 Z2612 113),Z7152,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3821,Z7804,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4376,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1138,(R Z5538 u120 120),Z1138,Z1138⟩,⟨(R u35 Z1983 35),Z6645,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨(R u60 Z2959 60),(R Z7401 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4716 u120 120),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1360,Z5667,Z1360,Z1360⟩,⟨(R u12 Z2249 12),Z6813,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7524,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z555,Z5298,Z555,Z555⟩,⟨(R u29 Z1502 29),(R (R Z5833 u103 103) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),Z6995,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,Z7712,Z3632,Z3632⟩⟩,⟨⟨Z883,Z5432,Z883,Z883⟩,⟨(R u35 (R Z1791 u33 33) 35),Z6276,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨Z2681,(R Z7194 u80 80),Z2681,Z2681⟩,⟨Z3874,Z7823,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1191,(R Z5564 u103 103),Z1191,Z1191⟩,⟨Z2047,(R Z6697 u64 64),Z2047,Z2047⟩,⟨Z3015,(R Z7438 u80 80),Z3015,Z3015⟩⟩,⟨⟨(R Z321 u8 8),Z5217,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1400,(R Z5703 u120 120),Z1400,Z1400⟩,⟨(R u45 Z2306 45),Z6856,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3363,Z7559,Z3363,Z3363⟩⟩,⟨⟨(R u12 Z573 12),(R Z5330 u20 20),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1554 29),Z6016,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),(R Z7030 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3689,Z7741,Z3689,Z3689⟩⟩,⟨⟨Z934,Z5454,Z934,Z934⟩,⟨Z1833,Z6364,Z1833,Z1833⟩,⟨Z2748,Z7266,Z2748,Z2748⟩,⟨Z4198,Z7846,Z4198,Z4198⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R Z4498 u120 120),(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),Z5602,(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨(R u106 Z2165 106),Z6757,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z3067 60),(R Z7464 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5238,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5738,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2386 45),(R Z6873 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3488,Z7605,Z3488,Z3488⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5367 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,Z6096,Z1606,Z1606⟩,⟨(R u113 Z2557 113),Z7100,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3764,Z7757,Z3764,Z3764⟩⟩,⟨⟨Z1018,(R Z5477 u120 120),Z1018,Z1018⟩,⟨(R Z1866 u99 99),Z6440,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u63 Z2796 63),(R Z7305 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R Z4270 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4336,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),Z5522,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,(R Z6568 u64 64),Z1956,Z1956⟩,⟨(R u24 Z2850 24),Z7373,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4592 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,Z5645,Z1343,Z1343⟩,⟨Z2219,(R Z6789 u80 80),Z2219,Z2219⟩,⟨(R Z3209 u110 110),(R Z7486 u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z5272,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u93 Z1485 93),(R Z5790 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2469,Z6948,Z2469,Z2469⟩,⟨Z3574,Z7690,Z3574,Z3574⟩⟩,⟨⟨(R u12 Z783 12),(R Z5406 u20 20),(R u12 Z783 12),(R u12 Z783 12)⟩,⟨(R (R Z1736 u33 33) u42 42),Z6212,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨Z2628,Z7158,Z2628,Z2628⟩,⟨Z3826,Z7808,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4384,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1143 u88 88),Z5545,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u35 Z1996 35),Z6660,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R u106 Z2989 106),(R Z7407 u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u72 Z285 72),(R Z5198 u20 20),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1380,Z5674,Z1380,Z1380⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6834,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3320,Z7539,Z3320,Z3320⟩⟩,⟨⟨(R Z559 u76 76),(R Z5308 u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1509 29),Z5956,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),(R Z7000 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3641,(R Z7717 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R Z904 u20 20),Z5437,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u35 Z1821 35),(R Z6292 u64 64),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R Z2705 u61 61),(R Z7200 u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩,⟨Z3878,Z7828,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4450,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1196 u88 88),Z5579,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2056 u8 8),(R Z6712 u64 64),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7443 u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u72 Z329 72),Z5223,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1407,Z5712,Z1407,Z1407⟩,⟨(R u109 Z2320 109),Z6860,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3378,(R Z7566 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z577 12),(R (R Z5336 u20 20) u120 120),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u29 Z1564 29),Z6036,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),(R Z7072 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3706,Z7745,Z3706,Z3706⟩⟩,⟨⟨(R Z960 u20 20),Z5459,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1838,Z6380,Z1838,Z1838⟩,⟨Z2755,Z7273,Z2755,Z2755⟩,⟨Z4212,(R Z7851 u64 64),Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4516,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1260 29),Z5608,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2172 106),(R Z6764 u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7469 u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z5247,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5745,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6877 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3495,Z7610,Z3495,Z3495⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R Z5373 u20 20),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨Z1645,Z6116,Z1645,Z1645⟩,⟨(R u49 Z2577 49),(R Z7127 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3773,Z7761,Z3773,Z3773⟩⟩,⟨⟨Z1025,(R (R Z5484 u103 103) u120 120),Z1025,Z1025⟩,⟨(R u45 Z1873 45),Z6504,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2803,Z7325,Z2803,Z2803⟩,(R Z4277 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4350,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1102,Z5527,Z1102,Z1102⟩,⟨Z1963,Z6616,Z1963,Z1963⟩,⟨(R u24 Z2859 24),Z7379,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4608 u120 120),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1348,(R Z5655 u103 103),Z1348,Z1348⟩,⟨(R Z2237 u99 99),Z6796,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7493,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z517 12),Z5279,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1490 93),(R Z5803 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6956,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3593,Z7694,Z3593,Z3593⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5420,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u106 Z1755 106),Z6228,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2664,(R Z7166 u64 64),Z2664,Z2664⟩,⟨Z3854,Z7813,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4405 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u88 88),(R Z5551 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2032,Z6676,Z2032,Z2032⟩,⟨Z2999,(R Z7413 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z5204 u20 20) u120 120),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1384,(R Z5681 u103 103),Z1384,Z1384⟩,⟨Z2273,Z6840,Z2273,Z2273⟩,⟨Z3331,Z7543,Z3331,Z3331⟩⟩,⟨⟨(R Z563 u76 76),(R Z5318 u20 20),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1530 93),Z5976,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2516 113),Z7012,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3649,(R Z7722 u64 64),Z3649,Z3649⟩⟩,⟨⟨Z908,Z5443,Z908,Z908⟩,⟨(R u35 Z1825 35),(R Z6320 u80 80),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u113 Z2719 113),Z7240,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3882,Z7834,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4476,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1200,Z5589,Z1200,Z1200⟩,⟨(R (R Z2077 u103 103) u120 120),Z6738,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z3051 u127 127),(R Z7448 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z340,(R Z5227 u103 103),Z340,Z340⟩,⟨Z1411,Z5719,Z1411,Z1411⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6864,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3417,(R Z7587 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u12 Z581 12),(R Z5347 u20 20),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6060,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2549 113),(R Z7078 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3733,Z7749,Z3733,Z3733⟩⟩,⟨⟨Z979,(R Z5465 u103 103),Z979,Z979⟩,⟨Z1858,(R Z6400 u64 64),Z1858,Z1858⟩,⟨(R Z2781 u120 120),Z7281,(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨Z141,Z4534,Z141,Z141⟩,⟨(R u93 Z1292 93),Z5615,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2182 106),Z6771,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7473 u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z440 65),Z5253,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1450,(R Z5757 u120 120),Z1450,Z1450⟩,⟨(R u109 Z2412 109),Z6894,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3501,Z7615,Z3501,Z3501⟩⟩,⟨⟨Z729,(R (R Z5378 u20 20) u120 120),Z729,Z729⟩,⟨(R (R Z1656 u80 80) u88 88),Z6144,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z7132,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,⟨Z3795,(R Z7768 u64 64),Z3795,Z3795⟩⟩,⟨⟨Z1035,Z5497,Z1035,Z1035⟩,⟨(R Z1920 u103 103),Z6520,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2810,Z7346,Z2810,Z2810⟩,(R (R Z4298 u20 20) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4362,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5533,Z1114,Z1114⟩,⟨(R Z1972 u110 110),Z6632,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u113 Z2921 113),Z7388,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4636 u103 103) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1354,Z5661,Z1354,Z1354⟩,⟨(R Z2241 u99 99),Z6802,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),Z7517,(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z531,(R Z5286 u103 103),Z531,Z531⟩,⟨(R u93 Z1497 93),(R Z5812 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2495 49),Z6987,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3615,Z7707,Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5425,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u35 (R Z1786 u33 33) 35),Z6252,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R Z2677 u120 120),Z7177,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3861,(R Z7817 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4421,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1158 24),Z5557,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2038,(R Z6688 u64 64),Z2038,Z2038⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7421 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z314,Z5212,Z314,Z314⟩,⟨Z1391,(R Z5694 u120 120),Z1391,Z1391⟩,⟨(R u45 Z2298 45),Z6844,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,Z7547,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5323 u20 20) u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6000,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2521 113),(R Z7021 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3675,(R Z7726 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z930,Z5448,Z930,Z930⟩,⟨Z1829,(R Z6336 u80 80),Z1829,Z1829⟩,⟨Z2736,Z7251,Z2736,Z2736⟩,⟨Z3886,(R Z7841 u64 64),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4492,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1216 24),Z5596,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6749 u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3060 60),(R (R Z7452 u64 64) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u72 Z383 72),Z5233,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u12 Z1416 12),(R Z5726 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2382,(R Z6868 u64 64),Z2382,Z2382⟩,⟨Z3462,Z7592,Z3462,Z3462⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z5359 u20 20) u120 120),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1582 93),Z6080,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),Z7088,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3759,(R Z7753 u64 64),Z3759,Z3759⟩⟩,⟨⟨Z985,Z5471,Z985,Z985⟩,⟨Z1862,Z6424,Z1862,Z1862⟩,⟨Z2785,(R Z7299 u80 80),Z2785,Z2785⟩,Z4248⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4548,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1316,(R Z5621 u120 120),Z1316,Z1316⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6779 u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7477 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z455 u77 77),Z5259,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5764 u103 103) u120 120),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2453,(R Z6932 u80 80),Z2453,Z2453⟩,⟨Z3545,Z7621,Z3545,Z3545⟩⟩,⟨⟨Z748,(R Z5385 u20 20),Z748,Z748⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6168 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z7145,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩,⟨Z3811,Z7800,Z3811,Z3811⟩⟩,⟨⟨(R Z1040 u88 88),Z5510,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1940,(R Z6532 u64 64),Z1940,Z1940⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7354,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,Z4318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34740 ok34740)
